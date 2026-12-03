module

public import Lean.CoreM
import Batteries.Data.List.Basic
import Natural.Grammar
import Natural.Init
public import Natural.Prop
public import Natural.Util

open Lean
open Lean.Elab
open Lean.Elab.Term
open Lean.Meta
open Std.Format

namespace Natural

-- proof steps

public inductive Reason where
  | tactic (t: Syntax.Tactic)
  | apply (only: Bool) (ns: List Ident)
  | induction (kind: Option Ident)
  | by_definition_of (i: Ident)
deriving BEq

def tactic : Option Reason → CoreM Term
  | .none => `(by default)
  | some r => match r with
    | .apply _ [] => `(by default)
    | .apply only ns =>
        if only then
          `(by default_apply only $(ns.toArray)*)
        else
          `(by default_apply $(ns.toArray)*)
    | .tactic t => `(by { $t })
    | .induction kind => match kind with
      | some kind => do
          let thm_name := kind.getId.toString ++ " induction"
          match ← lookup_assoc name_extension thm_name with
            | .some (.theorem, name) =>
                `(by intro x ; induction x using $(mkIdent name) ; default)
            | _ => throwError s!"unknown theorem '{thm_name}'"
      | none => `(by intro x ; induction x <;> default)
    | .by_definition_of _ => `(by default)  -- ignore definition for now

def of_reason: TSyntax `reason → CoreM (Option Reason)
  | `(reason| [ $t:tactic ]) => pure (Reason.tactic t)
  | `(reason| $[only%$only]? $r:reference) =>
      .some <$> Reason.apply only.isSome <$> of_reference r
  | `(reason| $[$k:ident]? induction) => pure (Reason.induction k)
  | `(reason| definition) => pure Option.none
  | `(reason| the definition of $i:ident) => pure (.some (.by_definition_of i))
  | _ => throwError "unknown reason"

def of_eq_expr_by1 (t: TSyntax `eq_expr_by): CoreM (String × Term × Term) := match t with
  | `(eq_expr_by| $op:rel_op $e:expr $[ by $r:reason ]?) => do
        let reason ← r.bindM of_reason
        do pure ((of_op op), (← of_expr e), (← tactic reason))
  | _ => throwError "unknown eq_expr_by"

def of_eq_expr_by (t: TSyntax `eq_expr_by): CoreM (String × Term × Term) :=
  withRef t (of_eq_expr_by1 t)

def ex_vars (t: Term) : IdVars := match match_binders t with
  | .some (.exists, xs, _) => xs
  | _ => []

public inductive ProofStep where
  | assert (p: Term) (reason: Option Reason)
  | assert_chain (ts: List Term) (ops: List String) (tactics: List Term)
  | let (ids: List Name) (type: Term)
  | let_def (id: Name) (args: List (Name × Term)) (type: Option Term) (e: Term)
  | assume (p: Term)
  | is_some (p: Term) (reason: Option Reason)
  | if_otherwise (p: Term) (if_true: List ProofStep) (if_false: List ProofStep)
                 (concl: Option Term)
  | biconditional (p: Term) (forward: List ProofStep) (q: Term) (reverse: List ProofStep)
  | case (cases: List (Term × List ProofStep)) (concl: Term)
  | group (steps: List ProofStep)
deriving Nonempty, Inhabited, BEq

partial def step_mapM [Monad m] (f: Term → m Term)
        (rec: ProofStep → m ProofStep) (step: ProofStep) : m ProofStep := do
  match step with
    | .assert t rs => pure $ .assert (← f t) rs
    | .assert_chain ts ops rs =>
        pure $ .assert_chain (← ts.mapM f) ops rs
    | .let ids type => pure $ .let ids (← f type)
    | .let_def id args type t =>
        pure $ .let_def id (← mapM_snd f args) (← type.mapM f) (← f t)
    | .assume p => pure $ .assume (← f p)
    | .is_some p r => pure $ .is_some (← f p) r
    | .if_otherwise p ts fs concl =>
        pure $ .if_otherwise (← f p) (← ts.mapM rec) (← fs.mapM rec) (← concl.mapM f)
    | .biconditional p forward q reverse =>
        pure $ .biconditional (← f p) (← forward.mapM rec) (← f q) (← reverse.mapM rec)
    | .case cases concl => do
        pure $ .case (← cases.mapM (fun (t, steps) => do pure $ (← f t, ← steps.mapM rec)))
                     (← f concl)
    | .group steps => pure $ .group (← steps.mapM rec)

public def step_vars_types : ProofStep → Vars
  | .let ids type => ids.map (·, ":", type)
  | .let_def .. => panic! "no environment"
  | .assume p => map_fst TSyntax.getId (ex_vars p)
  | .is_some p _reason => map_fst TSyntax.getId (ex_vars p)
  | _ => []

def step_decl_vars : ProofStep → List Name
  | .let ids _ => ids
  | .let_def id _ _ _ => [id]
  | .assume p => (ex_vars p).map (TSyntax.getId ·.1)
  | .is_some p _reason => (ex_vars p).map (TSyntax.getId ·.1)
  | _ => []

mutual
partial def step_free_vars : ProofStep → List Name
  | .assert p _ => free_vars p
  | .assert_chain ts _ _ => ts.flatMap free_vars
  | .let _ids type => free_vars type
  | .let_def _ args _type e => (free_vars e).removeAll (args.map (·.1))
  | .assume p => free_vars p
  | .is_some p _ => free_vars p
  | .if_otherwise p t f concl =>
      ((p :: concl.toList).flatMap free_vars ++ [t, f].flatMap all_free_vars).eraseDups
  | .biconditional p t q f =>
      ([p, q].flatMap free_vars ++ [t, f].flatMap all_free_vars).eraseDups
  | .case cases concl =>
      let (ts, steps) := cases.unzip
      (concl :: ts).flatMap free_vars ++ steps.flatMap all_free_vars
  | .group steps => all_free_vars steps

partial def all_free_vars : List ProofStep → List Name
  | [] => []
  | step :: steps =>
      (step_free_vars step ++ all_free_vars steps).removeAll (step_decl_vars step) |>.eraseDups
end

def step_conclusion : ProofStep → Option Term
  | .assert p _ => .some p
  | .if_otherwise _ _ _ concl => concl
  | .case _ concl => .some concl
  | _ => .none

def fmt_chain : List Term → List String → CoreM Format
  | [t], [] => do pure f!"{← fmt_term t}"
  | t :: ts, op :: ops => do
      pure $ f!"{← fmt_term t}\n{op} {← fmt_chain ts ops}"
  | _, _ => panic! "fmt_chain"

def nestB := nest 4

-- for debugging
def show_step_basic : ProofStep → String
  | .assert .. => "assert"
  | .assert_chain .. => "assert_chain"
  | .let .. => "let"
  | .let_def .. => "let_def"
  | .assume .. => "assume"
  | .is_some .. => "is_some"
  | .if_otherwise .. => "if_otherwise"
  | .biconditional .. => "biconditional"
  | .case .. => "case"
  | .group .. => "group"

def fmt_arg : Name × Term → CoreM Format
  | (name, type) => do pure f!"({name} : {← fmt_term type})"

def show_step : ProofStep → CoreM Format
  | .assert p _ => do pure f!"assert {← fmt_term p}"
  | .assert_chain ts ops _ => do
      pure $ nestB f!"assert_chain\n{← fmt_chain ts ops}"
  | .let ids type => do pure f!"let {ids} : {← fmt_term type}"
  | .let_def id args type t => do
      let args ← args.mapM fmt_arg
      let type ← type.elim (pure f!"") (fun x => do pure f!" : {← fmt_term x}")
      pure f!"let_def {id} {f!" ".joinSep args}{type} = {← fmt_term t}"
  | .assume t => do pure f!"assume {← fmt_term t}"
  | .is_some p _ => do pure f!"is_some {← fmt_term p}"
  | .if_otherwise _ _ _ concl => do
        let c ← Option.getMD (concl.mapM fmt_term) "(none)"
        pure f!"if_otherwise (conclusion: {c})"
  | .biconditional .. => pure "biconditional"
  | .case _ concl => do pure f!"case (conclusion: {← fmt_term concl})"
  | .group _ => pure "group"

def of_begin_chain (t: TSyntax ``begin_chain) : CoreM (Term × String × Term × Term) := withRef t
  do match t with
    | `(begin_chain| $e:expr $eb:eq_expr_by) => do
          pure (← of_expr e, ← of_eq_expr_by1 eb)
    | _ => throwError "unknown begin_chain"

def of_assert_prop: TSyntax `assert_prop → CoreM ProofStep
  | `(assert_prop| $p:prop) =>
        do pure (.assert (← of_prop p) none)
  | `(assert_prop| $bc:begin_chain $ebs:eq_expr_by*) => do
        let (e, op1, e1, by1) ← of_begin_chain bc
        let (ops, es, bys) := unzip3 (← ebs.toList.mapM of_eq_expr_by)
        pure $ .assert_chain (e :: e1 :: es) (op1 :: ops) (by1 :: bys)
  | _ => throwError "unknown assert_prop"

def of_because_prop : TSyntax ``because_prop → CoreM ProofStep
  | `(because_prop| $_:_because $p:prop) => do
       pure $ .assert (← of_prop p) none
  | _ => throwError "unknown because_prop"

def of_which_is_contra (stx: TSyntax `which_is_contra): CoreM ProofStep :=
  let contra r := do
    pure $ .assert mk_false (.some (.apply false $ ← r.toList.flatMapM of_reference))
  match stx with
    | `(which_is_contra| $_:which_is a contradiction $[to $r:reference]?) => contra r
    | `(which_is_contra| which contradicts $r:reference)
    | `(which_is_contra| $_:which_is contradicting $r:reference) => contra (some r)
    | _ => throwError "unknown which_is_contra"

def of_which_is_contradiction (stx: TSyntax ``which_is_contradiction)
        : CoreM (List ProofStep) :=
  withRef stx do match stx with
    | `(which_is_contradiction| , $c:which_is_contra $b:because_prop ?) => do
          let because ← b.toList.mapM of_because_prop
          pure (because ++ [← of_which_is_contra c])
    | _ => throwError "unknown which_is_contradiction"

def mk_step (t: Term) (r: Option Reason): ProofStep := match match_binders t with
  | .some (.exists, _vars, _p) => .is_some t r
  | _ => .assert t r

def of_follows : TSyntax ``_follows → CoreM (Option Reason)
  | `(_follows| $_:_it follows $[by $r:reason]? that) => r.bindM of_reason
  | _ => throwError "unknown follows"

def of_have : TSyntax `_have → CoreM (Option Reason)
  | `(_have| $_:have1) => pure none
  | `(_have| $f:_follows) => of_follows f
  | _ => throwError "unknown have"

def of_proof_prop: TSyntax `proof_prop → CoreM (List ProofStep)
  | `(proof_prop|
      $[$b:because_prop $[,]?]? $[$_:_by $r1:reason]? $[$h:_have]?
      $p:assert_prop
      $[by $r2:reason]? $b2:because_prop ? $w:which_is_contradiction ?) => do
        let because ← (b.toList ++ b2.toList).mapM of_because_prop
        let step ← of_assert_prop p
        let s ← match step with
          | .assert t _ => do
              let r := (← r1.bindM of_reason) <|> (← h.bindM of_have) <|> (← r2.bindM of_reason)
              pure $ mk_step t r
          | _ => pure step
        let contra ← w.toList.flatMapM of_which_is_contradiction
        pure (because ++ [s] ++ contra)
  | _ => throwError "unknown proof_prop"

public def of_let_step: TSyntax `let_step → CoreM (List ProofStep)
  | `(let_step| $_:_let $xs:ident,* : $type:type) => do
        pure [.let (xs.getElems.toList.map TSyntax.getId) (← of_type type)]
  | `(let_step| $_:_let $xs:id_list be $_:_a ?
                $[$c:natural_class]? $type:natural_type) => do
        let xs ← of_id_list xs
        let c ← c.mapM of_natural_name
        let type ← of_natural_type type
        let inst_decls ← c.toList.flatMapM (fun c =>
          xs.mapM (fun x => ProofStep.assume <$> `(_inst $c:ident $x:ident)))
        pure (.let (xs.map TSyntax.getId) type :: inst_decls)
  | _ => throwError "unknown let_step"

public def of_init_step: TSyntax `init_step → CoreM (List ProofStep)
  | `(init_step| $ls:let_step) => of_let_step ls
  | `(init_step| $_:_assume $p:prop) => do pure [.assume (← of_prop p)]
  | s => throwError s!"unknown init_step: {s}"

def of_let_or_assume: TSyntax `let_or_assume → CoreM (List ProofStep)
  | `(let_or_assume| $i:init_step) => of_init_step i
  | `(let_or_assume| $_:_let $id = $e) =>
        do pure [.let_def id.getId [] .none (← of_expr e)]
  | `(let_or_assume| $_:_let $id = $e for some $vars:ids_types) =>
        match e with
          | `(expr| $_q:ident [ $_:expr ]) => do
              let tac : TSyntax `tactic ←
                `(tactic| (cases $id:ident using Quotient.ind; grind))
              let vars ← of_ids_types vars
              let p ← mk_exists vars (← `($id = $(← of_expr e)))
              (pure [ProofStep.is_some p (.some (.tactic tac))])
          | _ => withRef e do throwError "expected quotient projection"
  | _ => throwError "unknown let_or_assume"

def of_proof_if_prop: TSyntax `proof_if_prop → CoreM ProofStep
  | `(proof_if_prop| $_:_if $p:prop $[,]? then $[$qs:proof_prop]/*) => do
        pure $ .group (.assume (← of_prop p) :: (← qs.toList.flatMapM of_proof_prop))
  | _ => throwError "unknown proof_if_prop"

def of_assert_step: TSyntax `assert_step → CoreM (List ProofStep)
  | `(assert_step| $p:proof_if_prop) => .singleton <$> of_proof_if_prop p
  | `(assert_step| $_:will_show $_p:prop) => pure []
  | `(assert_step| $_:and_or_so ? $p:proof_prop) => of_proof_prop p
  | _ => throwError "unknown assert_step"

def of_assertions: TSyntax ``assertions → CoreM (List ProofStep)
  | `(assertions| $s:assert_step /*) => s.getElems.toList.flatMapM of_assert_step
  | _ => throwError "unknown assertions"

def local_function (id: Option Ident) (type: Option Term)
    (args: IdVars) (l r: TSyntax `expr) : CoreM (List ProofStep) := do
  let type ← type.mapM (fun
    | `($t → $u) => pure (t, u)
    | _ => throwError "expected function type with single parameter")
  let args := map_fst (·.getId) args
  let (l, r) ← mapM_pair of_expr (l, r)
  match ← resolve_left l with
    | `($f:ident $x:ident) =>
        unless (id.all (· == f)) do throwError "function name mismatch"
        let arg_type ← (type.map (·.1)).getDM $
          match args.lookup x.getId with
            | .some (.some (":", type)) => pure type
            | _ => throwError "undefined parameter variable"
        pure [ .let_def f.getId [(x.getId, arg_type)] (type.map (·.2)) r ]
    | _ => throwError "invalid local function definition"

def of_proof_sentence1: TSyntax `proof_sentence1 → CoreM (List ProofStep)
  | `(proof_sentence1| $ls:let_or_assume /*) =>
      ls.getElems.toList.flatMapM of_let_or_assume
  | `(proof_sentence1| $args:for_all_ids , $_:_define $l:expr = $r:expr)
        => do local_function .none .none (← of_for_all_ids args) l r
  | `(proof_sentence1| $_:_define $[$id : $type by]? $l:expr = $r:expr
                       $args:for_all_ids ?) => do
      let args ← args.elim (pure []) of_for_all_ids
      local_function id (← type.mapM of_type) args l r
  | `(proof_sentence1| $a:assertions) => of_assertions a
  | s => throwError s!"unknown proof_sentence1: {s}"

def of_proof_sentence: TSyntax `proof_sentence → CoreM (List ProofStep)
  | `(proof_sentence| $_:clause_intro ? $s:proof_sentence1 .) =>
      of_proof_sentence1 s
  | _ => throwError "unknown proof_sentence"

public def of_proof_label: TSyntax ``proof_label → CoreM (Name × Option Name)
  | `(proof_label| $i:label $[- $j:label]? . ) =>
      pairM (of_label i) (j.mapM of_label)
  | _ => throwError "unknown proof_label"

mutual
partial def of_if_otherwise_intro: TSyntax `if_otherwise_intro → CoreM (Term × List ProofStep)
  | `(if_otherwise_intro| $_:_assume $p:prop . $ts:proof_unit*) => do
      pure (← of_prop p, ← ts.toList.flatMapM of_proof_unit)
  | `(if_otherwise_intro| $pip:proof_if_prop .) => match pip with
    | `(proof_if_prop| $_:_if $p:prop $[,]? then $[$qs:proof_prop]/*) => do
        pure (← of_prop p, ← qs.toList.flatMapM of_proof_prop)
    | _ => throwError "unknown if_otherwise_intro"
  | _ => throwError "unknown if_otherwise_intro"

partial def of_any_case : TSyntax ``any_case → CoreM (Term × List ProofStep)
  | `(any_case| $_:_any_case $concl:prop $[, $_:and_or_so $a:assertions]? .) => do
      pure (← of_prop concl, ← a.toList.flatMapM of_assertions)
  | _ => throwError "unknown of_any_case"

partial def of_if_otherwise_unit: TSyntax ``if_otherwise_unit → CoreM (List ProofStep)
  | `(if_otherwise_unit|
        $intro:if_otherwise_intro $_:_otherwise $fs:proof_unit* $ac:any_case ?) => do
      let (p, ts) ← of_if_otherwise_intro intro
      let fs ← fs.toList.flatMapM of_proof_unit
      let (concl, steps) : (Option Term × List ProofStep) ← match ac with
        | .some ac => map_pair_fst Option.some <$> of_any_case ac
        | .none => pure (Option.none, [])
      pure $ ProofStep.if_otherwise p ts fs concl :: steps
  | _ => throwError "unknown if_otherwise_unit"

partial def of_biconditional_unit: TSyntax ``biconditional_unit → CoreM ProofStep
  | `(biconditional_unit| $_:_assume $p:prop . $fs:proof_unit* Conversely $[,]?
                          $_:_assume $q:prop . $rs:proof_unit*) => do
      pure $ ProofStep.biconditional (← of_prop p) (← fs.toList.flatMapM of_proof_unit)
                                     (← of_prop q) (← rs.toList.flatMapM of_proof_unit)
  | _ => throwError "unknown biconditional_unit"

partial def of_proof_unit: TSyntax `proof_unit → CoreM (List ProofStep)
  | `(proof_unit| $o:if_otherwise_unit) => of_if_otherwise_unit o
  | `(proof_unit| $b:biconditional_unit) => List.singleton <$> of_biconditional_unit b
  | `(proof_unit| $s:proof_sentence) => of_proof_sentence s
  | _ => throwError "unknown proof_unit"
end

def of_case: TSyntax ``case → CoreM (Nat × Term × List ProofStep)
  | `(case| Case $n:num : $p:prop . $ts:proof_unit*) => do
      pure (n.getNat, (← of_prop p), (← ts.toList.flatMapM of_proof_unit))
  | _ => throwError "unknown case"

def of_case_unit: TSyntax `case_unit → CoreM (List ProofStep)
  | `(case_unit| $cs:case* $_:_any_case $p:prop .) => do
      let (nums, cases) ← List.unzip <$> cs.toList.mapM of_case
      match (nums.zipIdx 1).find? (fun (n, i) => n != i) with
        | .some (n, _i) => throwError s!"case number {n} is unexpected"
        | .none => pure [ProofStep.case cases (← of_prop p)]
  | `(case_unit| $u:proof_unit) => of_proof_unit u
  | _ => throwError "unknown case_unit"

structure Block where
  step : ProofStep
  blocks: List Block
deriving Nonempty

partial def show_blocks (blocks: List Block): CoreM Format :=
  let show1 : Block → CoreM Format
    | ⟨step, children⟩ =>
        if children.isEmpty then do pure (← show_step step)
        else do pure $ nestB ((← show_step step) ++ "\n" ++ (← show_blocks children))
  do pure $ joinSep (← blocks.mapM show1) "\n"

def is_assert_false : ProofStep → Bool
  | .assert t _ => is_const_false t
  | _ => false

def append_concl (steps: List ProofStep) (concl: Term) :=
  let concl_step := [ProofStep.assert concl none]
  match steps.getLast? with
    | .some (.assert t _) =>
        if t == concl then steps else steps ++ concl_step
    | _ => steps ++ concl_step

partial def infer_blocks (steps: List ProofStep): List Block :=
  let rec infer (vars: List (List Name)) (let_vars: List (List Name))
                (steps: List ProofStep): List Block × List ProofStep × Bool :=
    match steps with
      | [] => ([], [], false)
      | (step :: rest) =>
          if overlap (step_decl_vars step) vars.flatten then ([], steps, false) else
          let in_use := all_free_vars steps
          let vars_in_use := vars.head?.all (fun vs => vs.any in_use.elem)
          let let_vars_in_use := let_vars.head?.all (fun vs => vs.any in_use.elem)
          if (!is_assert_false step && !vars_in_use && !let_vars_in_use)
            then ([], steps, false)
            else let (blocks, rest, bail) : List Block × List ProofStep × Bool := match step with
              | .assert .. | .assert_chain .. =>
                  -- If we are asserting false, bail out to the enclosing assumption.
                  ([⟨step, []⟩], rest, is_assert_false step)
              | .let .. | .let_def .. | .assume _ | .is_some .. =>
                  let vars := if step matches (.assume _)
                    then vars else step_decl_vars step :: vars
                  let let_vars := if step matches (.let ..)
                    then step_decl_vars step :: vars else let_vars
                  let (children, rest, bail) := infer vars let_vars rest
                  let bail := bail && !(step matches (.assume _))
                  ([⟨step, children⟩], rest, bail)
              | .if_otherwise p ts fs concl =>
                  let concl := concl.getD (panic! "infer_blocks")
                  let tb := ⟨.assume p, infer_blocks ts⟩
                  let fb := ⟨.assume (Syntax.mkCApp ``Not #[p]),
                             infer_blocks fs⟩
                  let block := ⟨.if_otherwise p [] [] concl, [tb, fb]⟩
                  ([block], rest, is_const_false concl)
              | .biconditional p fwd q rev =>
                  let fb := ⟨.assume p, infer_blocks fwd⟩
                  let rb := ⟨.assume q, infer_blocks rev⟩
                  let block := ⟨.biconditional p [] q [], [fb, rb]⟩
                  ([block], rest, false)
              | .case cases concl =>
                  let bs := cases.map (fun (p, steps) =>
                    ⟨.assume p, infer_blocks (append_concl steps concl)⟩)
                  let ts := cases.map (fun (p, _steps) => (p, []))
                  let block := ⟨.case ts concl, bs⟩
                  ([block], rest, is_const_false concl)
              | .group steps => (infer_blocks steps, rest, false)
            let (blocks2, rest, bail) :=
              if bail then ([], rest, true) else infer vars let_vars rest
            (blocks ++ blocks2, rest, bail)
  let (blocks, rest, _bail) := infer [] [] steps
  assert! (rest.isEmpty)
  blocks

public partial def resolve_step : ProofStep → TermElabM ProofStep
  | .let_def id args ret_type t => do
      let ret_type ← ret_type.mapM resolve
      let t ← with_local args (do
        let t ← resolve t
        match ret_type with
          | .some ret_type => convert_to (← elab_type ret_type) t
          | .none => pure t)
      do pure $ .let_def id args ret_type t
  | step => step_mapM (resolve ·.raw) resolve_step step

def with_step_decl_vars (step: ProofStep) (f: TermElabM α) : TermElabM α := match step with
  | .let_def id args type val => do
      let type ← infer_fun_type args type val
      withLocalDecl id .default type (fun _var => f)
  | step => with_vars (step_vars_types step) f

partial def resolve_block : Block → TermElabM Block
  | ⟨step, children⟩ => do
      let step ← resolve_step step
      pure ⟨step, ← with_step_decl_vars step (children.mapM (resolve_block))⟩

def chain_steps (steps: List ProofStep) (thm: Term) : Block := match steps with
  | [] => ⟨.assert thm .none, []⟩
  | step :: steps => ⟨step, [chain_steps steps thm]⟩

def trim_step (thm: Term) : ProofStep → Option ProofStep
  | .let ids type =>
      let ids := ids.inter (free_vars thm)
      if ids == [] then none else some (.let ids type)
  | step => pure step

def apply_init_step (step: ProofStep) (thm: Term): CoreM Term := match step with
  | .let .. => for_all (step_vars_types step) thm
  | .assume a => match a with
    | `(_inst $cl $x) => `([$cl $x] → $thm)
    | _ => `($a → $thm)
  | _ => throwError "apply_init_step"

public def apply_init_steps (steps: List ProofStep) (thm: Term): CoreM Term :=
  steps.foldrM apply_init_step thm

def extract_thm : Block → CoreM ((List ProofStep) × Term)
  | ⟨.assert thm .none, []⟩ => pure ([], thm)
  | ⟨step, [block]⟩ => do
      let (rest, thm) ← extract_thm block
      match trim_step thm step with
        | .some step => do pure (step :: rest, ← apply_init_step step thm)
        | .none => pure (rest, thm)
  | _ => throwError "extract_thm: unexpected block"

def let_vars : ProofStep → LocalEnv
  | .let ids type => ids.map (·, type)
  | _ => []

public def find_implicit (env: LocalEnv) : CoreM (List Name) :=
  let rec find (bound: List Name) : LocalEnv → CoreM (List Name)
    | [] => pure []
    | (x, type) :: env => do
        let vars := (free_vars type).removeAll bound
        let vars := vars.filter (checkValidAutoBoundImplicitName · true false matches .ok true)
        let vars ← vars.filterM (negateM is_global)
        (vars ++ ·) <$> find (x :: vars ++ bound) env
  find [] env

public def with_implicit (vars: List Name) (f: TermElabM α): TermElabM α := do
  let vars ← vars.mapM (fun v => (v, ·) <$> `(Type))
  with_local vars f

public def resolve_thm (init_steps: List ProofStep) (thm: Term)
        : TermElabM (List Name × (List ProofStep) × Term) := do
  let vars := init_steps.flatMap let_vars
  let implicit ← find_implicit vars
  let block := chain_steps init_steps thm
  let block ← with_implicit implicit (resolve_block block)
  (implicit, ·) <$> extract_thm block

public def proof_by_multi (names: List Ident) : CoreM Term :=
  tactic (.some (.apply false names))

public def proof_by (name: Option Ident) : CoreM Term := proof_by_multi name.toList

-- Given a list of ids such as [x, y, z], produce an existential
-- binding pattern such as `( ⟨x, ⟨y, ⟨z, _⟩⟩⟩ ).
def ex_pattern : List Ident → CoreM Term
  | [] => `(_)
  | x :: xs => do
      let p ← ex_pattern xs
      `(⟨$x, $p⟩)

partial def gather_subproofs (s: Syntax) : CoreM (Syntax × List Ident) :=
  match s with
    | `(by default) => do
        let h ← fresh_var_name `h
        pure (← `($h), [h])
    | _ => match s with
      | .node info kind args => do
          let args_ids ← args.mapM gather_subproofs
          let (args, ids) := args_ids.unzip
          pure (.node info kind args, ids.toList.flatten)
      | _ => pure (s, [])

-- Transform each proof inside a proposition into a new existential variable.
partial def subproofs_exist (s: Syntax) : CoreM Term := do
  let (s, conv) ← gather_subproofs s
  conv.foldrM (fun c t => `(∃ ($c:ident : _), $t)) ⟨s⟩

def this_term : CoreM Term := `(this)

partial def translate (top: Bool) (parent_ex: Vars) (prev: Term) (concl: Option Term)
      : List Block → CoreM (Term × Term)
  | [] => match concl with
      | .some c => do pure (← `(show $c by default), c)
      | _ => do
        if top then pure (← `(by default), prev) else
          if overlap (parent_ex.map (·.1)) (free_vars prev) then
            let vars := map_fst Lean.mkIdent parent_ex
            let ex ← mk_exists vars (← subproofs_exist prev)
            pure (← `(show $ex by default), ex)
          else pure (← this_term, prev)
  | ⟨step, children⟩ :: rest => do
      let ex_decl := match step with
        | .is_some .. => step_vars_types step
        | _ => []
      let unit ← `(())
      let (c, child_concl) ←
        if step matches (.if_otherwise ..) || step matches (.case ..) then pure (unit, unit) else
        translate false ex_decl unit none children
      let mk_assume (p: Term) (c: Term) : CoreM Term := do
        let vars := (ex_vars p).map (·.1)
        let pat ← ex_pattern vars
        `(fun ($pat:term : $p) => $c)
      let translate_case (concl: Term) : Block → CoreM Term
        | ⟨.assume p, bs⟩ => do
            let (c, _) ← translate false [] unit (.some concl) bs
            mk_assume p c
        | _ => panic! "no assume"
      let (decl, prop) ← match step with
        | .assert p reason => withRef p do
            let b ← tactic reason
            pure $ (← `(letDecl| : $p:term := $b), p)
        | .assert_chain ts ops tactics => do
            let mk_step op t tactic := do
              let eq ← build_infix (← `(_)) op t
              `(calcStep| $eq := $tactic)
            let eq1 ← build_infix ts[0]! ops[0]! ts[1]!
            let steps ← zipWith3M mk_step (ops.drop 1) (ts.drop 2) (tactics.drop 1)
            pure (← `(letDecl| : _ := calc $eq1 := $(tactics[0]!)
                                      $(steps.toArray)*),
                  ← `($(ts.head!) = $(ts.getLast!)))
        | .let ids type =>
            let ids := ids.toArray.map mkIdent
            pure (← `(letDecl| : _ := fun $ids* : $type => $c),
                  ← `(∀ $ids:ident* : $type, _))
        | .let_def id args type e => do
            let args ← args.toArray.mapM (fun (x, type) =>
              `(Lean.Parser.Term.letIdBinder| ($(mkIdent x) : $type)))
            let t ← `(let $(mkIdent id) $args* $[: $type]? := $e; $c)
            let decl ← `(letDecl| : _ := $t:term)
            pure (decl, child_concl)
        | .assume p =>
            pure (← `(letDecl| : _ := $(← mk_assume p c)),
                  ← `($p → _))
        | .is_some p reason => withRef p do
            let vars ← if children.isEmpty then this_term
              else ex_pattern ((ex_vars p).map (·.1))
            let t ← `(have $vars:term : $p := $(← tactic reason); $c)
            let decl ← `(letDecl| : _ := $t:term)
            pure (decl, child_concl)
        | .if_otherwise _ _ _ concl => do
            let concl := concl.getD (panic "translate")
            let ts ← List.toArray <$> children.mapM (translate_case concl)
            pure (← `(letDecl| : _ := Classical.byCases $ts*), concl)
        | .biconditional p _ q _ => do
            let [fb, rb] := children | panic! "bad biconditional"
            let ts := #[← translate_case q fb, ← translate_case p rb]
            pure (← `(letDecl| : _ := Iff.intro $ts*), ← `(p ↔ q))
        | .case cases concl =>
            let ts ← List.toArray <$> children.mapM (translate_case concl)
            let d ← multi_or (cases.map Prod.fst)
            let disj ← withRef (cases.getLast!.fst) `(show $d by default)
            let f ← Lean.mkIdent <$> match ts.size with
              | 2 => pure ``Or.elim
              | 3 => pure ``Or.elim3
              | _ => throwError "translate: unimplemented"
            let t ← `($f $disj $ts*)
            pure (← `(letDecl| : _ := $t), concl)
        | .group _ => panic! "group unexpected"
      let (r, rest_concl) ← translate top parent_ex prop concl rest
      let t := `(have $decl:letDecl; $r)
      let t ←
            if let `(letDecl| : _ := $u) := decl then
              if r == (← this_term) then pure u    -- shorten proof
              else t
            else t
      pure (t, rest_concl)

-- proofs

public inductive _Proof where
  | steps (l: List ProofStep)
  | proof_by (r: Option Reason)

def is_implicit_let (env: List Name) : Term → Option Ident
  | `($x:ident ∈ $_) =>
      if x.getId ∈ env then none else some x
  | _ => none

def elim_implicit_let (env: List Name) : List Term → CoreM (List ProofStep)
  | [] => pure []
  | u :: rest => do
      let (us, env) ← match is_implicit_let env u with
        | .some x => do
          let anon_type ← `(_)
          pure $ ([ProofStep.let [x.getId] anon_type, .assume u],
                  (x.getId :: env))
        | none => pure ([.assume u], env)
      pure $ us ++ (← elim_implicit_let env rest)

public def with_implicit_let (env: List Name) (steps: List ProofStep) : CoreM (List ProofStep) :=
  match steps with
    | [] => pure []
    | step :: rest => do
        let steps ← match step with
          | .assume t =>
              let ts := split_and t
              if ts.any (fun u => (is_implicit_let env u).isSome)
                then elim_implicit_let env ts else pure [step]
          | _ => pure [step]
        do pure $ steps ++ (← with_implicit_let (steps.flatMap step_decl_vars ++ env) rest)

def find_conclusion (concl: Term) : List ProofStep → CoreM (List ProofStep × List ProofStep)
  | [] => throwError "no matching conclusion found in if/otherwise block"
  | step :: steps =>
      if step_conclusion step == .some concl then pure ([step], steps)
      else map_pair_fst (step :: ·) <$> find_conclusion concl steps

partial def infer_conclusions : List ProofStep → CoreM (List ProofStep)
  | [] => pure []
  | step :: steps => do
      let (step, extra) ← match step with
        | .if_otherwise p ts fs concl => do
            let (ts, fs) ← mapM_pair infer_conclusions (ts, fs)
            match concl with
              | .some concl =>
                  let step := .if_otherwise p
                      (append_concl ts concl) (append_concl fs concl) (.some concl)
                  pure (step, [])
              | .none => match ts.getLast? with
                | .some (.assert concl _) =>
                    let (fs, extra) ← find_conclusion concl fs
                    pure (.if_otherwise p ts fs (.some concl), extra)
                | _ => throwError "missing conclusion in if/otherwise block"
        | .biconditional p fs q rs =>
            pure (.biconditional p (← infer_conclusions fs) q (← infer_conclusions rs), [])
        | .case cases concl =>
            pure (.case (← mapM_snd infer_conclusions cases) concl, [])
        | .group steps => pure (.group (← infer_conclusions steps), [])
        | _ => pure (step, [])
      (step :: ·) <$> infer_conclusions (extra ++ steps)

-- Remove any let or assume that is not an assertion and has no children.
partial def trim_blocks (blocks: List Block): List Block :=
  let trim: Block → Option Block | ⟨step, blocks⟩ => match step with
    | .let .. | .let_def .. | .assume .. =>
        let blocks := trim_blocks blocks
        if blocks.isEmpty then .none else .some ⟨step, blocks⟩
    | _ => .some ⟨step, blocks⟩
  blocks.flatMap ((·.toList) ∘ trim)

public def translate_proof (implicit: List Name) (init_steps: List ProofStep) (thm: Term)
        : _Proof → TermElabM Term
  | .steps steps => do
      let steps ← match steps with
          | .let .. :: _ => pure steps    -- do not insert init steps
          | _ => pure $ init_steps ++ steps
      let steps ← with_implicit_let [] steps
      let steps ← infer_conclusions steps
      let blocks := infer_blocks steps
      trace[natural.tree_pre] pretty ("tree before resolving:\n" ++ (← show_blocks blocks))
      let blocks ← with_implicit implicit (blocks.mapM resolve_block)
      trace[natural.tree] pretty ("\n" ++ (← show_blocks blocks))
      let blocks := trim_blocks blocks
      (·.1) <$> translate True [] (← `(())) none blocks
  | .proof_by (.some (.by_definition_of i)) => do
      let q := i.getId
      let .some info ← global_info q | throwError s!"type not found: {q}"
      let .some val := info.value? | throwError "no value"
      unless val.isAppOf ``Quotient do throwError "not a quotient type"
      let qvars := (bound_vars thm).filterMap (fun (x, binding) =>
        binding.bind (fun (op, type) =>
          if op == ":" && Syntax.getId type == q then some (mkIdent x) else none))
      if qvars == [] then throwError "no arguments of given type"
      let ind ← qvars.mapM (fun x => `(tactic| cases $x:ident using Quotient.ind))
      `(by
        intros $(qvars.toArray)*
        $(ind.toArray)*
        apply Quotient.sound
        default)
  | .proof_by r => tactic r

public def of_proof: TSyntax `proof → CoreM _Proof
  | `(proof| $steps:case_unit*) => do
        pure $ .steps $ List.flatten (← steps.toList.mapM of_case_unit)
  | `(proof| By $r:reason .) => do pure $ .proof_by (← of_reason r)
  | _ => throwError "unknown proof"
