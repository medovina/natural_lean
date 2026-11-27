module

public import Lean.CoreM
import Natural.Grammar
import Natural.Init
public import Natural.Util

open Lean
open Lean.Elab
open Lean.Elab.Term
open Lean.Meta
open Lean.PrettyPrinter
open Lean.Syntax

namespace Natural

public def of_id_list : TSyntax ``id_list → CoreM (List Ident)
  | `(id_list| $id:ident $[, $ids:ident $_:comma_ahead]* $[$[,]? and $id2:ident]?) => do
      pure $ [id] ++ ids.toList ++ id2.toList
  | _ => throwError "unknown id_list"

public def of_natural_name (stx: Syntax) : CoreM Ident := do
  -- The name we receive here is wrapped in a syntax category such as natural_property,
  -- so we must look below the top-level tag.
  let s := stx[0]

  let (_cat, name) ← match s with
    | `(name1| $_i:ident) => do
        (lookup_name1 (← getEnv) s).getDM (throwError "unknown name1")
    | `(name2| $_i:ident $_j:ident) => do
        (lookup_name2 (← getEnv) s).getDM (throwError "unknown name2")
    | _ => throwError "unknown name"
  mkIdentFromRef name (canonical := true)

public partial def of_natural_type (ntype: TSyntax `natural_type) : CoreM Term :=
  withRef ntype do match ntype with
    | `(natural_type| type)
    | `(natural_type| types) => `(Type)
    | `(natural_type| $n:natural_type_name) => of_natural_name n
    | `(natural_type| $n:natural_type_name of $t:natural_type) => do
        `($(← of_natural_name n) $(← of_natural_type t))
    | _ => throwError "unknown natural_type"

-- Retrieve the string constant from syntax matching one of our categories
-- such as 'rel_op' or 'op'.
def syntax_atom (t: TSyntax α): String := match t.raw with
  | .node _ _ #[.atom _ val]
  | .node _ _ #[.node _ _ #[.atom _ val]] => val
  | _ => panic! "syntax_atom"

def of_multi_specifier : TSyntax `multi_specifier → List Term → CoreM (List Term)
  | `(multi_specifier| $_:_at_least) => fun ts => List.singleton <$> multi_or ts
  | `(multi_specifier| $_:_at_most) => at_most
  | `(multi_specifier| $_:_exactly) => precisely_one
  | _ => fun _ => throwError "unknown multi_specifier"

def op_map := [
  ("·", "*"),
  ("−", "-"), -- map minus sign to hyphen
  ("|", "∣")  -- map vertical bar to division symbol
  ]

public def map_op (op: String) := (op_map.lookup op).getD op

public def of_op (op: TSyntax α): String := map_op (syntax_atom op)

-- A map from infix operators to their associated type classes in Lean.
-- For example, Lean elaborates (x + y) to (Add.add x y).
def infix_op_class := [
  ("+", `add, ``Add), ("-", `sub, ``Sub),
  ("*", `mul, ``Mul), ("/", `div, ``Div), ("%", `mod, ``Mod),
  ("^", `pow, ``Pow),
  ("∪", `union, ``Union), ("∩", `inter, ``Inter),
  ("<", `lt, ``LT), ("≤", `le, ``LE), ("≈", `Equiv, ``HasEquiv),
  ("∈", `mem, ``Membership), ("⊆", `Subset, ``HasSubset), ("⊂", `SSubset, ``HasSSubset),
  ("∣", `dvd, ``Dvd) ]

-- Infix operators that are represented by functions, not type classes.
def extra_infix := [("∘", ``Function.comp), (">", ``GT.gt), ("≥", ``GE.ge)]

def prefix_op_class := [ ("-", `neg, ``Neg) ]

def lookup_op_attr (op: String) : CoreM (Option OpInfo) := lookup_assoc op_extension op

public def lookup_op (op: String) (kind: OpKind) : CoreM (Option OpInfo) :=
  let table := match kind with
    | .infix => infix_op_class
    | .prefix => prefix_op_class
    | .postfix
    | .mixfix => []
  match table.lookup op with
    | .some (fname, cl) =>
        pure $ .some ⟨op, .none, kind, .some cl, .none, fname, .anonymous, 0, []⟩
    | .none => lookup_op_attr op

def build_op (kind: OpKind) (op: String) (args: List Term): CoreM Term := do
  let ns := ((← lookup_op_attr op).map (·.ns)).getD .anonymous
  pure $ apply_op ns kind op args

public def build_infix (t: Term) (op: String) (u: Term) : CoreM Term :=
  build_op .infix op [t, u]

def fun_to_op (n: Name) : Option String :=
  extra_infix.findSome? (fun (op, name) =>
    if n == name then .some op else .none) <|>
  infix_op_class.findSome? (fun (op, fn, type) =>
    if n == type ++ fn then .some op else .none)

def super_char (s: Syntax) : Char := (s.getArg 0).getAtomVal.front

def super_string (table: List (Char × Char)) (a: TSyntaxArray α) : String :=
  let chars := a.map (fun s => (table.lookup (super_char s)).get!)
  String.ofList chars.toList

def of_some_or_no : TSyntax ``some_or_no → CoreM Bool
  | `(some_or_no| some)
  | `(some_or_no| $_:_a) => pure true
  | `(some_or_no| no) => pure false
  | _ => throwError "unknown some_or_no"

-- expr

partial def of_super_expr : TSyntax `super_expr → CoreM Term
  | `(super_expr| $ds:super_digit*) =>
      pure $ mkNatLit (super_string super_digits ds).toNat!
  | `(super_expr| $cs:super_letter*) =>
      pure $ mkIdent (Name.mkSimple (super_string super_letters cs))
  | `(super_expr| $e:super_expr ⁺ $f:super_expr) => do
      `($(← of_super_expr e) + $(← of_super_expr f))
  | _ => throwError "unknown super_expr"

def super_id : TSyntax `super_expr → Option Ident
  | `(super_expr| $c:super_letter) =>
        some $ mkIdent (Name.mkSimple (super_char c).toString)
  | _ => none

def apply_tf (b: Bool) (t: Term): CoreM Term :=
  if b then pure t else `(¬ $t)

def of_is_tf : TSyntax ``is_tf → CoreM Bool
  | `(is_tf| is true) => pure true
  | `(is_tf| is false) => pure false
  | _ => throwError "unknown is_tf"

public partial def resolve_left (s: Syntax): CoreM Term := withRef s do
  match s with
    | `(_app_or_mul $t:term $u:term) => do
       let (t, u) ← mapM_pair resolve_left (t, u)
       `($t $u)
    | _ => match s with
      | .node info kind args => do
          let args ← args.mapM resolve_left
          pure ⟨.node info kind args⟩
      | _ => pure ⟨s⟩

def try_elab [Monad m] [MonadExcept Exception m] {α: Type u}
        (fns: List (α → m β)) (expr: α): m (Option β) := match fns with
  | [] => pure none
  | f :: rest =>
      try some <$> f expr
      catch ex =>
        match ex with
        | Lean.Exception.internal id _ =>
          if id == unsupportedSyntaxExceptionId then try_elab rest expr
          else throw ex
        | _ => throw ex

public def elab_expr (expr: Syntax): CoreM Term := do
  let fns : List NaturalElab :=
    (naturalElabAttribute.getEntries (← getEnv) expr.getKind).map (·.value)
  let (stx, bound, type) ← (← try_elab fns expr).getDM
    (throwError s!"unknown expr: {expr}")
  match bound with
    | #[] => pure stx
    | _ => `(_bind $bound:ident*, $type:term, $stx:term)

def apply2 (r : Ident) (e f: Term) : CoreM Term :=
    match fun_to_op r.getId with
      | .some op => build_infix e op f
      | .none => `($r $e $f)

def of_opt_not : TSyntax ``opt_not → CoreM Bool
  | `(opt_not| not) => pure false
  | `(opt_not| ) => pure true
  | _ => throwError "unknown opt_not"

def ungroup : Term → List Term
  | `(_group $t $u) => [t, u]
  | t => [t]

def and_e_t (x y: Term → CoreM Term): Term → CoreM Term :=
  fun e => do mk_and (← x e) (← y e)

public def fresh_var_name (n: Name) : CoreM Ident := mkIdent <$> mkFreshUserName n

def fresh_var : CoreM Ident := fresh_var_name `x

def apply_self (x: Term) (t: Term) : Term :=
  ⟨subst_term x `_self t⟩

def of_some_or_unique : TSyntax ``_some_or_unique → CoreM Bool
  | `(_some_or_unique| some) => pure false
  | `(_some_or_unique| the unique) => pure true
  | _ => throwError "unknown _some_or_unique"

public def of_thm_name: TSyntax ``thm_name → CoreM Ident
  | `(thm_name| $i:ident) => pure i
  | _ => throwError s!"unknown thm_name"

public def of_label: TSyntax ``label → CoreM Name
  | `(label| $i:ident) => pure i.getId
  | _ => throwError "unknown label"

def of_thm_ref: TSyntax `thm_ref → CoreM Ident
  | `(thm_ref| $n:thm_name) => of_thm_name n
  | `(thm_ref| part ( $l:label )) => do
      let l ← of_label l
      pure (mkIdent (`_part ++ l))
  | _ => throwError s!"unknown thm_ref"

public def of_reference: TSyntax `reference → CoreM (List Ident)
  | `(reference| $[$n:thm_ref] and*) => n.toList.mapM of_thm_ref
  | `(reference| the fact that $_p:prop)
  | `(reference| $_:assumption $[that $_p:prop]?) => pure []  -- ignore prop for now
  | `(reference| the inductive hypothesis) => pure []
  | _ => throwError s!"unknown reference"

-- A dummy function representing the statement "the theorem holds for a certain x".
-- After code generation we replace the name "_holds" with an auxiliary theorem name.
def _holds : String → α → Prop := panic! "_holds"

mutual

partial def of_if_case : TSyntax `if_case → CoreM (Term × Term)
  | `(if_case| $e:expr if $p:prop |) => pairM (of_expr e) (of_prop1 p)
  | _ => throwError "unknown if_case"

public partial def of_expr (expr: TSyntax `expr): CoreM Term := withRef expr do
  match expr with
    | `(expr| $n:num) => pure n
    | `(expr| $i:ident) => pure i
    | `(expr| Prop) => `(Prop)
    | `(expr| $e:expr $s:super_expr) =>
          let (e, se) ← pairM (of_expr e) (of_super_expr s)
          match super_id s with
          | .some id =>  -- could be either exponentiation or postfix op, e.g. Sᶜ
              `(_super $e $se $id)  -- resolve ambiguity later
          | .none => `($e ^ $se)
    | `(expr| $e:expr → $f:expr) => `($(← of_expr e) → $(← of_expr f))
    | `(expr| $e:mixfix_expr) => of_mixfix e
    | `(expr| $e:expr$f:expr)
    | `(expr| $e:expr ( $f:expr )) => `(_app_or_mul $(← of_expr e) $(← of_expr f))
    | `(expr| ( $e:expr )) => of_expr e
    | `(expr| ( $e:expr , $f:expr)) => `( ($(← of_expr e), $(← of_expr f)) )
    | `(expr| { $es:expr,* }) => do
        let es ← es.getElems.mapM of_expr
        `({ $es:term,* })
    | `(expr| { $cs:if_case* $last:expr otherwise }) => do
        let cs ← cs.mapM of_if_case
        let last ← of_expr last
        cs.foldrM (fun (e, p) rest => `(if _ : $p then $e else $rest)) last
    | `(expr| $i:ident [ $e:expr ]) => `($(id_append i `mk_quot) $(← of_expr e))
    | `(expr| $s:_some_or_unique $i:ident : $type:expr such that $p:prop) => do
        let unique ← of_some_or_unique s
        let type ← of_expr type
        let p ← of_prop1 p
        let e ← mk_exists_or_unique unique [(i, .some (":", type))] p
        `(Classical.choose (show $e from by default))
    | _ => match parse_op_opt expr with
      | .some (kind, op, ts) =>
          build_op kind (map_op op) (← ts.mapM (fun e => of_expr ⟨e⟩))
      | _ => elab_expr expr

public partial def of_type : TSyntax ``type → CoreM Term
  | `(type| $e:expr) => of_expr e
  | _ => throwError "unknown type"

partial def of_ids_type : TSyntax ``ids_type → CoreM (List Ident × BinderOp × Term)
  | `(ids_type| $xs:ident,* $op:binder_op $t:type) => do
    pure (xs.getElems.toList, syntax_atom op, ← of_type t)
  | _ => throwError "unknown ids_type"

partial def of_rel_prop (prop: TSyntax `rel_prop): CoreM Term := withRef prop do
  let rec build : List Term → List String → CoreM (List Term)
    | _, [] => pure []
    | t :: u :: ts, op :: ops =>
        .cons <$> build_infix t op u <*> build (u :: ts) ops
    | _, _ => panic! "of_rel_prop"
  match prop with
    | `(rel_prop| $a:expr $op:rel_op $b:expr $[$ops:rel_op $cs:expr]*) => do
          let ts ← (a :: b :: cs.toList).mapM of_expr
          let ops := (op :: ops.toList).map of_op
          multi_and (← build ts ops)
    | _ => throwError "unknown rel_prop"

partial def of_mixfix (stx: Syntax): CoreM Term := do
  let kind := stx.getKind
  let ns := ((← lookup_op_attr kind.toString).map (·.ns)).getD .anonymous
  let notation_kind := "term" ++ (String.join $ stx.getArgs.toList.map (fun a =>
    if a.isAtom then a.getAtomVal else "_"))
  let args ← stx.getArgs.mapM (fun a => do
    if a.isAtom then pure a else of_expr ⟨a⟩)
  pure ⟨Syntax.node (stx.getInfo?.get!) (ns ++ .mkSimple notation_kind) args⟩

partial def of_multi_or (prop: TSyntax `multi_or): CoreM Term := withRef prop do
  match prop with
    | `(multi_or| $s:multi_specifier one of $es,* is true) => do
          of_multi_specifier s (← es.getElems.toList.mapM of_rel_prop) >>= multi_and
    | _ => throwError "unknown multi_or"

public partial def of_ids_types : TSyntax `ids_types → CoreM IdVars
  | `(ids_types| $[$ids:ids_type] and*) => do
      ids.toList.flatMapM (fun i => do
        let (xs, type) ← of_ids_type i
        pure $ xs.map (·, type))
  | `(ids_types| $t:natural_type $ids:id_list) => do
      let type ← of_natural_type t
      let xs ← of_id_list ids
      pure $ xs.map (·, ":", type)
  | _ => throwError "unknown ids_types"

public partial def of_for_all_ids : TSyntax ``for_all_ids → CoreM IdVars
  | `(for_all_ids| $_:_for_all $ids_type:ids_types) => of_ids_types ids_type
  | _ => throwError "unknown for_all_ids"

partial def of_for_all_opt_with : TSyntax ``for_all_opt_with → CoreM (IdVars × Term)
  | `(for_all_opt_with| $f:for_all_ids $[with $p:rel_prop]?) => do
    pure (← of_for_all_ids f, (← p.mapM of_rel_prop).getD mk_true)
  | _ => throwError "unknown for_all_opt_with"

-- natural language

public partial def of_adjective : TSyntax ``adjective → CoreM (Term → CoreM Term)
  | `(adjective| only) => pure (fun _x => pure mk_true)
  | `(adjective| $n:natural_property) => do
      let a ← of_natural_name n
      pure fun e => `($a $e)
  | _ => throwError "unknown adjective"

partial def of_comp_adjective_phrase :
      TSyntax ``comp_adjective_phrase → CoreM (Term → CoreM Term)
  | `(comp_adjective_phrase| $c:natural_comparative than $f:expr) => do
        let a ← of_natural_name c
        let f ← of_expr f
        pure fun e => apply2 a e f
  | _ => throwError "unknown comp_adjective_phrase"

partial def of_adjective_phrase : TSyntax `adjective_phrase → CoreM (Term → CoreM Term)
  | `(adjective_phrase| $a:adjective) => of_adjective a
  | `(adjective_phrase| $cp:comp_adjective_phrase) => of_comp_adjective_phrase cp
  | _ => throwError "unknown adjective_phrase"

partial def of_noun_e_e_t : TSyntax ``noun_e_e_t → CoreM Ident
  | `(noun_e_e_t| $n:natural_attribute) => of_natural_name n
  | _ => throwError "unknown noun_e_e_t"

partial def of_nominal_e_e_t :
        TSyntax `nominal_e_e_t → CoreM (Term → Term → CoreM Term)
  | `(nominal_e_e_t| $n:noun_e_e_t) => do
      let n ← of_noun_e_e_t n   -- e.g. "divisor"
      pure fun e f =>
        match ungroup f with
          | [f] => apply2 n e f
          | fs => pure $ Lean.Syntax.mkApp n (e :: fs).toArray
  | `(nominal_e_e_t| $a:adjective $nom:nominal_e_e_t) => do
      let a ← of_adjective a
      let nom ← of_nominal_e_e_t nom
      pure fun e f => do mk_and  (← a e) (← nom e f)
  | _ => throwError "unknown nominal_e_e_t"

partial def of_noun_phrase_e : TSyntax `noun_phrase_e → CoreM Term
  | `(noun_phrase_e| $e:expr) => of_expr e
  | `(noun_phrase_e| $e:expr $_:_and $f:expr) => do
      `(_group $(← of_expr e) $(← of_expr f))
  | `(noun_phrase_e| $_:_the $c:collection) => elab_expr c
  | `(noun_phrase_e| itself) => pure (mkIdent `_self)
  | _ => throwError "unknown noun_phrase"

partial def of_nominal_e_t : TSyntax `nominal_e_t →
        CoreM (Option Term × (Term → CoreM Term))
  | `(nominal_e_t| $t:natural_type) => do
      pure (.some (← of_natural_type t), fun _e => pure mk_true)
  | `(nominal_e_t| $n:nominal_e_e_t of $f:noun_phrase_e) => do
      let n ← of_nominal_e_e_t n
      let f ← of_noun_phrase_e f
      pure (.none, fun e => n e f)
  | `(nominal_e_t| $n:nominal_e_t with $np:noun_phrase_e_et_t) => do
      let (type, n) ← of_nominal_e_t n
      let np ← of_noun_phrase_e_et_t np
      pure (type, fun e => do mk_and (← n e) (← np e (fun _x => pure mk_true)))
  | `(nominal_e_t| $a:adjective $n:nominal_e_t) => do
      let (type, n) ← of_nominal_e_t n
      pure (type, and_e_t (← of_adjective a) n)
  | `(nominal_e_t| $n:nominal_e_t $ap:comp_adjective_phrase) => do
      let (type, n) ← of_nominal_e_t n
      pure (type, and_e_t n (← of_comp_adjective_phrase ap))
  | `(nominal_e_t| $n:nominal_e_t that $vp:verb_phrase) => do
      let (type, n) ← of_nominal_e_t n
      pure (type, and_e_t n (← of_verb_phrase vp))
  | _ => throwError "unknown nominal_e_t"

partial def of_noun_phrase_e_e_t : TSyntax `noun_phrase_e_e_t →
        CoreM ((Term → Term → CoreM Term) × Option Ident)
  | `(noun_phrase_e_e_t| $_:a_or_some $nom:nominal_e_e_t $v:ident ?) =>
      of_nominal_e_e_t nom <&> (·, v)
  | _ => throwError "unknown noun_phrase_e_t"

partial def of_noun_phrase_e_t : TSyntax `noun_phrase_e_t →
        CoreM (Option Term × (Term → CoreM Term))
  | `(noun_phrase_e_t| $_:_a $nom:nominal_e_t) => of_nominal_e_t nom
  | _ => throwError "unknown noun_phrase_e_t"

partial def of_noun_phrase_et_t :
        TSyntax ``noun_phrase_et_t → CoreM ((Term → CoreM Term) → CoreM Term)
  | `(noun_phrase_et_t| $_:_every $nom:nominal_e_t) => do
      let (type, nom) ← of_nominal_e_t nom
      pure $ fun p => do
        let x ← fresh_var
        let t ← nom (← `($x))
        let u ← p (← `($x))
        `(∀ $x $[: $type]?, $(← mk_implies t (apply_self x u)))
  | _ => throwError "unknown noun_phrase_et_t"

partial def of_noun_phrase_e_et_t :
        TSyntax `noun_phrase_e_et_t → CoreM (Term → (Term → CoreM Term) → CoreM Term)
  | `(noun_phrase_e_et_t| no $nom:nominal_e_e_t) => do
      let nom ← of_nominal_e_e_t nom
      let x ← fresh_var
      pure $ fun e p => do
        let t ← nom (← `($x)) e
        let u ← p (← `($x))
        `(¬ ∃ $x:ident, $(← mk_implies t u))
  | _ => throwError "unknown noun_phrase_e_et_t"

partial def of_predicative_e : TSyntax `predicative_e → CoreM Term
  | `(predicative_e| $np:noun_phrase_e) => of_noun_phrase_e np
  | _ => throwError "unknown predicative_e"

partial def of_predicative_e_t : TSyntax `predicative_e_t → CoreM (Term → CoreM Term)
  | `(predicative_e_t| $ap:adjective_phrase) => of_adjective_phrase ap
  | `(predicative_e_t| $np:noun_phrase_e_t) =>
        (of_noun_phrase_e_t np) <&> (·.2)
  | _ => throwError "unknown predicative"

partial def of_verb_e_e_t : TSyntax ``verb_e_e_t → CoreM (Term → Term → CoreM Term)
| `(verb_e_e_t| $r:natural_relation) => do
    let r ← of_natural_name r
    pure (apply2 r)
 | _ => throwError "unknown verb"

partial def of_verb_phrase : TSyntax `verb_phrase → CoreM (Term → CoreM Term)
  | `(verb_phrase| has $np:noun_phrase_e_e_t) => do  -- e.g. "has a prime divisor"
      let (np, v) ← of_noun_phrase_e_e_t np
      pure fun e => do
        let x ← v.getDM fresh_var
        let t ← np (← `($x)) e
        `(∃ $x:ident, $t)
  | `(verb_phrase| has $np:noun_phrase_e_et_t) => do  -- e.g. "has no divisor"
      let np ← of_noun_phrase_e_et_t np
      pure $ fun e => np e (fun _x => pure mk_true)
  | `(verb_phrase| is $n:opt_not $p:predicative_e_t) => do  -- e.g. "is even"
        let n ← of_opt_not n
        let p ← of_predicative_e_t p
        pure fun e => p e >>= apply_tf n
  | `(verb_phrase| are $p:predicative_e) => do
      let p ← of_predicative_e p
      pure $ fun (e : Term) =>
        match e, p with
        | `(fun $x:ident => $e), `(fun $y:ident => $p) =>
            let p := subst_term x y.getId p
            `(∀ $x, $(⟨e⟩):term ↔ $(⟨p⟩):term)
        | _, _ => throwError "of_verb_phrase: unexpected"
  | `(verb_phrase| $v:verb_e_e_t $n:noun_phrase_e) => do   -- e.g. "divides x"
      let v ← of_verb_e_e_t v
      let n ← of_noun_phrase_e n
      pure (fun e => v e (apply_self e n))
  | `(verb_phrase| $v:verb_e_e_t $n:noun_phrase_et_t) => do  -- e.g. "divides every integer"
      let v ← of_verb_e_e_t v
      let n ← of_noun_phrase_et_t n
      pure (fun e => n (v e))
  | _ => throwError "unknown verb phrase"

-- prop

partial def of_var_list : TSyntax `var_list → CoreM (IdVars × Option Term)
  | `(var_list| $i:ids_types) => of_ids_types i <&> (·, none)
  | `(var_list| $a:adjective function $f:ident : $type:type) => do
      pure ([(f, ":", ← of_type type)],
            some $ ← (← of_adjective a) f)
  | _ => throwError "unknown var_list"

partial def apply_holds (ids_types: IdVars) : Term → CoreM Term
  | `(_holds "" _) => match ids_types with
      | [(x, _)] => `(_holds "" $x)
      | _ => throwError "multiple variables unexpected"
  | `(_holds $_ $_) => throwError "extra holds clause"
  | t => pure t

partial def of_prop1 (prop: TSyntax `prop): CoreM Term := withRef prop do
  match prop with
    | `(prop| $np:noun_phrase_e $vp:verb_phrase) => do
          let n ← of_noun_phrase_e np
          (← of_verb_phrase vp) n
    | `(prop| $np:noun_phrase_et_t $vp:verb_phrase) => do
          (← of_noun_phrase_et_t np) (← of_verb_phrase vp)
    | `(prop| $e:expr $b:is_tf) => apply_tf (← of_is_tf b) (← of_expr e)
    | `(prop| $e:rel_prop $b:is_tf ?) =>
          apply_tf ((← b.mapM of_is_tf).getD true) (← of_rel_prop e)
    | `(prop| $m:mixfix_prop) => of_mixfix m
    | `(prop| $p:prop $_:_and $q:prop)
    | `(prop| $p:prop , and $q:prop)
    | `(prop| $p:prop and also $q:prop) => do `($(← of_prop1 p) ∧ $(← of_prop1 q))
    | `(prop| $_:_either ? $p:prop or $q:prop) => do `($(← of_prop1 p) ∨ $(← of_prop1 q))
    | `(prop| $p:prop implies $q:prop)
    | `(prop| $_:_if $p:prop $[,]? then $q:prop) => do `($(← of_prop1 p) → $(← of_prop1 q))
    | `(prop| $p:prop $_:_iff $q:prop) => do `($(← of_prop1 p) ↔ $(← of_prop1 q))
    | `(prop| $f:for_all_opt_with $[,]? $p:prop)
    | `(prop| $p:prop $f:for_all_opt_with) => do
          let (ids_types, w) ← of_for_all_opt_with f
          let p ← of_prop1 p >>= apply_holds ids_types
          mk_for_all ids_types (← mk_implies w p)
    | `(prop| $_:_there $_:_exists $s:some_or_no ? $[$u:_unique]? $ep:exists_phrase) => do
          let t ← of_exists_phrase u.isSome ep
          let b ← s.elim (pure true) of_some_or_no
          apply_tf b t
    | `(prop| $p:prop $_:_for some $ids_types:ids_types) => do
          let ids_types ← of_ids_types ids_types
          let p ← of_prop1 p >>= apply_holds ids_types
          mk_exists ids_types p
    | `(prop| $_:_either ? $p:prop , or $q:prop) => do `($(← of_prop1 p) ∨ $(← of_prop1 q))
    | `(prop| $m:multi_or) => of_multi_or m
    | `(prop| $_:have_contradiction) => pure mk_false
    | `(prop| $_:thm_holds) => `(_holds "" _)
    | `(prop| $_:thm_holds for $e:expr) => `(_holds "" $(← of_expr e))
    | `(prop| $_:thm_holds for $x:ident = $e:expr) =>
        `(_holds $(mkStrLit (id_str x)) $(← of_expr e))
    | stx => throwError s!"unknown prop: {stx}"

partial def of_exists_phrase (unique: Bool) (phrase: TSyntax `exists_phrase) : CoreM Term :=
  withRef phrase do match phrase with
    | `(exists_phrase| $vp:var_list $[such that $p:prop]?) => do
        let (vars, cond) ← of_var_list vp
        mk_exists_or_unique unique vars (← opt_and cond (← p.mapM of_prop1))
    | `(exists_phrase| $nom:nominal_e_t) => do
        let (type, nom) ← of_nominal_e_t nom
        let x ← fresh_var
        let t ← nom (← `($x))
        let vars := [(x, type.map (":", ·))]
        mk_exists_or_unique unique vars t
    | _ => throwError "unknown exists_phrase"

end

def nice_names :=
  [`x, `y, `z] ++ ('a' ... 'e').toList.map (Name.mkSimple ·.toString)

-- Rename vars x✝, x✝¹, x✝², ... generated by fresh_var to have
-- nice names x, y, z, a, b, ...
def fix_vars (t: Term): Term :=
  let vars := all_vars t
  let to_map := (all_vars t).filter (fun v =>
    v.hasMacroScopes && v.eraseMacroScopes == `x)
  let names := nice_names.removeAll vars
  let map := to_map.zip names
  ⟨map_vars map t.raw⟩

public def of_prop (prop: TSyntax `prop) : CoreM Term :=
  fix_vars <$> of_prop1 prop

def is_declared (n: Name): MetaM Bool := do
  pure $ (← getLCtx).usesUserName n || (← is_global n)

def type_matches_name (type: Expr) (n: Name) :=
  (type.getAppFnArgs).1 == n

def is_type_in_class (type: Expr) (cl: Name): MetaM Bool := do
  if type.isArrow then pure false else
  let inst ← mkAppM cl #[type]
  match (← trySynthInstance inst) with
    | LOption.some _ => pure true
    | _ => pure false

def matches_op (kind: OpKind) (t: Term) (info: OpInfo): TermElabM Bool :=
  (kind == info.kind && ·) <$> do
  let type ← elab_type_of t
  pure $ (← info.cls.anyM (fun cl => is_type_in_class type cl)) ||
         info.type.any (fun t => type_matches_name type t)

public abbrev LocalEnv := List (Name × Term)    -- maps name to type

def member_type_opt (type: Expr): Option Expr :=
  match type.getAppArgs with
    | #[u] => .some u
    | _ => .none

def member_type (s: Term): TermElabM Expr := do
  let type ← elab_type_of s
  (member_type_opt type).getDM (throwError s!"expected container type: {type}")

-- Bind the given variables with their types, then run f.
public def with_vars (vars: Vars) (f: TermElabM α) : TermElabM α := match vars with
  | [] => f
  | (name, binder) :: rest => do
      let type ← match binder with
        | .none => pure $ Lean.mkConst ``Unit  -- just a guess
        | some (":", type) => elab_type type
        | some ("∈", s) => member_type s
        | _ => throwError "with_vars: unknown binder op"
      withLocalDecl name .default type (fun _var => with_vars rest f)

public def with_id_vars (id_vars: IdVars) (f: TermElabM α) : TermElabM α :=
  let vars := map_fst TSyntax.getId id_vars
  with_vars vars f

public def with_local (le: LocalEnv) (f: TermElabM α) : TermElabM α :=
  with_vars (le.map (fun (x, type) => (x, ":", type))) f

-- Infer the type of a term in an environment with the given local variables.
public def infer_fun_type (args: LocalEnv) (ret_type: Option Term) (t: Term)
        : TermElabM Expr := match args with
  | [] => ret_type.elim (elab_type_of t) elab_type
  | (x, type) :: rest => do
        let type ← elab_type type
        let u ← withLocalDecl x .default type (fun _var => infer_fun_type rest ret_type t)
        mkArrow type u

def can_coerce (t u : Expr) : MetaM Bool := do
  withLocalDeclD `x t (fun x => do
    pure $ (← coerceSimple? x u) matches LOption.some _)

public def convert_to (type: Expr) (u: Term): TermElabM Term := do
  match type.app2? ``Subtype with
    | .some (base_type, _fn) =>
        let u_type ← elab_type_of u
        if !(← can_coerce u_type type) && (← can_coerce u_type base_type) then
          `(⟨$u, by default⟩) -- prove that u belongs to the expected subtype
        else pure u
    | .none => pure u

def resolve_app_or_mul (t u: Term): TermElabM Term := do
  match t with
    | `($_:num) => `($t * $u)
    | _ =>
        let type ← elab_type_of t
        if ← is_type_in_class type `Mul then `($t * $u) else match type.arrow? with
          | .some (arg_type, _) =>
              let arg_type ← whnfR arg_type
              `($t $(← convert_to arg_type u))
          | .none => `($t $u)

mutual

-- Resolve the terms in an expression such as (t ∈ u).
partial def resolve_mem (t u: Term): TermElabM (Term × Term) := do
  let (t, u) ← mapM_pair resolve (t, u)
  let t_type ← elab_type_of t
  let m := member_type_opt (← elab_type_of u)
  if (← m.anyM (fun m => do pure $ ! (← isDefEq t_type m) && (← can_coerce t_type m))) then
    pure (← `(↑ $t), u)  -- need a coercion for Lean to find a Membership instance
  else pure (t, u)

-- Resolve ambiguities in a term.  For example, a(b) will become either a product a · b
-- or a function call, depending on the type of a.  When necessary, resolution also
-- inserts coercions and proofs that values belong to subtypes.
public partial def resolve (s: Syntax) : TermElabM Term := withRef s do
  match s with
    | `($n:num) => pure n
    | `($i:ident) => do
        let n := i.getId
        if n.toString.contains "_@" then pure ⟨s⟩ else
        if (← is_declared n) then pure ⟨s⟩ else
          let vars := n.toString.toList.map (fun c => Name.mkSimple c.toString)
          if ← vars.allM (is_declared ·) then
              -- We must attach the actual SourceInfo from i (a SourceInfo.original) here.
              -- If we generate synthetic SourceInfo, even with canonical := true, then
              -- sometimes Lean will report that a variable "x" is unused even if we use it
              -- in an implicit product "xy".  (It's unclear whether that is a bug in Lean.)
              let info := i.raw.getInfo?.get!
              let to_ident v : Term := ⟨(mkIdent v).raw.setInfo info⟩
              pure (← multi_prod (vars.map to_ident))
          else throwErrorAt s (
            if vars.length == 1 then s!"undefined: {n}"
            else s!"{n} is neither defined nor an implicit product")
    | `(_app_or_mul $t:term $u:term) => do
        let (t, u) ← mapM_pair resolve (t, u)
        resolve_app_or_mul t u
    | `(_super $t:term $u:term $id:ident) =>
         let t ← resolve t
         let id := id.getId.toString (escape := false)
         if ← (← lookup_op id .postfix).anyM (matches_op .postfix t)
           then build_op .postfix id [t]
           else `($t ^ $(← resolve u))
    | `($b:instBinder → $t) =>  -- an instance parameter, e.g. "[Nonempty T] -> ..."
        `($b:instBinder → $(← resolve t))
    | `($t ∈ $u) => do
        let (t, u) ← resolve_mem t u
        `($t ∈ $u)
    | `($t ∉ $u) => do
        let (t, u) ← resolve_mem t u
        `($t ∉ $u)
    | `({$t:term}) =>
        let t ← resolve t
        let type ← elab_type_of t
        -- If the value is a subtype, generate a set of the base type instead.
        match type.app2? ``Subtype with
          | .some (_base_type, fn) =>
              -- Typically fn will look like this:
              -- fun (x : ℕ) => Membership.mem.{0, 0} ℕ (Set.{0} ℕ)
              --                                      (Set.instMembership.{0} ℕ) _uniq.2293 x
              let b := fn.getLambdaBody
              if b.isAppOfArity ``Membership.mem 5 then
                let s := b.getArg!' 1   -- e.g. Set.{0} ℕ
                let c : Term ← delab s
                -- Coerce the element to the base type, and add an ascription to a container
                -- of the base type.  Mysteriously, .val works here when ↑ sometimes does not.
                `( ({($t:term).$(mkIdent `val)} : $c:term) )
              else `({$t:term})
          | .none => `({$t:term})
    | _ => match match_binder s with
      | .some (bt, id_vars, t) => do
          let id_vars ← resolve_id_vars id_vars
          let t ← with_id_vars id_vars (resolve t)
          pure $ (← mk_binder bt id_vars t)
      | .none => match s with
        | `(_bind $xs:ident*, $type, $t) =>
            let type ← resolve type
            let vars := xs.toList.map (·.getId, type)
            resolve_in_env vars t
        | _ => match s with
          | .node info kind args => do
              let args ← args.mapM resolve
              pure ⟨.node info kind args⟩
          | _ => pure ⟨s⟩

public partial def resolve_in_env (le: LocalEnv) (t: Term) : TermElabM Term :=
  with_local le (resolve t.raw)

public partial def resolve_id_vars (id_vars: IdVars) : TermElabM IdVars :=
  id_vars.mapM (fun
    | (id, .none) => pure (id, .none)
    | (id, .some (op, t)) => do pure (id, .some (op, ← resolve t)))

end

public def resolve_env : LocalEnv → TermElabM LocalEnv
  | [] => pure []
  | (x, type) :: rest => do
    let type ← resolve type
    ((x, type) :: ·) <$> with_local [(x, type)] (resolve_env rest)
