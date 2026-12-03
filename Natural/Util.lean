module

import Lean
public import Lean.Elab.Command
public meta import Lean.Elab.Tactic.ElabTerm
public import Lean.LabelAttribute

import Batteries.Data.List.Basic
import Aesop
public import Aesop.Options.Public

open Lean hiding mkStrLit
open Lean.Elab.Term
open Lean.Meta
open Lean.Parser hiding mkIdent
open Lean.Parser.Term (bracketedBinder)
open Lean.PrettyPrinter
open Lean.Syntax
open Elab
open Elab.Command
open Elab.Tactic hiding elabTerm

public section

infix:50 "≮" => fun x y => ¬(x < y)
infix:50 "≯" => fun x y => ¬(x > y)
infix:50 "≉" => fun x y => ¬(x ≈ y)
infix:50 "∤" => fun x y => ¬(x ∣ y)

-- from Mathlib
theorem Or.elim3 {c d : Prop} (h : a ∨ b ∨ c) (ha : a → d) (hb : b → d) (hc : c → d) : d :=
  Or.elim h ha fun h₂ ↦ Or.elim h₂ hb hc

-- options

def Option.anyM [Monad m] (f: α → m Bool) (x: Option α) : m Bool :=
  x.toList.anyM f

def Option.getMD [Monad m] (x: m (Option α)) (d: α): m α :=
  Option.elimM x (pure d) pure

namespace Natural

-- functions

def negateM [Monad m] (f: α → m Bool) (x: α): m Bool := do
  (! ·) <$> f x

-- pairs

def map_pair_fst (f : α → γ) (p : (α × β)) :=
  match p with | (x, y) => (f x, y)

def map_fst (f : α → γ) (pairs : List (α × β)) :=
  pairs.map (fun (x, y) => (f x, y))

def map_snd (f : β → γ) (pairs : List (α × β)) :=
  pairs.map (fun (x, y) => (x, f y))

def mapM_fst [Monad m] (f: α → m γ) (pairs : List (α × β)) :=
  pairs.mapM (fun (x, y) => do pure (← f x, y))

def mapM_snd [Monad m] (f: β → m γ) (pairs : List (α × β)) :=
  pairs.mapM (fun (x, y) => do pure (x, ← f y))

def mapM_pair {α : Type u} {β : Type v} [Monad m] (f : α → m β) : α × α → m (β × β)
  | (x, y) => (·,·) <$> f x <*> f y

def pairM [Monad m] (x: m α) (y: m β) := Prod.mk <$> x <*> y

-- lists

def zipWith3M [Applicative m] (f: α → β → γ → m δ) :
  List α → List β → List γ → m (List δ)
  | x :: xs, y :: ys, z :: zs => (· :: ·) <$> f x y z <*> zipWith3M f xs ys zs
  | _, _, _ => pure []

def unzip3 (l: List (α × β × γ)) : (List α × List β × List γ) :=
  let (xs, yzs) := l.unzip
  let (ys, zs) := yzs.unzip
  (xs, ys, zs)

def overlap [BEq α] (xs: List α) (ys: List α): Bool := xs.inter ys != []

def all_pairs : List α → List (α × α)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ all_pairs xs

def sequence [Monad m] (xs: List (m α)) : m (List α) := xs.mapM id

def foldr1M [Monad m] [Inhabited α] (f: α → α → m α) (xs: List α) : m α := match xs with
  | [x] => pure x
  | x :: xs => do
      let r ← foldr1M f xs
      f x r
  | _ => panic! "foldr1M"

-- arrays

-- erase repeated elements, keeping the first element of each run
def _root_.Array.eraseRepsBy {α} (r : α → α → Bool) (as : Array α) : Array α :=
  if h : 0 < as.size then
    let ⟨last, acc⟩ := as.foldl (init := (as[0], #[])) fun ⟨last, acc⟩ a =>
      if r a last then ⟨last, acc⟩ else ⟨a, acc.push last⟩
    acc.push last
  else #[]

-- unicode

-- The Unicode superscript characters '⁰' ... '⁹' are not contiguous!
def super_digits := [('⁰', '0'), ('¹', '1'), ('²', '2'), ('³', '3'), ('⁴', '4'),
                    ('⁵', '5'), ('⁶', '6'), ('⁷', '7'), ('⁸', '8'), ('⁹', '9')]

-- The Unicode superscript characters 'ᵃ' ... 'ᶻ' are also not contiguous!
def super_letters :=
  [('ᵃ', 'a'), ('ᵇ', 'b'), ('ᶜ', 'c'), ('ᵈ', 'd'), ('ᵉ', 'e'), ('ᶠ', 'f'),
   ('ᵍ', 'g'), ('ʰ', 'h'), ('ⁱ', 'i'), ('ʲ', 'j'), ('ᵏ', 'k'), ('ˡ', 'l'),
   ('ᵐ', 'm'), ('ⁿ', 'n'), ('ᵒ', 'o'), ('ᵖ', 'p'), ('𐞥', 'q'), ('ʳ', 'r'),
   ('ˢ', 's'), ('ᵗ', 't'), ('ᵘ', 'u'), ('ᵛ', 'v'), ('ʷ', 'w'), ('ˣ', 'x'),
   ('ʸ', 'y'), ('ᶻ', 'z')]

def is_super_letter (s: String) :=
  match s.toList with
    | [c] => (super_letters.lookup c).isSome
    | _ => false

-- parsing

def checkStackTopEnvFn (p : Environment → Syntax → Bool) (msg : String) : ParserFn :=
  fun ctx s =>
    if p ctx.env s.stxStack.back then s
    else s.mkUnexpectedError msg

-- like the built-in function checkStackTop, but also passes an Environment to p
def checkStackTopEnv (p : Environment → Syntax → Bool) (msg : String) : Parser := {
  info := epsilonInfo,
  fn   := checkStackTopEnvFn p msg
}

@[combinator_formatter checkStackTopEnv] def checkStackTopEnv.formatter : Formatter := pure ()

@[combinator_parenthesizer checkStackTopEnv] def checkStackTopEnv.parenthesizer : Parenthesizer := pure ()

-- A parser for numeric literals consisting only of digits.  We need this
-- so that we can parse syntax such as "Let x = 5.", where the built-in parser
-- would parse "5." as a scientific literal, which we don't want.
-- Thanks to Robin Arnez for providing this implementation on the Lean Zulip.

def rawNumLitNoAntiquot : Parser where
  fn ctx s :=
    let startPos := s.pos
    -- delegate to `numLitFn` for appropriate error messages
    if h : ctx.atEnd startPos then numLitFn ctx s else
    if !(ctx.get' startPos h).isDigit then numLitFn ctx s else
    let s := takeWhileFn (·.isDigit) ctx (s.next' ctx startPos h)
    mkNodeToken numLitKind startPos true ctx s

attribute [combinator_formatter rawNumLitNoAntiquot] PrettyPrinter.Formatter.numLit.formatter
attribute [combinator_parenthesizer rawNumLitNoAntiquot] PrettyPrinter.Parenthesizer.numLit.parenthesizer

@[run_parser_attribute_hooks]
def nat : Parser :=
  withAntiquot (mkAntiquot "num" numLitKind) rawNumLitNoAntiquot

def isNatIdRest c := isIdRest c && c != '!'

-- An identifier parser that excludes the character '!', so that the user
-- can write e.g. "n!" for n factorial.

def rawIdNoAntiquot : Parser where
  fn ctx s :=
    let startPos := s.pos
    let tk := ctx.tokens.matchPrefix ctx.inputString startPos ctx.endPos.byteIdx <| by
      have := ctx.endPos_valid
      rw [String.rawEndPos] at this
      omega

    -- delegate to `identFn` for appropriate error messages
    if h : ctx.atEnd startPos then identFn ctx s else
    if !(Lean.isIdFirst (ctx.get' startPos h)) || tk.isSome then identFn ctx s else

    let s := takeWhileFn isNatIdRest ctx (s.next' ctx startPos h)
    let r := .str .anonymous (ctx.extract startPos s.pos)
    mkIdResult startPos .none r true ctx s

attribute [combinator_formatter rawIdNoAntiquot] PrettyPrinter.Formatter.ident.formatter
attribute [combinator_parenthesizer rawIdNoAntiquot] PrettyPrinter.Parenthesizer.ident.parenthesizer

@[run_parser_attribute_hooks]
def id : Parser :=
  withAntiquot (mkAntiquot "ident" identKind) rawIdNoAntiquot

-- syntax/term helpers

-- from Mathlib
def from_components : List Name → Name := go .anonymous where
  go : Name → List Name → Name
  | n, []        => n
  | n, s :: rest => go (s.updatePrefix n) rest

def as_ident : Term → Option Ident
  | `($i:ident) => .some i
  | _ => .none

def as_ident! (t: Term): Ident := (as_ident t).get!

def as_term (t: TSyntax α): Term := ⟨t.raw⟩

def id_append (id: Ident) (name: Name) := mkIdent (id.getId ++ name)

def id_str (id: Ident) := id.getId.toString

def map_vars (map: List (Name × Name)) (s: Syntax): Syntax := match s with
  | .ident _ _ n _ => match map.lookup n with
    | some n1 => .ident .none n1.toString.toRawSubstring n1 []
    | none => s
  | .node info kind args =>
      .node info kind (args.map (map_vars map))
  | _ => s

def subst_term (t: Term) (j: Name) (s: Syntax): Syntax := match s with
  | .ident _ _ n _ => if n == j then t else s
  | .node info kind args =>
      .node info kind (args.map (subst_term t j))
  | _ => s

def mk_false : Term := mkIdent ``False
def mk_true : Term := mkIdent ``True

def is_const_true (t: Term) := Syntax.getId t == ``True
def is_const_false (t: Term) := Syntax.getId t == ``False

def mk_and (t: Term) (u: Term): CoreM Term :=
  if is_const_true t then pure u
  else if is_const_true u then pure t
  else `($t ∧ $u)

def mk_implies (t: Term) (u: Term): CoreM Term :=
  if is_const_true t then pure u
  else if is_const_true u then pure t
  else `($t → $u)

def opt_and : Option Term → Option Term → CoreM Term
  | none, some p => pure p
  | some p, none => pure p
  | some p, some q => mk_and p q
  | none, none => pure mk_true

inductive OpKind
  | infix
  | prefix
  | postfix
  | mixfix
deriving BEq, Inhabited

instance: ToString OpKind where
  toString
    | .infix => "infix"
    | .prefix => "prefix"
    | .postfix => "postfix"
    | .mixfix => "mixfix"

syntax op_kind := "infix" <|> "prefix" <|> "postfix" <|> "mixfix"

def of_op_kind : TSyntax ``op_kind → OpKind
  | `(op_kind| infix) => .infix
  | `(op_kind| prefix) => .prefix
  | `(op_kind| postfix) => .postfix
  | `(op_kind| mixfix) => .mixfix
  | _ => panic! "unknown op_kind"

def parse_op_opt : Syntax → Option (OpKind × String × List Syntax)
  | .node _ _ a => match a with
    | #[x, .atom _ op, y] => .some (.infix, op, [x, y])
    | #[.atom _ op, x] => .some (.prefix, op, [x])
    | #[x, .atom _ op] => .some (.postfix, op, [x])
    | _ => .none
  | _ => .none

def parse_op (t: Term): CoreM (String × OpKind × List Term) :=
  match parse_op_opt t.raw with
    | .some (kind, op, args) => pure (op, kind, args.map (⟨·⟩))
    | .none => throwError "operator expected"

def sourceInfo (t: Term) := t.raw.getInfo?.getD .none

def apply_op (ns: Name) : OpKind → String → List Term → Term
  | .infix, op, [t, u] =>
    let info := match t.raw.getPos?, u.raw.getTailPos? with
      | .some startPos, .some endPos => SourceInfo.synthetic startPos endPos
      | _, _ => SourceInfo.none
    ⟨Syntax.node info (ns ++ .mkSimple s!"term_{op}_") #[t, mkAtom op, u]⟩
  | .prefix, op, [t] =>
    ⟨Syntax.node (sourceInfo t) (ns ++ .mkSimple s!"term{op}_") #[mkAtom op, t]⟩
  | .postfix, op, [t] =>
    ⟨Syntax.node (sourceInfo t) (ns ++ .mkSimple s!"term_{op}") #[t, mkAtom op]⟩
  | _, _, _ => panic! "apply_op"

partial def syntax_replace_op (op: String) (name: Ident) :=
  let rec repl (t: Syntax): Syntax :=
    let recurse (t: Syntax): Syntax := match t with
      | .node i k args => .node i k (args.map repl)
      | t => t
    match parse_op_opt t with
      | .some (_kind, op', args) =>
          if op == op' then
            let args := args.toArray.map (⟨·⟩)
            (mkApp name args).raw
          else recurse t
      | _ => recurse t
  repl

def replace_op (op: String) (name: Ident) (t: Term) : Term :=
  ⟨syntax_replace_op op name t.raw⟩

inductive MixfixToken where
  | str (s: String)
  | ident (n: Name)

structure OpInfo where
  name: String         -- e.g. "+"
  neg: Option String   -- e.g. "≁" (if name is "~")
  kind: OpKind
  cls: Option Name     -- type class (if any) associated with op, e.g. `Add
  type: Option Name    -- type (if any) associated with op, e.g. `Set for op "⋃"
  fname: Name          -- function name, e.g. `add
  ns: Name             -- namespace in which op's syntax is defined
  prec: Nat            -- precedence for operator declaration
  tokens: List MixfixToken  -- only for mixfix ops
deriving Inhabited

-- ∃! is defined in Mathlib, not core Lean.  We don't depend on Mathlib, so we define our
-- own dummy syntax here and replace it with the external syntax via an elaborator
-- when generating code.
macro (name := exists_unique)
  "*∃!" ident ((":" <|> "∈") term)? "," term : term => `(_)

def binders (xs: List (Ident × Term)) : CoreM (Array (TSyntax ``bracketedBinder)) :=
  xs.toArray.mapM (fun | (x, t) => `(bracketedBinder| ($x : $t)))

def ex_binders (xs: List (Ident × Term)) : CoreM (Array (TSyntax ``bracketedExplicitBinders)) :=
  xs.toArray.mapM (fun | (x, t) => `(bracketedExplicitBinders| ($x:ident : $t)))

inductive BinderType
  | all
  | exists
  | exists_unique
deriving BEq

abbrev BinderOp := String

abbrev Vars := List (Name × Option (BinderOp × Term))
abbrev IdVars := List (Ident × Option (BinderOp × Term))

def of_bracketed_binder :
      TSyntax ``bracketedBinder → Ident × Option (BinderOp × Term)
  | `(bracketedBinder| ($x:ident : $t)) => (x, some (":", t))
  | _ => panic! "of_bracketed_binder"

def of_bracketed_ex_binder :
      TSyntax ``bracketedExplicitBinders → Ident × Option (BinderOp × Term)
  | `(bracketedExplicitBinders| ($x:ident : $t)) => (x, ":", t)
  | _ => panic! "of_bracketed_ex_binder"

def match_binder (s: Syntax) : Option (BinderType × IdVars × Term) :=
  match s with
    | `(∀ $x:ident, $t) => .some (.all, [(x, none)], t)
    | `(∀ $xs:ident* : $type, $t) =>
        .some (.all, xs.toList.map (·, ":", type), t)
    | `(∀ (_ : $type), $t) => .some (.all, [(mkIdent `_, ":", type)], t)
    | `(∀ $xs:bracketedBinder*, $t) =>
        .some (.all, xs.toList.map of_bracketed_binder, t)
    | `(∀ $x:ident ∈ $s, $t) => .some (.all, [(x, "∈", s)], t)
    | `(∃ $x:ident, $t) => .some (.exists, [(x, none)], t)
    | `(∃ $[$xs:ident]* : $type, $t) =>
        .some (.exists, xs.toList.map (·, ":", type), t)
    | `(∃ (_ : $type), $t) => .some (.exists, [(mkIdent `_, ":", type)], t)
    | `(∃ $xs:bracketedExplicitBinders*, $t) =>
        .some (.exists, xs.toList.map of_bracketed_ex_binder, t)
    | `(∃ $x:ident ∈ $s, $t) => .some (.exists, [(x, "∈", s)], t)
    | `(*∃! $x:ident, $t) => .some (.exists_unique, [(x, none)], t)
    | `(*∃! $x:ident : $type, $t) => .some (.exists_unique, [(x, ":", type)], t)
    | `(*∃! $x:ident ∈ $s, $t) => .some (.exists_unique, [(x, "∈", s)], t)
    | _ => Option.none

partial def match_binders (s: Syntax): Option (BinderType × IdVars × Term) :=
  let m := match_binder s
  match m with
    | .none => none
    | .some (b, vars, t) =>
        match match_binders t with
          | .none => m
          | .some (b', vars', t') =>
              if b == b' then .some (b, vars ++ vars', t')
              else m

def mk_for_all (vars: IdVars) (t: Term) : CoreM Term :=
  vars.foldrM (fun
    | (x, none), a => `(∀ $x, $a)
    | (x, some (":", t)), a => `(∀ $x : $t, $a)
    | (x, some ("∈", t)), a => `(∀ $x:ident ∈ $t, $a)
    | _, _ => throwError "mk_for_all: unknown op") t

def mk_exists (vars: IdVars) (t: Term) : CoreM Term :=
  vars.foldrM (fun
    | (x, none), a => `(∃ $x:ident, $a)
    | (x, some (":", t)), a => `(∃ $x:ident : $t, $a)
    | (x, some ("∈", t)), a => `(∃ $x:ident ∈ $t, $a)
    | _, _ => throwError "mk_exists: unknown op") t

def mk_exists_unique (vars: IdVars) (t: Term) : CoreM Term := match vars with
  | [(x, none)] => `(*∃! $x:ident, $t)
  | [(x, some (":", type))] => `(*∃! $x:ident : $type, $t)
  | [(x, some ("∈", s))] => `(*∃! $x:ident ∈ $s, $t)
  | _ => throwError "mk_exists_unique: expected exactly 1 variable"

def mk_exists_or_unique (unique: Bool) (vars: IdVars) (t: Term) : CoreM Term :=
  (if unique then mk_exists_unique else mk_exists) vars t

public def mk_binder (bt: BinderType) (xs: IdVars) (t: Term) : CoreM Term :=
  (match bt with
    | .all => mk_for_all
    | .exists => mk_exists
    | .exists_unique => mk_exists_unique) xs t

def for_all (xs: Vars) (t: Term) : CoreM Term :=
  if xs == [] then pure t else mk_for_all (map_fst mkIdent xs) t

def bound_vars (t: Term): Vars := match match_binders t with
  | .some (_, vars, _) => map_fst (·.getId) vars
  | .none => []

syntax "_bind" ident+ "," term "," term : term

partial def syntax_free_vars (only_free: Bool) : Syntax → List Name :=
  let rec find (s: Syntax) : List Name :=
    let bound := match match_binder s with
      | .some (_bt, vars, _t) => vars.map (·.1.getId)
      | _ => match s with
        | `(_bind $xs:ident*, $_:term, $_:term) => xs.toList.map (·.getId)
        | _ => []
    let ids := match s with
          | .missing => []
          | .node _ _ args => args.toList.flatMap find |>.eraseDups
          | .ident _ _ _ _ => [s.getId]
          | .atom _ _ => []
    if bound.isEmpty then ids   -- shortcut
    else if only_free then ids.removeAll bound
    else (bound ++ ids).eraseDups
  find

def free_vars (t: Term): List Name := syntax_free_vars true (t.raw)

def all_vars (t: Term): List Name := syntax_free_vars false (t.raw)

def to_ident: Term → Ident
  | `($n:num) => mkIdent (Name.mkSimple s!"n{n.getNat}")
  | `($i:ident) => i
  | _ => panic! "to_ident: unknown"

def multi_and : List Term → CoreM Term := foldr1M (fun t a => `($t ∧ $a))

def multi_or : List Term → CoreM Term := foldr1M (fun t a => `($t ∨ $a))

def multi_prod : List Term → CoreM Term := foldr1M (fun t a => `($t * $a))

partial def split_and : Term → List Term
  | `($t ∧ $u) => split_and t ++ split_and u
  | t => [t]

def at_most (ts: List Term) : CoreM (List Term) :=
  let pair (t: Term) (u: Term) := do
    `(¬($t ∧ $u))
  (all_pairs ts).mapM pair.uncurry

def precisely_one (ts: List Term) : CoreM (List Term) :=
  List.cons <$> multi_or ts <*> at_most ts

partial def result_type : Term → Term
  | `($_t → $u) => result_type u
  | t => t

def fmt_term (t: Term) : CoreM Format := do
  let ctx : PPContext := {
    env := (← getEnv), mctx := {}, lctx := {}, opts := (← getOptions),
    currNamespace := (← getCurrNamespace), openDecls := (← getOpenDecls) }
  Lean.ppTerm ctx t

def trap_errors (name: String) (f: TermElabM α) : TermElabM α := do
  if ← MonadLog.hasErrors then
    throwError "trap_errors: preexisting error in {name}"
  let x ← f
  if ← MonadLog.hasErrors then
    throwError s!"trapped error in {name}, aborting"
  pure x

def elab_term (stx: Syntax): TermElabM Expr := trap_errors "elab_term" (elabTerm stx none)

def elab_type (t: Term): TermElabM Expr :=
  trap_errors "elab_type" (elabType t >>= (whnfR ·))

def elab_type_of (t: Term): TermElabM Expr := do
  let e ← elab_term t
  let type ← trap_errors "elab_type_of" (inferType e)
  instantiateMVars type >>= (whnfR ·)

def is_global (n: Name) : CoreM Bool := do
  pure $ (← resolveGlobalName n (enableLog := false)) != []

def global_info (n: Name): CoreM (Option ConstantInfo) := do
  match (← resolveGlobalName n (enableLog := false)) with
    | (name, _) :: _ => do
        pure (← getConstInfo name)
    | _ => pure none

def global_type (n: Name): CoreM (Option Expr) :=
  (ConstantInfo.type <$> ·) <$> global_info n

-- syntax builders

meta def non_keywords :=
  ["because", "case", "cases", "least", "now",
   "otherwise", "some", "this", "true", "type", "unique"]

macro "kdef" name:ident "=" ks:sepBy1(str, "|") : command => do
  let rec mk_or : List (TSyntax `stx) → MacroM (TSyntax `stx)
    | [] => panic! "empty"
    | [x] => pure x
    | x :: xs => do `(stx| $x <|> $(← mk_or xs))

  let mk_stx (s: String) : MacroM (TSyntax `stx) :=
    let i := mkStrLit s
    if s.front.isAlpha && (s.length == 1 || non_keywords.elem s)
      then `(stx| &$i:str) else `(stx| $i:str)

  let seq (ws: List String) : MacroM (TSyntax `stx) := do
    match ← (ws.toArray.mapM mk_stx) with
      | #[ l ] => pure l
      | ls => `(stx| atomic( $[$ls:stx]* ) )

  let items (k: TSyntax `str): MacroM (List (TSyntax `stx)) := do
      let ws := k.getString.splitOn " "
      if ws[0]!.front.isLower then
        pure [← seq ws, ← seq (ws[0]!.capitalize :: ws.drop 1)]
      else pure [← seq ws]

  let all ← ks.getElems.toList.flatMapM items
  let stx ← mk_or all
  `(syntax $name := ($stx:stx))

declare_syntax_cat sdef_decl
syntax "|" (":" num)? (atomic("(" "priority") ":=" num ")")? stx+ : sdef_decl

meta def elab_decl (name: Ident) : TSyntax `sdef_decl → CommandElabM Unit
  | `(sdef_decl| | $[: $prec:num]? $[(priority := $prio)]? $[$args:stx]*) => do
      let command ←
        `(syntax $[: $prec:num]? $[(priority := $prio)]? $[$args:stx]* : $name)
      elabCommand command
  | _ => throwError "unknown sdef_decl"

elab "sdef" name:ident decls:sdef_decl+ : command => do
  elabCommand (← `(declare_syntax_cat $name))
  decls.forM (elab_decl name)

elab "sdef_extend" name:ident decls:sdef_decl+ : command => do
  decls.forM (elab_decl name)

-- tactics

meta def rapply (goal : MVarId) (e : Expr) : MetaM (List MVarId) := do
  goal.checkNotAssigned `myApply
  goal.withContext do
    let target ← goal.getType
    let type ← inferType e
    let (args, _, conclusion) ← forallMetaTelescopeReducing type
    let extra ← if ← isDefEq target conclusion then do
      goal.assign (mkAppN e args)
      pure []
    else match conclusion.getAppFnArgs with
      | (`Or, #[p, q]) =>
          if ← isDefEq target q then do
            let not_p ← mkFreshExprMVar (Lean.mkNot p) MetavarKind.syntheticOpaque
            goal.assign (← mkAppM `Or.resolve_left #[mkAppN e args, not_p])
            pure [not_p]
          else throwTacticEx `rapply goal "could not resolve"
      | _ => throwTacticEx `rapply goal m!"{e} is not applicable to goal with target {target}"

    let unassigned (var: MVarId) : MetaM Bool := do
      let a ← var.isAssignedOrDelayedAssigned
      pure (! a)
    let newGoals ← ((args ++ extra).map Expr.mvarId!).filterM unassigned
    return newGoals.toList

elab "rapply" e:term : tactic => do
  let e ← elabTerm e none
  Tactic.liftMetaTactic (rapply · e)

-- Here we reduce the default extent of grind and Aesop searches so they will succeed or fail
-- more quickly.

public def grind_config : Grind.Config := { instances := 200 }

def aesop_config : Aesop.Options :=
  { maxRuleApplicationDepth := 10, maxRuleApplications := 50, maxNormIterations := 20,
    terminal := true, warnOnNonterminal := false }

register_label_attr default_rule

-- Below we call mkIdent to avoid a hygiene suffix, which will cause
-- trouble in this context.
macro "default" : tactic =>
  `(tactic| solve
      | trivial
      | apply_rules using $(mkIdent `default_rule)
      | grind (config := grind_config)
      | aesop (config := aesop_config)
      | (intros; solve_by_elim)
      | fail "default tactic could not prove goal")

macro "default_apply" only:&"only" ? ts:ident+ : tactic => do
  let aesop_rules ← ts.mapM (fun i => `(Aesop.rule_expr| safe (by rapply $i)))
  let t : Ident := ts[0]?.getD (panic! "default_apply")
  let grind ← if only.isSome then
    `(tactic| grind (config := grind_config) only [$[$ts:ident],*])
  else
    `(tactic| grind (config := grind_config) [$[$ts:ident],*])
  `(tactic| solve
      | apply $t
      | apply_rules [$[$ts:ident],*]
      | $grind:tactic
      | aesop (config := aesop_config) (add $aesop_rules,*)
      | solve_by_elim [$[$ts:ident],*]
      | fail "default_apply could not prove goal")

-- natural language

def singular (s: String) : String :=
  if s.back == 's' then (s.dropEnd 1).toString else s

-- lexical categories of natural names
inductive Category
  | attribute     -- noun, e.g. "divisor"
  | property      -- adjective, e.g. "negative", "associative"
  | property_noun -- e.g. "equivalence relation"
  | comparative   -- adjective, e.g. "greater"
  | relation      -- verb, e.g. "divides"
  | type          -- noun, e.g. "integer"
  | class         -- adjective, e.g. "nonempty"
  | theorem       -- noun phrase, e.g. "strong induction"
deriving BEq, Inhabited

instance: ToString Category where toString
  | .attribute => "attribute"
  | .property => "property"
  | .property_noun => "property_noun"
  | .comparative => "comparative"
  | .relation => "relation"
  | .type => "type"
  | .class => "class"
  | .theorem => "theorem"

syntax category :=
  &"attribute" <|> &"property" <|> &"property_noun" <|> &"comparative" <|>
  &"relation" <|> &"type" <|> &"class" <|> &"theorem"

def of_category : TSyntax ``category → Category
  | `(category| attribute) => .attribute
  | `(category| property) => .property
  | `(category| property_noun) => .property_noun
  | `(category| comparative) => .comparative
  | `(category| relation) => .relation
  | `(category| type) => .type
  | `(category| class) => .class
  | `(category| theorem) => .theorem
  | _ => panic! "of_category"

def to_category: Category → CoreM (TSyntax ``category)
  | .attribute => `(category| attribute)
  | .property => `(category| property)
  | .property_noun => `(category| property_noun)
  | .comparative => `(category| comparative)
  | .relation => `(category| relation)
  | .type => `(category| type)
  | .class => `(category| class)
  | .theorem => `(category| theorem)

end Natural
end
