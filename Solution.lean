/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Hong Haomiao (dumbjack).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
Upstream: https://github.com/google-deepmind/formal-conjectures/blob/afa871bc41c37d66121cea679f4e2c3553ac5e7a/FormalConjectures/Wikipedia/BusyBeaver.lean
Definitions vendored verbatim from `google-deepmind/formal-conjectures`:
- `FormalConjecturesForMathlib/Computability/TuringMachine/PostTuringMachine.lean`
- `FormalConjecturesForMathlib/Computability/TuringMachine/BusyBeavers.lean`
- `FormalConjectures/Wikipedia/BusyBeaver.lean`
-/

@[expose] public section

theorem Part.get_eq_get {σ : Type*} {a b : Part σ} (ha : a.Dom) (hb : a.get ha ∈ b) : a = b := by
  have hb' : b.Dom := Part.dom_iff_mem.mpr ⟨a.get ha, hb⟩
  rwa [← Part.eq_get_iff_mem hb', Part.eq_iff_of_dom ha hb'] at hb

namespace StateTransition

lemma dom_of_apply_eq_none {σ : Type*} {f : σ → Option σ} {s : σ} (hf : f s = none) :
    s ∈ eval f s := by
  apply PFun.fix_stop
  simp [hf]

theorem apply_get_eval {σ : Type*} {f : σ → Option σ} {s : σ} (H : (eval f s).Dom) :
    f ((eval f s).get H) = none := by
  have := Part.get_mem H
  rw [mem_eval] at this
  exact this.right

theorem eval_get_eval {σ : Type*} {f : σ → Option σ} {s : σ} (H : (eval f s).Dom) :
    eval f ((eval f s).get H) = eval f s := by
  symm
  apply Part.get_eq_get H (dom_of_apply_eq_none ?_)
  simp [apply_get_eval]

theorem eval_eq_eval {σ : Type*} {f : σ → Option σ} {a a' : σ} (H : f a = some a'):
    eval f a = eval f a' := by
  apply reaches_eval
  apply Relation.ReflTransGen.single
  rw [H]
  rfl

theorem eval_dom_iff {σ : Type*} {f : σ → Option σ} {s : σ} :
    (∃ n, ((Option.bind · f)^[n+1] s) = none) ↔ (eval f s).Dom := by
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun H ↦ ?_⟩
  · induction n generalizing s with
    | zero =>
      rw [zero_add, Function.iterate_one, Option.bind_some] at hn
      simpa [Part.dom_iff_mem] using ⟨s, dom_of_apply_eq_none hn⟩
    | succ n ih =>
      obtain ha | ⟨a', ha'⟩ := (f s).eq_none_or_eq_some
      · simpa [Part.dom_iff_mem] using ⟨s, dom_of_apply_eq_none ha⟩
      · simp_rw [Function.iterate_succ, Function.comp_apply, Option.bind_some] at hn ih
        simp_rw [ha', Option.bind_some] at hn
        have ih := @ih a' ⟨n, hn⟩ hn
        rwa [eval_eq_eval ha']
  · let C (s) : Prop := (eval f s).Dom → ∃ n, (Option.bind · f)^[n+1] s = none
    apply evalInduction (C := C) (a := s) (h := Part.get_mem H) _ H
    intro a ha h HH
    obtain ha | ⟨a', ha'⟩ := (f a).eq_none_or_eq_some
    · use 0
      simp [ha]
    · obtain ⟨n, hn⟩ := h a' ha' (by rwa [← eval_eq_eval ha'])
      use n + 1
      simp only [Function.iterate_succ, Function.comp_apply, Option.bind_some] at hn
      simp [ha', hn]

end StateTransition

namespace Turing

open Mathlib
open Relation StateTransition
open Nat

namespace BusyBeaver

variable (Γ : Type*)
variable (Λ : Type*)

/-- A Turing machine "statement" is just a command to write a symbol on the tape
(at the current position) and then move left or right. -/
structure Stmt where write ::
  symbol : Γ
  dir : Dir
deriving Inhabited

/-- A Post-Turing machine with symbol type `Γ` and label type `Λ`. -/
@[nolint unusedArguments]
def Machine [Inhabited Λ] :=
  Λ → Γ → Option (Option Λ × Stmt Γ)

instance Machine.inhabited [Inhabited Λ] : Inhabited (Machine Γ Λ) := by
  unfold Machine; infer_instance

/-- The configuration state of a Turing machine during operation. -/
@[ext]
structure Cfg [Inhabited Γ] where
  /-- The current machine state. -/
  q : Option Λ
  /-- The current state of the tape: current symbol, left and right parts. -/
  tape : Tape Γ

variable {Γ Λ}
variable [Inhabited Λ]
variable [Inhabited Γ]

instance Cfg.inhabited : Inhabited (Cfg Γ Λ) := ⟨⟨default, default⟩⟩

namespace Machine

/-- Execution semantics of the Turing machine. -/
def step (M : Machine Γ Λ) : Cfg Γ Λ → Option (Cfg Γ Λ)
| ⟨none, _⟩ => none
| ⟨some q, T⟩ => (M q T.1).map
    fun ⟨q', a⟩ ↦ ⟨q', match a with
    | Stmt.write a d => (T.write a).move d⟩

/-- The statement `Reaches M s₁ s₂`. -/
def Reaches (M : Machine Γ Λ) : Cfg Γ Λ → Cfg Γ Λ → Prop := ReflTransGen fun a b ↦ b ∈ step M a

/-- The initial configuration. -/
def init (l : List Γ) : Cfg Γ Λ := ⟨some default, Tape.mk₁ l⟩

/-- Evaluate a Turing machine on initial input to a final state, if it terminates. -/
def eval (M : Machine Γ Λ) (l : List Γ) : Part (ListBlank Γ) :=
  (StateTransition.eval (step M) (init l)).map fun c ↦ c.tape.right₀

def multiStep (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) : Option (Cfg Γ Λ) :=
    (Option.bind · (step M))^[n] config

@[simp]
lemma multiStep_zero (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 0 = some config :=
  rfl

@[simp]
lemma multiStep_one (M : Machine Γ Λ) (config : Cfg Γ Λ) : M.multiStep config 1 = M.step config :=
  rfl

@[simp]
lemma multiStep_succ (M : Machine Γ Λ) (config : Cfg Γ Λ) (n : ℕ) :
    M.multiStep config (n + 1) = Option.bind (M.multiStep config n) M.step := by
  rw [multiStep, Function.iterate_succ', Function.comp_apply, multiStep]

@[simp]
lemma multiStep_eq_none_mono {M : Machine Γ Λ} {config : Cfg Γ Λ} {m n : ℕ}
    (H : M.multiStep config n = none) (hnm : n ≤ m) :
    M.multiStep config m = none := by
  induction hnm with
  | refl => exact H
  | @step m hnm H =>
    rw [multiStep_succ, H]
    rfl

variable {Γ Λ : Type*} [Inhabited Λ] [Inhabited Γ]
variable (M : Machine Γ Λ)

/-- `M.IsHaltingInput l` is the predicate that `M` is a halting configuration for `M`. -/
def IsHaltingInput (l : List Γ) : Prop := (eval M l).Dom

/-- `M.HaltsAtConfiguration s` is the predicate that `M` is a halting configuration for `M`. -/
def IsHaltingConfiguration (s : Cfg Γ Λ) : Prop := (step M s).isNone

/-- The property that a Turing Machine `M` eventually halts when starting from an empty tape. -/
class IsHalting : Prop where
  halts : M.IsHaltingInput []

/-- The predicate that a machine starting at configuration `s` stops after at most `n` steps. -/
def HaltsAfter (s : Cfg Γ Λ) (n : ℕ) : Prop :=
  M.multiStep s (n+1) = none

lemma haltsAfter_zero_iff (s : Cfg Γ Λ) :
    HaltsAfter M s 0 ↔ step M s = none := by
  rw [HaltsAfter, multiStep, Function.iterate_one, Option.bind_some]

lemma isHalting_iff_exists_haltsAt : IsHalting M ↔ ∃ n, M.HaltsAfter (init []) n :=
  ⟨fun _ ↦ eval_dom_iff.mpr IsHalting.halts, fun H ↦ ⟨eval_dom_iff.mp H⟩⟩

noncomputable def haltingNumber : ENat :=
  sInf {(n : ENat) | (n : ℕ) (_ : HaltsAfter M (init []) n) }

theorem haltingNumber_def (n : ℕ) (hn : ∃ a, M.multiStep (init []) n = some a)
    (ha' : M.multiStep (init []) (n + 1) = none) :
    M.haltingNumber = n := by
  refine IsGLB.sInf_eq (IsLeast.isGLB ⟨⟨n, by rwa [HaltsAfter], rfl⟩, ?_⟩)
  rintro m ⟨k, hk, rfl⟩
  by_contra! hkn
  have hkn : k < n := by exact_mod_cast hkn
  have hnone := multiStep_eq_none_mono hk (Nat.succ_le_of_lt hkn)
  obtain ⟨c, hc⟩ := hn
  simp [hc] at hnone

end Machine

end BusyBeaver

end Turing

open Turing BusyBeaver

namespace BusyBeaver

structure Candidate (n : ℕ) where
  Γ : Type
  Λ : Type
  Γ_fintype : Fintype Γ
  Γ_card : Fintype.card Γ = 2
  Γ_inhabited : Inhabited Γ
  Λ_fintype : Fintype Λ
  Λ_card : Fintype.card Λ = n
  Λ_inhabited : Inhabited Λ
  M : Machine Γ Λ
  M_isHalting : M.IsHalting

instance {n : ℕ} {M : Candidate n} : Fintype M.Γ := M.Γ_fintype
instance {n : ℕ} {M : Candidate n} : Fintype M.Λ := M.Λ_fintype
instance {n : ℕ} {M : Candidate n} : Inhabited M.Γ := M.Γ_inhabited
instance {n : ℕ} {M : Candidate n} : Inhabited M.Λ := M.Λ_inhabited

/--
`BB(n)` is the `n`-th Busy Beaver number.
*This is the maximum shifts function*, not the "number of ones function"
-/
noncomputable def BB (n : ℕ) : ℕ :=
  sSup { N | ∃ C : Candidate n, C.M.haltingNumber = N}

section BB2Proof
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

private def bb2_pointedMap {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) : PointedMap Γ₁ Γ₂ where
  f := eΓ
  map_pt' := heΓ

private lemma bb2_listBlank_cons_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (a : Γ₁) (l : ListBlank Γ₁) :
    (l.cons a).map f = (l.map f).cons (f a) := by
  induction l using ListBlank.induction_on with
  | h l => rfl

private lemma bb2_listBlank_head_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (l : ListBlank Γ₁) :
    (l.map f).head = f l.head := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => exact f.map_pt.symm
    | cons a l => rfl

private lemma bb2_listBlank_tail_map {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (f : PointedMap Γ₁ Γ₂) (l : ListBlank Γ₁) :
    (l.map f).tail = l.tail.map f := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => rfl
    | cons a l => rfl

private def bb2_mapTape {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) (T : Tape Γ₁) : Tape Γ₂ where
  head := eΓ T.head
  left := T.left.map (bb2_pointedMap eΓ heΓ)
  right := T.right.map (bb2_pointedMap eΓ heΓ)

private lemma bb2_mapTape_write {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) (T : Tape Γ₁) (a : Γ₁) :
    (bb2_mapTape eΓ heΓ T).write (eΓ a) = bb2_mapTape eΓ heΓ (T.write a) := rfl

private lemma bb2_mapTape_move {Γ₁ Γ₂ : Type*} [Inhabited Γ₁] [Inhabited Γ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default) (T : Tape Γ₁) (d : Dir) :
    (bb2_mapTape eΓ heΓ T).move d = bb2_mapTape eΓ heΓ (T.move d) := by
  cases d <;> simp [bb2_mapTape, Tape.move, bb2_listBlank_head_map,
    bb2_listBlank_tail_map, bb2_listBlank_cons_map, bb2_pointedMap]

private def bb2_mapCfg {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (c : Cfg Γ₁ Λ₁) : Cfg Γ₂ Λ₂ :=
  ⟨c.q.map eΛ, bb2_mapTape eΓ heΓ c.tape⟩

private def bb2_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) : Machine Γ₂ Λ₂ :=
  fun q a => (M (eΛ.symm q) (eΓ.symm a)).map fun ⟨q', s⟩ =>
    ⟨q'.map eΛ, ⟨eΓ s.symbol, s.dir⟩⟩

private lemma bb2_step_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁) :
    (bb2_mapMachine eΓ eΛ M).step (bb2_mapCfg eΓ heΓ eΛ c) =
      (M.step c).map (bb2_mapCfg eΓ heΓ eΛ) := by
  cases c with
  | mk q T =>
    cases q with
    | none => rfl
    | some q =>
      simp only [bb2_mapCfg, bb2_mapMachine, Machine.step, Option.map_some,
        bb2_mapTape, Equiv.symm_apply_apply]
      cases h : M q T.head with
      | none => rfl
      | some p =>
        obtain ⟨q', s⟩ := p
        cases s with
        | write a d =>
          simp only [Option.map_some, bb2_mapCfg]
          congr 2
          exact (bb2_mapTape_move eΓ heΓ (T.write a) d)

private lemma bb2_multiStep_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (M : Machine Γ₁ Λ₁) (c : Cfg Γ₁ Λ₁) (k : ℕ) :
    (bb2_mapMachine eΓ eΛ M).multiStep (bb2_mapCfg eΓ heΓ eΛ c) k =
      (M.multiStep c k).map (bb2_mapCfg eΓ heΓ eΛ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' =>
      simpa using bb2_step_mapMachine eΓ heΓ eΛ M c'

private lemma bb2_mapCfg_init {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default) :
    bb2_mapCfg eΓ heΓ eΛ (Machine.init ([] : List Γ₁)) = Machine.init ([] : List Γ₂) := by
  apply Cfg.ext
  · simp [bb2_mapCfg, Machine.init, heΛ]
  · simp only [bb2_mapCfg, bb2_mapTape, Machine.init, Tape.mk₁, Tape.mk₂]
    congr 1

private lemma bb2_haltingNumber_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default)
    (M : Machine Γ₁ Λ₁) :
    (bb2_mapMachine eΓ eΛ M).haltingNumber = M.haltingNumber := by
  unfold Machine.haltingNumber
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, Machine.HaltsAfter]
  have hinit := bb2_mapCfg_init eΓ heΓ eΛ heΛ
  simp_rw [← hinit, bb2_multiStep_mapMachine, Option.map_eq_none_iff]

private lemma bb2_isHalting_mapMachine {Γ₁ Γ₂ Λ₁ Λ₂ : Type*}
    [Inhabited Γ₁] [Inhabited Γ₂] [Inhabited Λ₁] [Inhabited Λ₂]
    (eΓ : Γ₁ ≃ Γ₂) (heΓ : eΓ default = default)
    (eΛ : Λ₁ ≃ Λ₂) (heΛ : eΛ default = default)
    (M : Machine Γ₁ Λ₁) :
    (bb2_mapMachine eΓ eΛ M).IsHalting ↔ M.IsHalting := by
  simp_rw [Machine.isHalting_iff_exists_haltsAt, Machine.HaltsAfter]
  have hinit := bb2_mapCfg_init eΓ heΓ eΛ heΛ
  simp_rw [← hinit, bb2_multiStep_mapMachine, Option.map_eq_none_iff]

private theorem bb2_exists_pointed_equiv_fin {α : Type*} [Fintype α] [Inhabited α]
    (hcard : Fintype.card α = 2) :
    ∃ e : α ≃ Fin 2, e default = 0 := by
  classical
  let e₀ : α ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  refine ⟨e₀.trans (Equiv.swap (e₀ default) 0), ?_⟩
  simp

private def flipDir : Dir → Dir
  | .left => .right
  | .right => .left

private def flipTape {Γ : Type*} [Inhabited Γ] (T : Tape Γ) : Tape Γ where
  head := T.head
  left := T.right
  right := T.left

private lemma flipTape_move {Γ : Type*} [Inhabited Γ] (T : Tape Γ) (d : Dir) :
    (flipTape T).move (flipDir d) = flipTape (T.move d) := by
  cases d <;> rfl

private def flipCfg {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] (c : Cfg Γ Λ) : Cfg Γ Λ :=
  ⟨c.q, flipTape c.tape⟩

private def flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) : Machine Γ Λ :=
  fun q a => (M q a).map fun ⟨q', s⟩ => ⟨q', ⟨s.symbol, flipDir s.dir⟩⟩

private lemma step_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) :
    (flipMachine M).step (flipCfg c) = (M.step c).map flipCfg := by
  cases c with
  | mk q T =>
    cases q with
    | none => rfl
    | some q =>
      simp only [flipCfg, flipMachine, Machine.step, flipTape]
      cases M q T.head with
      | none => rfl
      | some p =>
        obtain ⟨q', s⟩ := p
        cases s with
        | write a d =>
          simp only [Option.map_some, flipCfg]
          congr 2
          exact flipTape_move (T.write a) d

private lemma multiStep_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) (c : Cfg Γ Λ) (k : ℕ) :
    (flipMachine M).multiStep (flipCfg c) k = (M.multiStep c k).map flipCfg := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Machine.multiStep_succ, ih]
    cases M.multiStep c k with
    | none => rfl
    | some c' => simpa using step_flipMachine M c'

private lemma flipCfg_init {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] :
    flipCfg (Machine.init ([] : List Γ) : Cfg Γ Λ) = Machine.init [] := rfl

private lemma isHalting_flipMachine {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Machine Γ Λ) :
    (flipMachine M).IsHalting ↔ M.IsHalting := by
  simp_rw [Machine.isHalting_iff_exists_haltsAt, Machine.HaltsAfter]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← flipCfg_init (Γ := Γ) (Λ := Λ), multiStep_flipMachine, Option.map_eq_none_iff] at hn
    exact hn
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [← flipCfg_init (Γ := Γ) (Λ := Λ), multiStep_flipMachine, Option.map_eq_none_iff]
    exact hn

-- Abstract configuration using `ℤ → Fin 2` tape
private abbrev AbsTape := ℤ → Fin 2
private abbrev AbsCfg := Option (Fin 2) × ℤ × AbsTape

private def dirDelta : Dir → ℤ
  | .left => -1
  | .right => 1

private def absStep (M : Machine (Fin 2) (Fin 2)) : AbsCfg → Option AbsCfg
  | (none, _, _) => none
  | (some q, p, t) =>
    (M q (t p)).map fun ⟨q', s⟩ =>
      (q', p + dirDelta s.dir, Function.update t p s.symbol)

private def absMultiStep (M : Machine (Fin 2) (Fin 2)) (s : AbsCfg) (k : ℕ) : Option AbsCfg :=
  (Option.bind · (absStep M))^[k] s

@[simp] private lemma absMultiStep_zero (M : Machine (Fin 2) (Fin 2)) (s : AbsCfg) :
    absMultiStep M s 0 = some s := rfl

@[simp] private lemma absMultiStep_succ (M : Machine (Fin 2) (Fin 2)) (s : AbsCfg) (k : ℕ) :
    absMultiStep M s (k + 1) = (absMultiStep M s k).bind (absStep M) := by
  rw [absMultiStep, Function.iterate_succ', Function.comp_apply, absMultiStep]

private lemma absMultiStep_add (M : Machine (Fin 2) (Fin 2)) (s : AbsCfg) (a b : ℕ) :
    absMultiStep M s (a + b) = (absMultiStep M s a).bind (fun s' => absMultiStep M s' b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, absMultiStep_zero]
    cases absMultiStep M s a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc, absMultiStep_succ, ih]
    cases absMultiStep M s a with
    | none => rfl
    | some s' => simp [absMultiStep_succ]

private def CfgRel (c : Cfg (Fin 2) (Fin 2)) (s : AbsCfg) : Prop :=
  c.q = s.1 ∧ ∀ i : ℤ, c.tape.nth i = s.2.2 (s.2.1 + i)

private lemma tape_nth_write (T : Tape (Fin 2)) (a : Fin 2) (i : ℤ) :
    (T.write a).nth i = if i = 0 then a else T.nth i := by
  cases i with
  | ofNat n =>
    cases n with
    | zero => simp [Tape.write, Tape.nth]
    | succ n =>
      have hne : (n : ℤ) + 1 ≠ 0 := by omega
      simp [Tape.write, Tape.nth, hne]
  | negSucc n =>
    simp [Tape.write, Tape.nth]

private lemma listBlank_nth_cons (a : Fin 2) (l : ListBlank (Fin 2)) (n : ℕ) :
    (l.cons a).nth n = match n with | 0 => a | k + 1 => l.nth k := by
  induction l using ListBlank.induction_on with
  | h l => cases n <;> rfl

private lemma listBlank_nth_tail (l : ListBlank (Fin 2)) (n : ℕ) :
    l.tail.nth n = l.nth (n + 1) := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => rfl
    | cons a l => rfl

private lemma listBlank_head_eq_nth_zero (l : ListBlank (Fin 2)) :
    l.head = l.nth 0 := by
  induction l using ListBlank.induction_on with
  | h l =>
    cases l with
    | nil => rfl
    | cons a l => rfl

private lemma tape_nth_move (T : Tape (Fin 2)) (d : Dir) (i : ℤ) :
    (T.move d).nth i = T.nth (i + dirDelta d) := by
  cases d
  · cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change T.left.head = T.left.nth 0
        exact listBlank_head_eq_nth_zero T.left
      | succ n =>
        change (T.right.cons T.head).nth n = T.nth ((n + 1 : ℕ) + -1)
        rw [listBlank_nth_cons]
        have : ((n + 1 : ℕ) : ℤ) + -1 = (n : ℤ) := by omega
        rw [this]; cases n <;> rfl
    | negSucc n =>
      change T.left.tail.nth n = T.nth (Int.negSucc (n + 1))
      rw [listBlank_nth_tail]; rfl
  · cases i with
    | ofNat n =>
      cases n with
      | zero =>
        change T.right.head = T.right.nth 0
        exact listBlank_head_eq_nth_zero T.right
      | succ n =>
        change T.right.tail.nth n = T.nth ((n + 2 : ℕ) : ℤ)
        rw [listBlank_nth_tail]; rfl
    | negSucc n =>
      change (T.left.cons T.head).nth n = T.nth (Int.negSucc n + 1)
      rw [listBlank_nth_cons]
      cases n <;> rfl

private lemma step_cfgRel (M : Machine (Fin 2) (Fin 2)) {c : Cfg (Fin 2) (Fin 2)} {s : AbsCfg}
    (h : CfgRel c s) :
    (M.step c = none ∧ absStep M s = none) ∨
    (∃ c' s', M.step c = some c' ∧ absStep M s = some s' ∧ CfgRel c' s') := by
  rcases c with ⟨q, T⟩
  rcases s with ⟨q', p, t⟩
  obtain ⟨hq, ht⟩ := h
  dsimp at hq ht
  subst hq
  cases q with
  | none => left; exact ⟨rfl, rfl⟩
  | some q =>
    have hhead : T.head = t p := by
      have := ht 0
      simpa [Tape.nth] using this
    simp only [Machine.step, absStep, hhead]
    cases hM : M q (t p) with
    | none => left; exact ⟨rfl, rfl⟩
    | some v =>
      rcases v with ⟨nq, st⟩
      cases st with
      | write a d =>
        right
        refine ⟨⟨nq, (T.write a).move d⟩, (nq, p + dirDelta d, Function.update t p a),
          rfl, rfl, rfl, ?_⟩
        intro i
        dsimp only
        rw [tape_nth_move, tape_nth_write]
        simp only [Function.update_apply]
        by_cases hi : i + dirDelta d = 0
        · have : p + dirDelta d + i = p := by omega
          simp [hi, this]
        · have hne : p + dirDelta d + i ≠ p := by omega
          simp only [hi, ↓reduceIte, hne, ht]
          congr 1; omega

private lemma multiStep_cfgRel (M : Machine (Fin 2) (Fin 2)) (k : ℕ)
    {c : Cfg (Fin 2) (Fin 2)} {s : AbsCfg} (h : CfgRel c s) :
    (M.multiStep c k = none ∧ absMultiStep M s k = none) ∨
    (∃ c' s', M.multiStep c k = some c' ∧ absMultiStep M s k = some s' ∧ CfgRel c' s') := by
  induction k with
  | zero => right; exact ⟨c, s, rfl, rfl, h⟩
  | succ k ih =>
    rcases ih with ⟨hc, hs⟩ | ⟨c', s', hc, hs, hrel⟩
    · left; simp [Machine.multiStep_succ, absMultiStep_succ, hc, hs]
    · simp only [Machine.multiStep_succ, absMultiStep_succ, hc, hs, Option.bind_some]
      exact step_cfgRel M hrel

private lemma init_cfgRel : CfgRel (Machine.init ([] : List (Fin 2))) (some 0, 0, fun _ => 0) := by
  refine ⟨rfl, ?_⟩
  intro i
  cases i with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => simp [Machine.init, Tape.mk₁, Tape.mk₂, Tape.nth]
  | negSucc n =>
    simp [Machine.init, Tape.mk₁, Tape.mk₂, Tape.nth]

private lemma haltsAfter_iff_abs (M : Machine (Fin 2) (Fin 2)) (k : ℕ) :
    M.HaltsAfter (Machine.init []) k ↔ absMultiStep M (some 0, 0, fun _ => 0) (k + 1) = none := by
  unfold Machine.HaltsAfter
  rcases multiStep_cfgRel M (k + 1) init_cfgRel with ⟨hc, hs⟩ | ⟨_, _, hc, hs, _⟩
  · rw [hc, hs]; simp
  · rw [hc, hs]; simp

private lemma not_isHalting_of_abs_progress (M : Machine (Fin 2) (Fin 2))
    (P : AbsCfg → Prop) (s₀ : AbsCfg) (t₀ : ℕ)
    (hreach : absMultiStep M (some 0, 0, fun _ => 0) t₀ = some s₀)
    (hP0 : P s₀)
    (hprog : ∀ s, P s → ∃ k ≥ 1, ∃ s', absMultiStep M s k = some s' ∧ P s') :
    ¬ M.IsHalting := by
  have hsome : ∀ m : ℕ, ∃ k ≥ m, ∃ s', absMultiStep M s₀ k = some s' ∧ P s' := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, s₀, rfl, hP0⟩
    | succ m ih =>
      obtain ⟨k, hk, s', hsk, hPs'⟩ := ih
      obtain ⟨d, hd, s'', hsd, hPs''⟩ := hprog s' hPs'
      refine ⟨k + d, by omega, s'', ?_, hPs''⟩
      rw [absMultiStep_add, hsk, Option.bind_some, hsd]
  rw [Machine.isHalting_iff_exists_haltsAt]
  rintro ⟨n, hn⟩
  rw [haltsAfter_iff_abs] at hn
  obtain ⟨k, hk, s', hsk, _⟩ := hsome (n + 1)
  have htotal : absMultiStep M (some 0, 0, fun _ => 0) (t₀ + k) = some s' := by
    rw [absMultiStep_add, hreach, Option.bind_some, hsk]
  have hmono : ∀ a b, absMultiStep M (some 0, 0, fun _ => 0) a = none → a ≤ b →
      absMultiStep M (some 0, 0, fun _ => 0) b = none := by
    intro a b ha hab
    induction hab with
    | refl => exact ha
    | @step m _ ihm => simp [absMultiStep_succ, ihm]
  have := hmono (n + 1) (t₀ + k) hn (by omega)
  rw [htotal] at this
  cases this

private lemma not_isHalting_of_cycle (M : Machine (Fin 2) (Fin 2))
    (s₀ : AbsCfg) (t₀ k : ℕ) (hk : k ≥ 1)
    (hreach : absMultiStep M (some 0, 0, fun _ => 0) t₀ = some s₀)
    (hcyc : absMultiStep M s₀ k = some s₀) :
    ¬ M.IsHalting :=
  not_isHalting_of_abs_progress M (· = s₀) s₀ t₀ hreach rfl
    (fun s hs => ⟨k, hk, s₀, by rw [hs, hcyc], rfl⟩)

-- Helper: lower bound champion A0=0RB, B0=1LA, B1=1RB, A1=0RH
private def bb2Champion : Machine (Fin 2) (Fin 2)
  | 0, 0 => some (some 1, ⟨0, .right⟩)
  | 1, 0 => some (some 0, ⟨1, .left⟩)
  | 1, 1 => some (some 1, ⟨1, .right⟩)
  | 0, 1 => some (none,   ⟨0, .right⟩)

private lemma bb2Champion_abs6 :
    ∃ s, absMultiStep bb2Champion (some 0, 0, fun _ => 0) 6 = some s := by
  exact ⟨_, by
    simp only [absMultiStep, Function.iterate_succ_apply, Function.iterate_zero,
      Option.bind_some, absStep, bb2Champion, dirDelta]
    rfl⟩

private lemma bb2Champion_abs7 :
    absMultiStep bb2Champion (some 0, 0, fun _ => 0) 7 = none := by
  simp [absMultiStep, Function.iterate_succ_apply, absStep, bb2Champion, dirDelta]

private lemma bb2Champion_haltingNumber : bb2Champion.haltingNumber = 6 := by
  obtain ⟨s, hs⟩ := bb2Champion_abs6
  have h6 : ∃ a, bb2Champion.multiStep (Machine.init []) 6 = some a := by
    rcases multiStep_cfgRel bb2Champion 6 init_cfgRel with ⟨_, hnone⟩ | ⟨c', _, hc, _, _⟩
    · rw [hs] at hnone; cases hnone
    · exact ⟨c', hc⟩
  have h7 : bb2Champion.multiStep (Machine.init []) 7 = none := by
    rw [show (7 : ℕ) = 6 + 1 by norm_num]
    exact (haltsAfter_iff_abs bb2Champion 6).mpr bb2Champion_abs7
  exact bb2Champion.haltingNumber_def 6 h6 h7

private lemma bb2Champion_isHalting : bb2Champion.IsHalting := by
  rw [Machine.isHalting_iff_exists_haltsAt]
  exact ⟨6, (haltsAfter_iff_abs bb2Champion 6).mpr bb2Champion_abs7⟩

private lemma bb2_lower_bound : 6 ∈ { N | ∃ C : Candidate 2, C.M.haltingNumber = N } := by
  refine ⟨⟨Fin 2, Fin 2, inferInstance, by simp, inferInstance,
    inferInstance, by simp, inferInstance, bb2Champion, bb2Champion_isHalting⟩, ?_⟩
  simpa using bb2Champion_haltingNumber

private lemma bb2_not_halting_if_all_some (M : Machine (Fin 2) (Fin 2))
    (h00 : ∃ q s, M 0 0 = some (some q, s))
    (h01 : ∃ q s, M 0 1 = some (some q, s))
    (h10 : ∃ q s, M 1 0 = some (some q, s))
    (h11 : ∃ q s, M 1 1 = some (some q, s)) :
    ¬ M.IsHalting := by
  refine not_isHalting_of_abs_progress M (fun s => s.1.isSome) (some 0, 0, fun _ => 0) 0 rfl rfl ?_
  intro ⟨q, p, t⟩ hq
  cases q with
  | none => simp at hq
  | some q =>
    have hex : ∃ nq st, M q (t p) = some (some nq, st) := by
      fin_cases q
      · cases hv : t p using Fin.cases with
        | zero => exact h00
        | succ i =>
          have : i = 0 := Subsingleton.elim _ _
          subst this; exact h01
      · cases hv : t p using Fin.cases with
        | zero => exact h10
        | succ i =>
          have : i = 0 := Subsingleton.elim _ _
          subst this; exact h11
    obtain ⟨nq, ⟨w, d⟩, hM⟩ := hex
    exact ⟨1, le_rfl, (some nq, p + dirDelta d, Function.update t p w), by
      simp [absMultiStep, absStep, hM], rfl⟩

set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
private lemma bb2_upper_bound_right (M : Machine (Fin 2) (Fin 2))
    (hH : M.IsHalting)
    (h00_dir : ∀ q' w d, M 0 0 = some (q', ⟨w, d⟩) → d = .right) :
    ∃ k ≤ 6, M.HaltsAfter (Machine.init []) k := by
  by_contra hno
  push Not at hno
  have hno_abs : ∀ k ≤ 6, absMultiStep M (some 0, 0, fun _ => 0) (k + 1) ≠ none := by
    intro k hk heq
    exact hno k hk ((haltsAfter_iff_abs M k).mpr heq)
  cases h00 : M 0 0 with
  | none =>
    exact hno_abs 0 (by omega) (by simp [absMultiStep, absStep, h00])
  | some v00 =>
    rcases v00 with ⟨q00, ⟨w00, d00⟩⟩
    have hd00 := h00_dir q00 w00 d00 h00
    subst hd00
    cases q00 with
    | none =>
      exact hno_abs 1 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, h00])
    | some q00 =>
      fin_cases q00 <;> fin_cases w00
      · -- 0,0 -> (0,0,R)
        refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
          (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
          ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
        rintro _ ⟨p, t, rfl, hb⟩
        have h0 : t p = 0 := hb p le_rfl
        have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
        have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
        have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
        exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
      · -- 0,0 -> (0,1,R)
        refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
          (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
          ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
        rintro _ ⟨p, t, rfl, hb⟩
        have h0 : t p = 0 := hb p le_rfl
        have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
        have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
        have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
        exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
      · -- 0,0 -> (1,0,R)
        cases h10 : M 1 0 with
        | none =>
          exact hno_abs 1 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10])
        | some v10 =>
          rcases v10 with ⟨q10, ⟨w10, d10⟩⟩
          cases q10 with
          | none =>
            exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10])
          | some q10 =>
            fin_cases q10 <;> fin_cases w10 <;> cases d10
            · -- 1,0 -> (0,0,L)
              exact not_isHalting_of_cycle M (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 2 (by omega)
                (rfl)
                (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
            · -- 1,0 -> (0,0,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨2, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (0,1,L)
              cases h11 : M 1 1 with
              | none =>
                exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
              | some v11 =>
                rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                cases q11 with
                | none =>
                  exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
                | some q11 =>
                  fin_cases q11 <;> fin_cases w11 <;> cases d11
                  · -- 1,1 -> (0,0,L)
                    exact not_isHalting_of_cycle M (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 4 (by omega)
                      (rfl)
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
                  · -- 1,1 -> (0,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (0,1,L)
                    exact not_isHalting_of_cycle M (some 0, (0 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (1) 1)) 2 2 (by omega)
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
                  · -- 1,1 -> (0,1,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ t p = 1 ∧ ∀ i > p, t i = 0)
                      (some 1, (1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (1) 1)) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨1, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,R)
                    cases h01 : M 0 1 with
                    | none =>
                      exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                    | some v01 =>
                      rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                      cases q01 with
                      | none =>
                        exact hno_abs 6 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                      | some q01 =>
                        fin_cases q01 <;> fin_cases w01 <;> cases d01
                        · -- 0,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨0, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨0, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨0, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨0, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
            · -- 1,0 -> (0,1,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨2, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,0,L)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
              have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
              have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,0,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,1,L)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
              have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
              have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,1,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
      · -- 0,0 -> (1,1,R)
        cases h10 : M 1 0 with
        | none =>
          exact hno_abs 1 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10])
        | some v10 =>
          rcases v10 with ⟨q10, ⟨w10, d10⟩⟩
          cases q10 with
          | none =>
            exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10])
          | some q10 =>
            fin_cases q10 <;> fin_cases w10 <;> cases d10
            · -- 1,0 -> (0,0,L)
              cases h01 : M 0 1 with
              | none =>
                exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h01])
              | some v01 =>
                rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                cases q01 with
                | none =>
                  exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h01])
                | some q01 =>
                  fin_cases q01 <;> fin_cases w01 <;> cases d01
                  · -- 0,1 -> (0,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 0, (0 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (0,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (0,1,L)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨0, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                  · -- 0,1 -> (0,1,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (1,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 0, (0 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-2), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (1,0,R)
                    exact not_isHalting_of_cycle M (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 4 (by omega)
                      (rfl)
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
                  · -- 0,1 -> (1,1,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 0, (0 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-2), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (1,1,R)
                    exact not_isHalting_of_cycle M (some 1, (1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 1 2 (by omega)
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
            · -- 1,0 -> (0,0,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨2, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (0,1,L)
              cases h01 : M 0 1 with
              | none =>
                exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h01])
              | some v01 =>
                rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                cases q01 with
                | none =>
                  exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h01])
                | some q01 =>
                  fin_cases q01 <;> fin_cases w01 <;> cases d01
                  · -- 0,1 -> (0,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 0, (0 : ℤ), (Function.update (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1) (1) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h01, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (0,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (0,1,L)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                  · -- 0,1 -> (0,1,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨4, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 0,1 -> (1,0,L)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 6 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                  · -- 0,1 -> (1,0,R)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                  · -- 0,1 -> (1,1,L)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 6 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
                  · -- 0,1 -> (1,1,R)
                    cases h11 : M 1 1 with
                    | none =>
                      exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                    | some v11 =>
                      rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                      cases q11 with
                      | none =>
                        exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h01, h10, h11])
                      | some q11 =>
                        fin_cases q11 <;> fin_cases w11 <;> cases d11
                        · -- 1,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨0, .right⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .left⟩, h11⟩) hH
                        · -- 1,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨0, ⟨1, .left⟩, h10⟩ ⟨1, ⟨1, .right⟩, h11⟩) hH
            · -- 1,0 -> (0,1,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨2, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 2, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,0,L)
              cases h11 : M 1 1 with
              | none =>
                exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
              | some v11 =>
                rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                cases q11 with
                | none =>
                  exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
                | some q11 =>
                  fin_cases q11 <;> fin_cases w11 <;> cases d11
                  · -- 1,1 -> (0,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 1, (0 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (0,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (0,1,L)
                    cases h01 : M 0 1 with
                    | none =>
                      exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                    | some v01 =>
                      rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                      cases q01 with
                      | none =>
                        exact hno_abs 6 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                      | some q01 =>
                        fin_cases q01 <;> fin_cases w01 <;> cases d01
                        · -- 0,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .left⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .right⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .right⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨1, ⟨0, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                  · -- 1,1 -> (0,1,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 0, p, t) ∧ ∀ i ≥ p, t i = 0)
                      (some 0, (0 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 0 (rfl)
                      ⟨0, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (-1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨-1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (1 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (-1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨-1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,R)
                    exact not_isHalting_of_cycle M (some 1, (1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 1 2 (by omega)
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11]; try (funext i; simp only [Function.update_apply]; repeat (split_ifs <;> try rfl <;> try omega); try rfl)) hH
            · -- 1,0 -> (1,0,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 1, (1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,1,L)
              cases h11 : M 1 1 with
              | none =>
                exact hno_abs 2 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
              | some v11 =>
                rcases v11 with ⟨q11, ⟨w11, d11⟩⟩
                cases q11 with
                | none =>
                  exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11])
                | some q11 =>
                  fin_cases q11 <;> fin_cases w11 <;> cases d11
                  · -- 1,1 -> (0,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ t p = 1 ∧ ∀ i < p, t i = 0)
                      (some 1, (0 : ℤ), (Function.update (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1) (1) 1)) 2 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨0, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (0,0,R)
                    cases h01 : M 0 1 with
                    | none =>
                      exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                    | some v01 =>
                      rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                      cases q01 with
                      | none =>
                        exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                      | some q01 =>
                        fin_cases q01 <;> fin_cases w01 <;> cases d01
                        · -- 0,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨0, .right⟩, h11⟩) hH
                  · -- 1,1 -> (0,1,L)
                    cases h01 : M 0 1 with
                    | none =>
                      exact hno_abs 5 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                    | some v01 =>
                      rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                      cases q01 with
                      | none =>
                        exact hno_abs 6 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                      | some q01 =>
                        fin_cases q01 <;> fin_cases w01 <;> cases d01
                        · -- 0,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .left⟩, h11⟩) hH
                  · -- 1,1 -> (0,1,R)
                    cases h01 : M 0 1 with
                    | none =>
                      exact hno_abs 3 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                    | some v01 =>
                      rcases v01 with ⟨q01, ⟨w01, d01⟩⟩
                      cases q01 with
                      | none =>
                        exact hno_abs 4 (by omega) (by simp [absMultiStep, Function.iterate_succ_apply, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h01])
                      | some q01 =>
                        fin_cases q01 <;> fin_cases w01 <;> cases d01
                        · -- 0,1 -> (0,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (0,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨0, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,0,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨0, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,L)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .left⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                        · -- 0,1 -> (1,1,R)
                          exact (bb2_not_halting_if_all_some M ⟨1, ⟨1, .right⟩, h00⟩ ⟨1, ⟨1, .right⟩, h01⟩ ⟨1, ⟨1, .left⟩, h10⟩ ⟨0, ⟨1, .right⟩, h11⟩) hH
                  · -- 1,1 -> (1,0,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (-1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (1) 1)) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨-1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,0,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (2 : ℤ), (fun _ : ℤ => (0 : Fin 2))) 4 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨2, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,L)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≤ p, t i = 0)
                      (some 1, (-1 : ℤ), (Function.update (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1) (1) 1)) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨-1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hb⟩
                    have h0 : t p = 0 := hb p le_rfl
                    have h1 : t (p + -1) = 0 := hb (p + -1) (by omega)
                    have h2 : t (p + -2) = 0 := hb (p + -2) (by omega)
                    have h3 : t (p + -3) = 0 := hb (p + -3) (by omega)
                    exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + (-1), _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
                  · -- 1,1 -> (1,1,R)
                    refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ t p = 1 ∧ ∀ i > p, t i = 0)
                      (some 1, (1 : ℤ), (Function.update (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1) (1) 1)) 3 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10, h11] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                      ⟨1, _, rfl, by simp [Function.update_apply], fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
                    rintro _ ⟨p, t, rfl, hp, hb⟩
                    have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
                    have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
                    have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
                    exact ⟨3, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h11, hp, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by simp [Function.update_apply], by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩
            · -- 1,0 -> (1,1,R)
              refine (not_isHalting_of_abs_progress M (fun s => ∃ p t, s = (some 1, p, t) ∧ ∀ i ≥ p, t i = 0)
                (some 1, (1 : ℤ), (Function.update (fun _ : ℤ => (0 : Fin 2)) (0) 1)) 1 (by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, h00, h10] <;> first | rfl | (funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]) | (apply congrArg some; apply Prod.ext rfl; apply Prod.ext (by omega); funext i; simp only [Function.update_apply]; by_cases hi0 : i = (0 : ℤ) <;> by_cases hi1 : i = (1 : ℤ) <;> simp [hi0, hi1]))
                ⟨1, _, rfl, fun i hi => by simp only [Function.update_apply]; repeat (split_ifs <;> first | rfl | (exfalso; omega))⟩ ?_) hH
              rintro _ ⟨p, t, rfl, hb⟩
              have h0 : t p = 0 := hb p le_rfl
              have h1 : t (p + 1) = 0 := hb (p + 1) (by omega)
              have h2 : t (p + 2) = 0 := hb (p + 2) (by omega)
              have h3 : t (p + 3) = 0 := hb (p + 3) (by omega)
              exact ⟨1, by omega, _, by simp [absMultiStep_succ, absMultiStep_zero, absStep, dirDelta, sub_eq_add_neg, h00, h10, h0, h1, h2, h3, Function.update_apply, show p + 1 + -1 = p by omega, show p + 1 + 1 + -1 = p + 1 by omega, show p + 1 + 1 + -1 + -1 = p by omega, show p + 1 + 1 = p + 2 by omega, show p + 1 + 1 + 1 = p + 3 by omega, show p + -1 + 1 = p by omega, show p + -1 + -1 + 1 = p + -1 by omega, show p + -1 + -1 = p + -2 by omega, show p + -2 + 1 = p + -1 by omega, show p + -1 + -1 + -1 = p + -3 by omega]; try rfl, p + 1, _, rfl, by intro i hi; simp only [Function.update_apply]; split_ifs <;> first | rfl | (exact hb i (by omega)) | (omega)⟩

end BB2Proof

/-- The value of the Busy Beaver function for 2 states is 6. -/
theorem BB_2 : BB 2 = 6 := by
  have hle : ∀ N : ℕ, N ∈ { N : ℕ | ∃ C : Candidate 2, C.M.haltingNumber = N } → N ≤ 6 := by
    rintro N ⟨C, hN⟩
    obtain ⟨eΓ, heΓ⟩ := @bb2_exists_pointed_equiv_fin C.Γ C.Γ_fintype C.Γ_inhabited C.Γ_card
    obtain ⟨eΛ, heΛ⟩ := @bb2_exists_pointed_equiv_fin C.Λ C.Λ_fintype C.Λ_inhabited C.Λ_card
    let M₁ : Machine (Fin 2) (Fin 2) :=
      @bb2_mapMachine C.Γ (Fin 2) C.Λ (Fin 2) C.Γ_inhabited _ C.Λ_inhabited _ eΓ eΛ C.M
    have hH₁ : M₁.IsHalting :=
      (@bb2_isHalting_mapMachine C.Γ (Fin 2) C.Λ (Fin 2) C.Γ_inhabited _ C.Λ_inhabited _
        eΓ heΓ eΛ heΛ C.M).mpr C.M_isHalting
    have hnum₁ : M₁.haltingNumber = (N : ENat) := by
      rw [← hN]
      exact @bb2_haltingNumber_mapMachine C.Γ (Fin 2) C.Λ (Fin 2) C.Γ_inhabited _ C.Λ_inhabited _
        eΓ heΓ eΛ heΛ C.M
    have hex : ∃ k ≤ 6, M₁.HaltsAfter (Machine.init []) k := by
      cases h00 : M₁ 0 0 with
      | none =>
        exact ⟨0, by omega, by
          rw [Machine.haltsAfter_zero_iff]; change (M₁ 0 0).map _ = none; simp [h00]⟩
      | some v =>
        rcases v with ⟨q', ⟨w, d⟩⟩
        cases d with
        | right =>
          refine bb2_upper_bound_right M₁ hH₁ ?_
          intro q'' w'' d'' h; rw [h00] at h; cases h; rfl
        | left =>
          have hH₂ : (flipMachine M₁).IsHalting := (isHalting_flipMachine M₁).mpr hH₁
          obtain ⟨k, hk, hka⟩ := bb2_upper_bound_right (flipMachine M₁) hH₂ (by
            intro q'' w'' d'' h
            simp [flipMachine, h00, flipDir] at h
            exact h.2.2.symm)
          refine ⟨k, hk, ?_⟩
          rw [Machine.HaltsAfter, ← flipCfg_init (Γ := Fin 2) (Λ := Fin 2)] at hka
          simp_rw [multiStep_flipMachine, Option.map_eq_none_iff] at hka
          exact hka
    obtain ⟨k, hk, hka⟩ := hex
    have hle_enat : M₁.haltingNumber ≤ (k : ENat) := by
      unfold Machine.haltingNumber
      exact sInf_le ⟨k, hka, rfl⟩
    rw [hnum₁] at hle_enat
    have hNle : N ≤ k := by exact_mod_cast hle_enat
    omega
  apply le_antisymm
  · exact csSup_le ⟨6, bb2_lower_bound⟩ hle
  · exact le_csSup ⟨6, hle⟩ bb2_lower_bound

end BusyBeaver
