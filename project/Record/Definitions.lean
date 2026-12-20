/-
Copyright 2025, 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0
https://www.apache.org/licenses/LICENSE-2.0
Definitions extracted from AP/Basic and ErdosProblems/169 at
ecc6eb8fff91580c0a16ad135adae1d1323b2c35.
-/
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

variable {α : Type*} [AddCommMonoid α]

def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

open scoped ENNReal
namespace Erdos169

noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A

theorem reciprocalSum_le_f {k : ℕ} {A : Set ℕ} (h0 : 0 ∉ A) (hA : A.IsAPOfLengthFree k) :
    reciprocalSum A ≤ f k := by
  unfold f
  exact le_iSup_of_le A (le_iSup_of_le h0 (le_iSup_of_le hA le_rfl))

end Erdos169
