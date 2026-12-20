module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Challenge: Erdős Problem #169, a lower bound for `f(4)`

[Erdős Problem #169](https://www.erdosproblems.com/169) asks whether `f k / log (Erdos138.W k)`
tends to infinity as `k → ∞`, where `f k` is the supremum of the reciprocal sums `∑' 1/n` over
the sets `A ⊆ ℕ` that do not contain `0` and contain no arithmetic progression of length `k`.
The general statement `Erdos169.erdos_169` is open and is **not** claimed here.

This file states what the repository proves for the fixed value `k = 4`:

| Declaration | Statement |
|---|---|
| `Record.strict_lower` | a finite set `s` without a nontrivial 4-term progression, with reciprocal mass more than `b ≥ 0`, gives `f 4 > b` |
| `Record.precise` | `f 4 > 4441121944348 / 10^12 = 4.441121944348` |

Both theorems are stated without proof; `Solution.lean` proves them.

## The definitions

`Set.IsAPOfLengthWith`, `Set.IsAPOfLength`, `Set.IsAPOfLengthFree`, `Erdos169.reciprocalSum`,
`Erdos169.f` and `Erdos169.reciprocalSum_le_f` are copied word for word from
`google-deepmind/formal-conjectures` at commit
`ecc6eb8fff91580c0a16ad135adae1d1323b2c35` (`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`
and `FormalConjectures/ErdosProblems/169.lean`), so this file imports Mathlib only. The copy was
checked by a textual comparison, not by a Lean proof.

`Record.NoFour` and `Record.mass` are the repository's own shorthands, the same definitions as
in `Record/Transfer.lean`: "no nontrivial 4-term arithmetic progression" written out for `ℕ`, and
the reciprocal sum `∑ x ∈ s, 1 / (x + 1)` of a finite set shifted by one. They enter only
`Record.strict_lower`; `Record.precise` mentions `Erdos169.f` alone.

*References:*
- T. F. Bloom, [Erdős Problem #169](https://www.erdosproblems.com/169).
-/

@[expose] public section

variable {α : Type*} [AddCommMonoid α]

/-- `s.IsAPOfLengthWith l a d`: `s` is the `l`-term arithmetic progression `{a, a + d, …}`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def Set.IsAPOfLengthWith (s : Set α) (l : ℕ∞) (a d : α) : Prop :=
  ENat.card s = l ∧ s = {a + n • d | (n : ℕ) (_ : n < l)}

/-- `s.IsAPOfLength l`: `s` is an arithmetic progression of length `l`.
Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def Set.IsAPOfLength (s : Set α) (l : ℕ∞) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- `s.IsAPOfLengthFree l`: no subset of `s` is an arithmetic progression of length `l` (so the
progressions in `s` have at most one term).
Verbatim from `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`. -/
def Set.IsAPOfLengthFree (s : Set α) (l : ℕ∞) : Prop :=
  ∀ t ⊆ s, t.IsAPOfLength l → l ≤ 1

open scoped ENNReal

namespace Erdos169

/-- `Erdos169.reciprocalSum A`: the sum `∑' 1/n` over `n ∈ A`, as an element of `ℝ≥0∞`.
Verbatim from `FormalConjectures/ErdosProblems/169.lean`. -/
noncomputable def reciprocalSum (A : Set ℕ) : ℝ≥0∞ :=
  ∑' n : A, ((n : ℕ) : ℝ≥0∞)⁻¹

/-- `Erdos169.f k`: the supremum of `reciprocalSum A` over the sets `A` without `0` that contain
no arithmetic progression of length `k`.
Verbatim from `FormalConjectures/ErdosProblems/169.lean`. -/
noncomputable def f (k : ℕ) : ℝ≥0∞ :=
  ⨆ (A : Set ℕ) (_ : 0 ∉ A) (_ : A.IsAPOfLengthFree k), reciprocalSum A

/-- Every admissible set gives a lower bound on `f`.
Verbatim from `FormalConjectures/ErdosProblems/169.lean`. -/
theorem reciprocalSum_le_f {k : ℕ} {A : Set ℕ} (h0 : 0 ∉ A) (hA : A.IsAPOfLengthFree k) :
    reciprocalSum A ≤ f k := by
  unfold f
  exact le_iSup_of_le A (le_iSup_of_le h0 (le_iSup_of_le hA le_rfl))

end Erdos169

open Erdos169

namespace Record

/-- `Record.NoFour s`: the only 4-term arithmetic progression `a, a + d, a + 2d, a + 3d` in `s`
has `d = 0`. Same definition as in `Record/Transfer.lean`. -/
def NoFour (s : Set ℕ) : Prop :=
  ∀ a d : ℕ, a ∈ s → a+d ∈ s → a+2*d ∈ s → a+3*d ∈ s → d = 0

/-- `Record.mass s`: the reciprocal sum `∑ x ∈ s, 1 / (x + 1)` of a finite set, shifted by one.
Same definition as in `Record/Transfer.lean`. -/
noncomputable def mass (s : Finset ℕ) : ℝ := ∑ x ∈ s, (↑x + 1 : ℝ)⁻¹

/-- **Erdős #169, strict lower bound for `f 4` from a finite witness.** If the finite set `s`
contains no nontrivial 4-term arithmetic progression and its shifted reciprocal mass exceeds
`b ≥ 0`, then `f 4 > b`. Stated without proof here; proved in `Solution.lean`. -/
theorem strict_lower {s : Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (free : NoFour s) (lower : b < mass s) :
    ENNReal.ofReal b < f 4 := by
  sorry

/-- **Erdős #169, `f(4) > 4.441121944348`.** The length-four extremal reciprocal sum exceeds
`4441121944348 / 10^12`. Stated without proof here; proved in `Solution.lean` from the finite
witness set described in `Proof.md`. -/
theorem precise :
    ENNReal.ofReal ((4441121944348 : ℝ)/1000000000000) < f 4 := by
  sorry

end Record
