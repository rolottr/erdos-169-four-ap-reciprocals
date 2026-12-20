module

public import Record.Main
public import Record.Transfer

/-!
# Solution: Erdős Problem #169, `f(4) > 4.441121944348`

Proves the two theorems stated in `Challenge.lean`:

* `Record.strict_lower`. `Record.transfer` (`Record/Transfer.lean`) shifts a finite set `s`
  without a nontrivial 4-term arithmetic progression by one; the shifted set is admissible for
  `Erdos169.f 4` by `Erdos169.reciprocalSum_le_f`, and its reciprocal sum is `Record.mass s`.
* `Record.precise`. `Record.strict_lower` is applied to the explicit finite witness set
  `Record.witness Record.table Record.items`, a base-55 Kempner set with 960 additions and
  1,231 deletions: `Record.no_four` (`Record/Exclusion.lean`) shows that it is 4-AP-free, and
  `Record.finite_bound` (`Record/Estimate.lean`, with the exact evaluations of
  `Record/Exact.lean` and the potential argument of `Record/Potential.lean`) shows that its mass
  exceeds `4441121944348 / 10^12`.

Every proof obligation is discharged by Lean's kernel. The imported `Record.*` modules contain no
unproved declarations and no compiler-trusted decision procedures, and the only axioms used are
`propext`, `Classical.choice` and `Quot.sound`. The general asymptotic problem
`Erdos169.erdos_169` remains open.
-/

@[expose] public section

open scoped ENNReal
open Erdos169

namespace Record

/-- Proof of `Record.strict_lower` as stated in `Challenge.lean`. -/
theorem strict_lower {s : Finset ℕ} {b : ℝ} (hb : 0 ≤ b)
    (free : NoFour s) (lower : b < mass s) :
    ENNReal.ofReal b < f 4 :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hb).mpr lower) (transfer s free)

/-- Proof of `Record.precise` as stated in `Challenge.lean`. -/
theorem precise :
    ENNReal.ofReal ((4441121944348 : ℝ)/1000000000000) < f 4 :=
  strict_lower (by norm_num) no_four finite_bound

/-- The weaker bound `f(4) > 4.44112194`. -/
theorem target :
    ENNReal.ofReal ((444112194 : ℝ)/100000000) < f 4 :=
  strict_lower (by norm_num) no_four (lt_trans (by norm_num) finite_bound)

/-- The weaker bound `f(4) > 4.44112`. -/
theorem shorter :
    ENNReal.ofReal ((444112 : ℝ)/100000) < f 4 :=
  strict_lower (by norm_num) no_four (lt_trans (by norm_num) finite_bound)

end Record
