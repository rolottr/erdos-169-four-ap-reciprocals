module

public import Record.Exclusion
public import Record.Exact
public import Record.Verify

@[expose] public section

namespace Record

def ordered : ℕ → List ℕ → Bool
  | _, [] => true
  | p, i::l => decide (p ≤ i) && ordered (i+1) l

theorem order_sound (l : List ℕ) (p : ℕ) (h : ordered p l = true) :
    l.Nodup ∧ ∀ i ∈ l, p ≤ i := by
  induction l generalizing p with
  | nil => simp
  | cons i l ih =>
    rw [ordered,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hi⟩ := ih (i+1) h.2
    constructor
    · exact List.nodup_cons.mpr ⟨fun hm => Nat.not_succ_le_self i (hi i hm),hl⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|e
      · exact h.1
      · exact h.1.trans ((Nat.le_succ i).trans (hi j e))

set_option maxRecDepth 16384 in
theorem distinct : (extra items).Nodup :=
  (order_sound (extra items) 0 (by decide +kernel)).1

theorem no_four : NoFour (witness table items) := exclusion all_checked

theorem finite_bound :
    (4441121944348 : ℝ)/1000000000000 < mass (witness table items) := by
  have h := estimate (extra items) table.deletions distinct
    (fun _ hx => (info all_checked hx).2.1)
  rw [part0,part1,part2,part3,part4,scale] at h
  change _ < mass (model (extra items) table.deletions)
  norm_num at h
  linarith only [h]

/-! `Record.precise` (the strict lower bound `f(4) > 4441121944348 / 10^12`) and its corollaries
`Record.target` and `Record.shorter` are proved in `Solution.lean` from `no_four` and
`finite_bound` through `Record.transfer`. -/

end Record
