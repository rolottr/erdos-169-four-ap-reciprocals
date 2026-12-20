module

public import Record.Definitions

@[expose] public section

open scoped ENNReal
open Erdos169 Finset

namespace Record

def NoFour (s : Set ℕ) : Prop :=
  ∀ a d : ℕ, a ∈ s → a+d ∈ s → a+2*d ∈ s → a+3*d ∈ s → d = 0

def shifted (s : Finset ℕ) : Set ℕ := {n | ∃ x ∈ s, x+1 = n}

theorem shift_pos (s : Finset ℕ) : 0 ∉ shifted s := by
  rintro ⟨x, _, h⟩
  omega

theorem shift_free {s : Finset ℕ} (h : NoFour s) :
    (shifted s).IsAPOfLengthFree (↑(4 : ℕ)) := by
  rintro t ht ⟨a,d,card,eq⟩
  have term (n : ℕ) (hn : n < 4) : a + n * d ∈ shifted s := by
    apply ht
    rw [eq]
    exact ⟨n, by exact_mod_cast hn, by simp [smul_eq_mul]⟩
  obtain ⟨x, hx, ex⟩ := term 0 (by decide)
  obtain ⟨y, hy, ey⟩ := term 1 (by decide)
  obtain ⟨z, hz, ez⟩ := term 2 (by decide)
  obtain ⟨w, hw, ew⟩ := term 3 (by decide)
  have hd := h x d hx (by rwa [show x+d = y by omega])
    (by rwa [show x+2*d = z by omega]) (by rwa [show x+3*d = w by omega])
  subst d
  have et : t = {a} := by
    ext b
    rw [eq]
    constructor
    · rintro ⟨n, _, rfl⟩
      simp
    · intro hb
      exact ⟨0, by norm_num, by simpa using (Set.mem_singleton_iff.mp hb).symm⟩
  rw [← card, et]
  simp

noncomputable def mass (s : Finset ℕ) : ℝ := ∑ x ∈ s, (↑x + 1 : ℝ)⁻¹

theorem transfer (s : Finset ℕ) (free : NoFour s) :
    ENNReal.ofReal (mass s) ≤ f 4 := by
  refine le_trans ?_ (reciprocalSum_le_f (shift_pos s) (shift_free free))
  let g : s → shifted s := fun x => ⟨x.val + 1, x.val, x.property, rfl⟩
  have hg : Function.Injective g := by
    intro x y he
    exact Subtype.ext (Nat.add_right_cancel (congrArg Subtype.val he))
  unfold mass
  rw [ENNReal.ofReal_sum_of_nonneg (by intros; positivity), ← Finset.sum_attach]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective hg
    (fun n : shifted s => ((n : ℕ) : ℝ≥0∞)⁻¹))
  rw [tsum_fintype]
  apply le_of_eq
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [g]

/-! `Record.strict_lower`, the strict lower bound this repository proves from `transfer`,
and its corollaries `Record.precise`, `Record.target` and `Record.shorter` are stated in
`Challenge.lean` and proved in `Solution.lean`. -/

end Record
