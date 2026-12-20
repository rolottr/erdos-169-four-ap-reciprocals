module

public import Record.Engine
public import Record.Masks

@[expose] public section

namespace Record










theorem scan_sound {p : ℕ → Bool} {n m c : ℕ} (h : scan p n m c = true)
    (r : ℕ) (hr : m.testBit (6*r) = true) : p r = true := by
  induction n generalizing m c with
  | zero =>
    simp [scan] at h
    simp [h] at hr
  | succ n ih =>
    rw [scan] at h
    split at h
    · rename_i he
      simp [beq_iff_eq.mp he] at hr
    simp only [Bool.and_eq_true] at h
    by_cases e : c%4096 = r
    · rw [← e]
      exact h.1
    apply ih h.2
    rw [Nat.testBit_xor,hr,Nat.testBit_two_pow,decide_eq_false (by omega)]
    rfl

theorem low_hit (l : List ℕ) {x r y z v : ℕ} {inside : Bool}
    (hr : r < H) (hy : y%H ∈ l) (hz : z%H ∈ l) (hv : v%H ∈ l)
    (e1 : y%H = (x+r)%H) (e2 : z%H = (x+2*r)%H)
    (e3 : if inside then v%H = (x+M-r)%H else v%H = (x+3*r)%H) :
    (low l (x%H) inside).testBit (6*r) = true := by
  have hx : x%H < H := Nat.mod_lt _ (by decide)
  rw [low,Nat.testBit_mod_two_pow,Nat.testBit_and,Nat.testBit_and]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  refine ⟨by omega,⟨?_,?_⟩,?_⟩
  · rw [show 6*(x%H)+6*r=6*(x%H+r) by omega]
    apply pos_hit _ _ (by omega)
    rw [show (x%H+r)%H=y%H by unfold H at *; omega]
    exact hy
  · rw [show 3*(x%H)+6*r=3*(x%H+2*r) by omega]
    apply pos_hit _ _ (by omega)
    rw [show (x%H+2*r)%H=z%H by unfold H at *; omega]
    exact hz
  split at e3
  · rename_i hi
    rw [ite_eq_left hi,Nat.testBit_shiftRight]
    apply neg_hit hx hr
    rw [show (x%H+H-r)%H=v%H by unfold M H at *; omega]
    exact hv
  · rename_i hi
    rw [ite_eq_right hi,Nat.testBit_shiftRight,show 2*(x%H)+6*r=2*(x%H+3*r) by omega]
    apply pos_hit _ _ (by omega)
    rw [show (x%H+3*r)%H=v%H by unfold H at *; omega]
    exact hv

theorem high_hit (bank : Bank) {x t y z v : ℕ} {inside : Bool}
    (hx : x < M) (hy : present bank y) (hz : present bank z) (hv : present bank v)
    (e1 : y+M = x+t) (e2 : z+2*M = x+2*t)
    (e3 : if inside then v+t = x+M else v+3*M = x+3*t) :
    (high bank x (t%H) inside).testBit (6*(t/H)) = true := by
  unfold high
  simp only [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_shiftRight]
  unfold M H at *
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [show (x+t%3025)%3025 = y%3025 by omega,
      show 6*((x+t%3025)/3025)+6*(t/3025)=m1 (y/3025) by unfold m1 H; omega]
    exact col_hit bank m1 (by unfold m1 H; intros; omega) hy
  · rw [show (x+2*(t%3025))%3025 = z%3025 by omega,
      show 3*((x+2*(t%3025))/3025)+6*(t/3025)=m2 (z/3025) by unfold m2 H; omega]
    exact col_hit bank m2 (by unfold m2 H; intros; omega) hz
  split at e3
  · rename_i hi
    have := hv.1
    unfold M at this
    rw [ite_eq_left hi,Nat.testBit_shiftRight,show (x+9150625-t%3025)%3025 = v%3025 by omega,
      show 6*(2*3025-(x+9150625-t%3025)/3025)+6*(t/3025)=mn (v/3025) by unfold mn H; omega]
    exact col_hit bank mn (by unfold mn H; intros; omega) hv
  · rename_i hi
    rw [ite_eq_right hi,Nat.testBit_shiftRight,show (x+3*(t%3025))%3025 = v%3025 by omega,
      show 2*((x+3*(t%3025))/3025)+6*(t/3025)=m3 (v/3025) by unfold m3 H; omega]
    exact col_hit bank m3 (by unfold m3 H; intros; omega) hv

end Record
