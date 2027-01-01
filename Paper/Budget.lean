module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Conjectures.AiFoundations.AntipodalJumps

@[expose] public section

/-! A dimension-sensitive choice of the three free parameters in the
archived finite construction. The extra coordinates are accounted for
separately so that a concentration requirement can be imposed in advance. -/

namespace JumpBounds
open CubeLift BlockPath Splice Antipodes Finset Filter

abbrev Vertex (n : ℕ) := Bits (Fin n)

/-- In dimension d+e, all but at most 2^d vertices have first hitting time m. -/
def Common (d e m : ℕ) : Prop :=
  ∃ (f : Vertex (d+e) → ℕ) (E : Finset (Vertex (d+e))),
    AbstractCube f ∧ E.card ≤ 2^d ∧ ∀ x ∉ E, Long f m x

/-- Finite block bound, with e spare coordinates outside the active face. -/
theorem blocks (d e h k r : ℕ) (hk : 0 < k) (hr : 2 ≤ r)
    (fit : (h+1)*k + 2*r ≤ d)
    (cost : (k+1)^(h+1) * ((k+1)*2^(h+1))^2 ≤ r.choose (r/2)) :
    Common d e (2^(h*k)) := by
  have budget : Fintype.card (Index (Place h k) r) + e ≤ d+e := by
    simpa [Index, Place, Fintype.card_sum, Fintype.card_prod] using Nat.add_le_add_right fit e
  obtain ⟨f,E,hf,hE,ho⟩ := spread (by positivity) budget (Gray.many h k r hk hr cost)
  rw [pow_add, mul_comm (2^d)] at hE
  exact ⟨f,E,hf,Nat.le_of_mul_le_mul_left hE (by positivity),ho⟩

def bits (d : ℕ) := Nat.log 2 d + 1
def layers (d : ℕ) := Nat.sqrt (d / bits d)
def width (s L : ℕ) := bits ((s+1)*L)
def tags (s L : ℕ) := (s+3)*width s L + 2*(s+1) + L
def penalty (s L : ℕ) := (s+1)*L + 2*tags s L + s

theorem bits_range (d : ℕ) : d < 2^bits d :=
  Nat.lt_pow_succ_log_self (by decide) d

theorem scales (d : ℕ) :
    (layers d)^2 * bits d ≤ d ∧ d < (layers d+1)^2 * bits d := by
  have L : 0 < bits d := by unfold bits; omega
  exact ⟨(Nat.le_div_iff_mul_le L).mp (Nat.sqrt_le' _),
    (Nat.div_lt_iff_lt_mul L).mp (Nat.lt_succ_sqrt' _)⟩

private lemma middle (r : ℕ) : 2^r ≤ (r+1) * r.choose (r/2) := by
  rw [← Nat.sum_range_choose]
  simpa using sum_le_sum (s := range (r+1)) (fun i _ => Nat.choose_le_middle i r)

/-- A closed arithmetic budget, before taking any limits. -/
theorem capacity {s L k r : ℕ} (hk : k ≤ (s+1)*L) (hr : r < 2^L)
    (eq : r = tags s L) :
    (k+1)^(s+1) * ((k+1)*2^(s+1))^2 ≤ r.choose (r/2) := by
  have b : k+1 ≤ 2^width s L := hk.trans_lt (bits_range _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos r)
  calc
    _ ≤ 2^L * ((2^width s L)^(s+1) * (2^width s L * 2^(s+1))^2) :=
      Nat.mul_le_mul hr (Nat.mul_le_mul (Nat.pow_le_pow_left b _)
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ b) _))
    _ = 2^r := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_add, eq]
      unfold tags
      congr 1
      ring
    _ ≤ _ := middle _

theorem room {s L : ℕ} (hs : 8 ≤ s) (hl : 1 ≤ L) (hw : width s L ≤ L) :
    2*tags s L + (s+1) ≤ s^2 * L := by
  by_cases h : 2 ≤ L
  · have aux : 2*tags s L + (s+1) ≤ (5*s+11)*L := by
      unfold tags
      nlinarith [Nat.mul_le_mul_left (s+3) hw, Nat.mul_le_mul_left (5*s+5) h]
    exact aux.trans (Nat.mul_le_mul_right L (by nlinarith))
  · have hL : L = 1 := by omega
    have b := bits_range ((s+1)*L)
    change width s L ≤ L at hw
    exact False.elim (by have c := b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
                         rw [hL] at c
                         omega)

/-- The finite form of the quantitative theorem. -/
theorem tuned (d e : ℕ) (hs : 8 ≤ layers d) :
    ∃ j : ℕ, d ≤ j + penalty (layers d) (bits d) ∧ Common d e (2^j) := by
  let s := layers d
  let L := bits d
  let r := tags s L
  let k := (d - 2*r)/(s+1)
  have h : 8 ≤ s := hs
  have hl : 1 ≤ L := Nat.succ_pos _
  obtain ⟨low,high⟩ : s^2*L ≤ d ∧ d < (s+1)^2*L := scales d
  have hw : width s L ≤ L :=
    Nat.succ_le_succ (Nat.log_mono_right ((Nat.mul_le_mul_right _ (show s+1 ≤ s^2 by nlinarith)).trans low))
  have fit : 2*r + (s+1) ≤ d := (room h hl hw).trans low
  have hr : 2 ≤ r := by unfold r tags; omega
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < s+1)).mpr (by omega)
  have hprod : (s+1)*k ≤ d-2*r := Nat.mul_div_le _ _
  have ku : k ≤ (s+1)*L := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos s)
    rw [← mul_assoc, ← sq]
    exact (hprod.trans (Nat.sub_le d _)).trans high.le
  have dl : d-2*r < (s+1)*(k+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos s)
  have re : r < 2^L := (show r ≤ d by omega).trans_lt (bits_range d)
  refine ⟨s*k, ?_, blocks d e s k r hk hr (by omega) (capacity ku re rfl)⟩
  change d ≤ s*k + ((s+1)*L+2*r+s)
  nlinarith [show d < (s+1)*(k+1)+2*r by omega]

/-- Bounding the width by half the binary length, with lower order slack. -/
theorem width_bound {d s L : ℕ} (hs : 1 ≤ s) (hL : L = bits d)
    (low : s^2*L ≤ d) : 2*width s L ≤ L+bits L+3 := by
  have hp : 1 ≤ L := by rw [hL]; exact Nat.succ_pos _
  have hl : d < 2^L := by rw [hL]; exact bits_range d
  have lt : ((s+1)*L)^2 < 2^(2+L+bits L) := by
    have a : (s+1)^2 ≤ 4*s^2 := by nlinarith
    calc
      _ ≤ 4*s^2*L*L := by rw [mul_pow, mul_assoc (4*s^2), ← sq]; gcongr
      _ ≤ 4*d*L := by rw [mul_assoc 4]; gcongr
      _ < 4*2^L * 2^bits L := by
        have lx := bits_range L
        gcongr
      _ = _ := by rw [pow_add, pow_add]; ring
  have a := Nat.pow_log_le_self 2 (show (s+1)*L ≠ 0 by positivity)
  have b : 2*Nat.log 2 ((s+1)*L) < 2+L+bits L := by
    apply lt_of_not_ge
    intro bad
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    rw [mul_comm 2, pow_mul] at h
    exact (not_le_of_gt lt) (h.trans (Nat.pow_le_pow_left a _))
  unfold width bits at *
  omega

/-- Explicit useful upper bound on the loss in the exponent. -/
theorem penalty_bound (d : ℕ) (h : 1 ≤ layers d) :
    penalty (layers d) (bits d) ≤
      2 * (layers d + 5) * (bits d + bits (bits d) + 4) := by
  have a := width_bound (d := d) h rfl (scales d).1
  unfold penalty tags
  nlinarith [Nat.mul_le_mul_left (layers d+3) a]

end JumpBounds
