module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Budget

@[expose] public section

/-! The obstruction from later starting positions and the Fibonacci comparison. -/

namespace JumpBounds
open CubeLift Antipodes Finset Filter
variable {n m : ℕ} {f : Vertex n → ℕ} {x : Vertex n}

theorem distinctSteps (h : Long f m x) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m)
    (eq : (jump f)^[i] x = (jump f)^[j] x) : i = j := by
  rcases lt_trichotomy i j with a | a | a
  · exact (h.1 _ _ a hj eq).elim
  · exact a
  · exact (h.1 _ _ a hi eq.symm).elim

/-- A positive shift of a run hits the same sink sooner. -/
theorem shorter (h : Long f m x) {i : ℕ} (pos : 1 ≤ i) (hi : i ≤ m) :
    ¬ Long f m ((jump f)^[i] x) := by
  intro h'
  apply h'.1 (m-i) (m+1-i) (by omega) (by omega)
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
    Nat.sub_add_cancel hi, Nat.sub_add_cancel (show i ≤ m+1 by omega)]
  exact h.2.symm

theorem outside {E : Finset (Vertex n)} (u : E.card < 2^n) : ∃ x, x ∉ E := by
  by_contra! h
  have he : E = univ := eq_univ_of_forall h
  simp [he, Vertex, Bits] at u

/-- The m strictly later vertices must all be exceptional. -/
theorem upper {d e : ℕ} (he : 1 ≤ e) (h : Common d e m) : m ≤ 2^d := by
  obtain ⟨f,E,_,small,seen⟩ := h
  obtain ⟨x,hx⟩ := outside (E := E) (small.trans_lt
    (Nat.pow_lt_pow_right (by decide) (show d < d+e by omega)))
  have run := seen x hx
  suffices (Icc 1 m).card ≤ E.card by simpa [Nat.card_Icc] using this.trans small
  apply card_le_card_of_injOn (fun i => (jump f)^[i] x)
  · intro i hi
    exact Classical.byContradiction fun nh => shorter run (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 (seen _ nh)
  intro i hi j hj eq
  exact distinctSteps run (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 eq

theorem fibonacci (n : ℕ) : (Nat.fib (n+2) : ℝ) ≤ (5/3 : ℝ)^(n+1) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [Nat.fib_add_two]
  | one => norm_num [Nat.fib_add_two]
  | more n a b =>
    rw [Nat.fib_add_two (n := n+2), Nat.cast_add]
    have pos : 0 < (5/3:ℝ)^(n+1) := by positivity
    rw [pow_succ _ (n+1)] at b
    rw [pow_succ _ (n+2), pow_succ _ (n+1)]
    linarith

/-- Violation of the predicted iteration ceiling in every sufficiently large dimension. -/
theorem beats_fibonacci :
    ∀ᶠ n : ℕ in atTop, ∃ (f : Vertex n → ℕ) (x : Vertex n) (m : ℕ),
      AbstractCube f ∧ Long f m x ∧ Nat.fib (n+2) < m := by
  obtain ⟨d,pd,slow⟩ := near_full (b := 7/4) (by norm_num) (by norm_num)
  have lim := tendsto_pow_atTop_atTop_of_one_lt (show 1 < (7/4:ℝ)/(5/3) by norm_num)
  filter_upwards [slow, eventually_ge_atTop d,
    lim.eventually (eventually_gt_atTop (5/3:ℝ))] with n h hn grow
  obtain ⟨m,f,E,hm,hf,small,seen⟩ := h
  have pos : 0 < n/d := Nat.div_pos hn pd
  have ge : 2 ≤ 2^(n/d) := one_lt_pow₀ (show 1 < (2:ℕ) by decide) pos.ne'
  have a := (Nat.mul_le_mul_right E.card ge).trans small
  have hp : 0 < (2:ℕ)^n := by positivity
  obtain ⟨x,hx⟩ := outside (E := E) (by omega)
  refine ⟨f,x,m,hf,seen x hx,?_⟩
  change 5/3 < ((7/4:ℝ)/(5/3))^n at grow
  rw [div_pow,lt_div_iff₀ (by positivity), ← pow_succ'] at grow
  exact_mod_cast (fibonacci n).trans_lt (grow.trans hm)

end JumpBounds
