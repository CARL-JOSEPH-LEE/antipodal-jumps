module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Budget

@[expose] public section

/-! The exponent loss. All estimates are independent of the number
of extra coordinates, and use binary length to avoid rounding conventions. -/

namespace JumpBounds
open Filter Topology

private theorem log_increases : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

theorem bits_increases : Tendsto bits atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_succ _) log_increases

theorem bits_negligible : Tendsto (fun n => (bits n : ℝ) / n) atTop (𝓝 0) := by
  have lim : Tendsto (fun t : ℕ => ((t:ℝ)+1) / 2^t) atTop (𝓝 0) := by
    have a := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : 1 < (2:ℝ))
    have b := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : 1 < (2:ℝ))
    simpa [add_div] using a.add b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (lim.comp log_increases) (Eventually.of_forall fun n => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (bits n : ℝ) / n ≤ ((Nat.log 2 n:ℝ)+1) / 2^(Nat.log 2 n)
  rw [bits, Nat.cast_add, Nat.cast_one]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')

theorem layers_increases : Tendsto layers atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h := bits_negligible.eventually (gt_mem_nhds
    (show (0:ℝ) < 1 / ((b:ℝ)*b+1) by positivity))
  filter_upwards [h, eventually_gt_atTop 0] with n hn nz
  change (bits n:ℝ) / n < 1 / ((b:ℝ)*b+1) at hn
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hn
  have p : bits n * (b*b+1) < n := by exact_mod_cast hn
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (show 0 < bits n from Nat.succ_pos _)).mpr
  nlinarith

noncomputable def coefficient (d : ℕ) : ℝ :=
  2 * (1 + 5 / (layers d:ℝ)) * (1 + (bits (bits d):ℝ) / bits d + 4 / (bits d:ℝ))

theorem coefficient_limit : Tendsto coefficient atTop (𝓝 2) := by
  have a : Tendsto (fun d => 5 / (layers d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp layers_increases)
  have b : Tendsto (fun d => 4 / (bits d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp bits_increases)
  have c : Tendsto (fun d => (bits (bits d):ℝ) / bits d) atTop (𝓝 0) :=
    bits_negligible.comp bits_increases
  have I := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
  unfold coefficient
  simpa using ((I.add a).const_mul 2).mul ((I.add c).add b)

theorem quantitative :
    ∀ᶠ d : ℕ in atTop, ∀ e : ℕ, ∃ j : ℕ,
      (d:ℝ) ≤ j + coefficient d * Real.sqrt (d * (bits d:ℝ)) ∧ Common d e (2^j) := by
  filter_upwards [layers_increases.eventually (eventually_ge_atTop 8)] with d hd
  intro e
  obtain ⟨j,hj,c⟩ := tuned d e hd
  refine ⟨j,?_,c⟩
  have ps : 0 < (layers d:ℝ) := by exact_mod_cast (show layers d > 0 by omega)
  have pl : 0 < (bits d:ℝ) := by exact_mod_cast (show bits d > 0 from Nat.succ_pos _)
  have low : (layers d:ℝ)^2 * bits d ≤ d := by exact_mod_cast (scales d).1
  have sqr : (layers d:ℝ)*bits d ≤ Real.sqrt (d * (bits d:ℝ)) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow, sq (bits d:ℝ), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right low pl.le
  calc
    _ ≤ (j:ℝ) + 2 * ((layers d:ℝ)+5) * ((bits d:ℝ)+bits (bits d)+4) := by
      exact_mod_cast hj.trans (Nat.add_le_add_left (penalty_bound d (by omega)) j)
    _ = (j:ℝ) + coefficient d * ((layers d:ℝ)*bits d) := by
      unfold coefficient
      field_simp
    _ ≤ _ := by exact add_le_add_right (mul_le_mul_of_nonneg_left sqr
                    (by unfold coefficient; positivity)) _

end JumpBounds
