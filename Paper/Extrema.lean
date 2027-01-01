module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Loss
public import Paper.Runs

@[expose] public section

/-! The extremal function C and the uniform logarithmic form of Theorem 1.1. -/
namespace JumpBounds
open Filter Topology Antipodes CubeLift Splice

private theorem singleton_run : Journey 1 (Fin 0) := by
  refine ⟨fun _ => 0,fun _ _ => false,⟨fun _ i => Fin.elim0 i,?_⟩,?_,?_,?_⟩
  · intro b F
    exact ⟨b,⟨fun _ _ => rfl,fun _ _ => le_rfl⟩,fun _ _ => Subsingleton.elim _ _⟩
  · intros; omega
  · intros; omega
  exact Subsingleton.elim _ _

theorem common_one (d e : ℕ) : Common d e 1 := by
  obtain ⟨f,E,c,small,h⟩ := spread (n := d+e) (k := e)
    (by decide : 0 < 1) (by simp) singleton_run
  rw [pow_add, mul_comm (2^d)] at small
  exact ⟨f,E,c,Nat.le_of_mul_le_mul_left small (by positivity),h⟩

noncomputable def C (d e : ℕ) := sSup {m | Common d e m}

theorem greatest (d e : ℕ) (he : 1 ≤ e) : Common d e (C d e) ∧
    (∀ m, Common d e m → m ≤ C d e) ∧ C d e ≤ 2^d := by
  have bounded : BddAbove {m | Common d e m} := ⟨2^d,fun _ h => upper he h⟩
  have h : Common d e (C d e) := Nat.sSup_mem ⟨1,common_one d e⟩ bounded
  exact ⟨h,fun _ hm => le_csSup bounded hm,upper he h⟩

noncomputable def gamma (d : ℕ) :=
  coefficient d * Real.sqrt (1 + 1 / Real.logb 2 d)

theorem gamma_limit : Tendsto gamma atTop (𝓝 2) := by
  have a : Tendsto (fun d : ℕ => 1 / Real.logb 2 d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((Real.tendsto_logb_atTop (by norm_num : 1 < (2:ℝ))).comp
      tendsto_natCast_atTop_atTop)
  unfold gamma
  simpa using coefficient_limit.mul (a.const_add 1).sqrt

private theorem length_le {d : ℕ} (hd : 1 < d) : (bits d:ℝ) ≤ Real.logb 2 d + 1 := by
  have l : (2:ℝ) ^ Nat.log 2 d ≤ d :=
    by exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
  have le := (Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity)
    (show (0:ℝ) < d by positivity)).mpr l
  rw [← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at le
  simpa [bits] using le

/-- For each large d the same exponent works for every positive e. -/
theorem common_time :
    ∀ᶠ d : ℕ in atTop, ∀ e : ℕ, 1 ≤ e →
      (2:ℝ)^((d:ℝ)-gamma d * Real.sqrt ((d:ℝ)*Real.logb 2 d)) ≤ C d e := by
  filter_upwards [quantitative,eventually_gt_atTop 1] with d h hd
  intro e he
  obtain ⟨j,hj,c⟩ := h e
  have pl : 0 < Real.logb 2 d := Real.logb_pos (by norm_num) (by exact_mod_cast hd)
  have pc : 0 ≤ coefficient d := by unfold coefficient; positivity
  have cost : coefficient d * Real.sqrt (d * (bits d:ℝ)) ≤
      gamma d * Real.sqrt ((d:ℝ)*Real.logb 2 d) := by
    unfold gamma
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ pc
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ (d:ℝ) * (Real.logb 2 d + 1) := mul_le_mul_of_nonneg_left (length_le hd) (by positivity)
      _ = _ := by field_simp
  calc
    _ ≤ (2:ℝ)^(j:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = (↑(2^j:ℕ):ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ _ := by exact_mod_cast (greatest d e he).2.1 _ c

end JumpBounds
