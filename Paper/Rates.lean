module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Extrema

@[expose] public section

/-! Extremizing over actual first hitting times, with a uniform initial vertex. -/
namespace JumpBounds
open Antipodes CubeLift Filter Topology Finset

def attainable {n : ℕ} (T : Vertex n → ℕ) :=
  ∃ f : Vertex n → ℕ, AbstractCube f ∧ ∀ x, Long f (T x) x

def peaks (n : ℕ) := {m : ℕ | ∃ T : Vertex n → ℕ, attainable T ∧ ∃ x, T x = m}
def totals (n : ℕ) := {s : ℕ | ∃ T : Vertex n → ℕ, attainable T ∧ (∑ x, T x) = s}

noncomputable def H (n : ℕ) := sSup (peaks n)
noncomputable def A (n : ℕ) : ℝ := (↑(sSup (totals n) : ℕ) : ℝ) / (2:ℝ)^n

theorem first_time {n m k : ℕ} {f : Vertex n → ℕ} {x : Vertex n}
    (a : Long f m x) (b : Long f k x) : m = k := by
  rcases lt_trichotomy m k with t | t | t
  · exact (b.1 m (m+1) (by omega) t a.2.symm).elim
  · exact t
  · exact (a.1 k (k+1) (by omega) t b.2.symm).elim

theorem exists_times (n : ℕ) : ∃ T : Vertex n → ℕ, attainable T := by
  obtain ⟨f,_,hf,_,_⟩ := common_one n 0
  choose T h using terminates hf
  exact ⟨T,f,hf,fun x => (h x).1⟩

theorem peaks_bound (n : ℕ) : (peaks n).Nonempty ∧ BddAbove (peaks n) ∧ H n < 2^n := by
  obtain ⟨T,hT⟩ := exists_times n
  let v : Vertex n := fun _ => false
  have ne : (peaks n).Nonempty := ⟨T v,T,hT,v,rfl⟩
  have less : ∀ m ∈ peaks n, m < 2^n := by
    rintro _ ⟨S,⟨f,c,t⟩,x,rfl⟩
    obtain ⟨u,hu,lt⟩ := terminates c x
    rwa [first_time (t x) hu]
  have bd : BddAbove (peaks n) := ⟨2^n,fun _ a => (less _ a).le⟩
  exact ⟨ne,bd,less _ (Nat.sSup_mem ne bd)⟩

theorem totals_bound (n : ℕ) : (totals n).Nonempty ∧ BddAbove (totals n) ∧ A n ≤ H n := by
  obtain ⟨T,hT⟩ := exists_times n
  have ne : (totals n).Nonempty := ⟨_,T,hT,rfl⟩
  have bd : ∀ s ∈ totals n, s ≤ H n * 2^n := by
    rintro _ ⟨S,hS,rfl⟩
    calc
      _ ≤ ∑ _x : Vertex n, H n := by
        exact sum_le_sum fun x _ => le_csSup (peaks_bound n).2.1 ⟨S,hS,x,rfl⟩
      _ = _ := by simp [Vertex,Bits,mul_comm]
  have h : BddAbove (totals n) := ⟨_,fun _ a => bd _ a⟩
  refine ⟨ne,h,(div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr ?_⟩
  exact_mod_cast bd _ (Nat.sSup_mem ne h)

theorem mean_lower {b : ℝ} (lo : 1 < b) (hi : b < 2) :
    ∀ᶠ n : ℕ in atTop, b^n < A n := by
  filter_upwards [mean lo hi] with n hn
  obtain ⟨f,c,h⟩ := hn
  choose T ht using terminates c
  have mem : (∑ x, T x) ∈ totals n := ⟨T,⟨f,c,fun x => (ht x).1⟩,rfl⟩
  apply (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
  rw [mul_comm]
  refine (h T (fun x => (ht x).1.2)).trans_le ?_
  exact_mod_cast le_csSup (totals_bound n).2.1 mem

private theorem root_limit (a : ℕ → ℝ)
    (lower : ∀ n, A n ≤ a n) (higher : ∀ n, a n ≤ (H n:ℝ)) :
    Tendsto (fun n => (a n)^(1 / (n:ℝ))) atTop (𝓝 2) := by
  have root (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : n > 0) :
      (x^n) ^ (1 / (n:ℝ)) = x := by
    rw [← Real.rpow_natCast_mul hx, mul_one_div, div_self (by positivity), Real.rpow_one]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨b,cb,b2⟩ := exists_between (show max c 1 < (2:ℝ) by exact max_lt hc (by norm_num))
    have lb : 1 < b := (le_max_right _ _).trans_lt cb
    have pb : 0 < b := by linarith
    filter_upwards [mean_lower lb b2,eventually_gt_atTop 0] with n h hn
    calc
      c < b := (le_max_left _ _).trans_lt cb
      _ = _ := (root b pb.le n hn).symm
      _ < _ := Real.rpow_lt_rpow (by positivity) (h.trans_le (lower n)) (by positivity)
  intro c hc
  filter_upwards [eventually_gt_atTop 0] with n hn
  have pos : 0 ≤ a n := le_trans (by unfold A; positivity) (lower n)
  calc
    _ ≤ ((2:ℝ)^n)^(1 / (n:ℝ)) :=
      Real.rpow_le_rpow pos ((higher n).trans (by exact_mod_cast (peaks_bound n).2.2.le))
        (by positivity)
    _ = _ := root 2 (by norm_num) n hn
    _ < _ := hc

theorem rates :
    Tendsto (fun n : ℕ => (A n)^(1 / (n:ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (H n:ℝ)^(1 / (n:ℝ))) atTop (𝓝 2) :=
  ⟨root_limit _ (fun _ => le_rfl) (fun n => (totals_bound n).2.2),
   root_limit _ (fun n => (totals_bound n).2.2) (fun _ => le_rfl)⟩

theorem peak_fibonacci : ∀ᶠ n : ℕ in atTop, Nat.fib (n+2) < H n := by
  filter_upwards [beats_fibonacci] with n h
  obtain ⟨f,x,m,hf,hx,gt⟩ := h
  choose T ht using terminates hf
  have mem : m ∈ peaks n :=
    ⟨T,⟨f,hf,fun y => (ht y).1⟩,x,first_time (ht x).1 hx⟩
  exact gt.trans_le (le_csSup (peaks_bound n).2.1 mem)

end JumpBounds
