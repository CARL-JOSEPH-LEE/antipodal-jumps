module
-- Module-system port for Palomar. Original source credits are in NOTICE.

public import Paper.Frequency

@[expose] public section

/-! Termination on any scored cube and the uniform-start mean. -/
namespace JumpBounds
open CubeLift Antipodes Finset Filter

variable {n : ℕ} {f : Vertex n → ℕ}

def face (b : Vertex n) (F : Finset (Fin n)) (x : Vertex n) :=
  ∀ i, i ∉ F → x i = b i

def pattern (f : Vertex n → ℕ) (b : Vertex n) (F A : Finset (Fin n)) (x : Vertex n) :=
  face b F x ∧ ∀ i ∈ F, (f x < f (flip x i) ↔ i ∈ A)

/-- Reversing a coordinate interchanges the two candidate sinks of opposite facets. -/
theorem unique_pattern (hf : AbstractCube f) (A : Finset (Fin n)) :
    ∀ b F, ∃! x, pattern f b F A x := by
  induction A using Finset.induction_on with
  | empty =>
    intro b F
    simpa [pattern,face] using hf.2 b F
  | @insert i A hi ih =>
    intro b F
    by_cases h : i ∈ F
    · obtain ⟨x,hx,only⟩ := ih b F
      have localize (w z : Vertex n) (hw : face b F w) (hz : face b F z)
          (hwz : z i = w i) : face w (F.erase i) z := by
        intro j hj
        by_cases e : j = i
        · exact e.symm ▸ hwz
        · have a : j ∉ F := fun m => hj (mem_erase.mpr ⟨e,m⟩)
          exact (hz j a).trans (hw j a).symm
      have other (z : Vertex n) (hz : face (flip x i) (F.erase i) z) : face b F z := by
        intro j hj
        rw [hz j (fun c => hj (mem_erase.mp c).2),
          kept _ (show j ≠ i from fun eq => hj (eq.symm ▸ h)),hx.1 j hj]
      obtain ⟨y,hy,uniqueY⟩ := ih (flip x i) (F.erase i)
      have yi : y i = !(x i) := (hy.1 i (by simp)).trans (flipped _ _)
      have dif : y i ≠ x i := by rw [yi]; cases x i <;> decide
      have goes : f y < f (flip y i) := by
        by_contra no
        apply dif
        apply congrFun (only y ⟨other y hy.1,?_⟩)
        intro j hj
        by_cases e : j = i
        · subst j; simp [no,hi]
        exact hy.2 j (mem_erase.mpr ⟨e,hj⟩)
      refine ⟨y, ⟨other y hy.1, ?_⟩, ?_⟩
      · intro j hj
        by_cases e : j = i
        · subst j; simp [goes]
        simpa [e] using hy.2 j (mem_erase.mpr ⟨e,hj⟩)
      intro z hz
      have rest : ∀ j ∈ F.erase i, (f z < f (flip z j) ↔ j ∈ A) := by
        intro j hj
        simpa [(mem_erase.mp hj).1] using hz.2 j (mem_erase.mp hj).2
      have ne : z i ≠ x i := by
        intro eq
        have ex := (ih x (F.erase i)).unique
          (show pattern f x (F.erase i) A z from ⟨localize x z hx.1 hz.1 eq,rest⟩)
          (show pattern f x (F.erase i) A x from ⟨fun _ _ => rfl,
            fun j hj => hx.2 j (mem_erase.mp hj).2⟩)
        subst z
        exact hi ((hx.2 i h).mp ((hz.2 i h).mpr (mem_insert_self _ _)))
      have agree : z i = flip x i i := by
        rw [flipped]
        cases a : z i <;> cases b' : x i <;> simp [a,b'] at ne ⊢
      exact uniqueY z ⟨localize _ z (other _ (fun _ _ => rfl)) hz.1 agree, rest⟩
    · have e : pattern f b F (insert i A) = pattern f b F A := by
        funext z
        apply propext
        apply and_congr_right
        intro _
        apply forall_congr'
        intro j
        apply forall_congr'
        intro hj
        have ne : j ≠ i := fun eq => h (eq ▸ hj)
        simp [ne]
      rw [e]
      exact ih b F

theorem progress (hf : AbstractCube f) (x : Vertex n) (hm : jump f x ≠ x) :
    f x < f (jump f x) := by
  classical
  let F := univ.filter fun i => f x < f (flip x i)
  let U := univ.filter (face x F)
  have hx : x ∈ U := mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩
  have hj : jump f x ∈ U := by
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    simp [jump, show ¬f x < f (flip x i) from fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)]
  have least (y : Vertex n) (hy : y ∈ U) (small : ∀ z ∈ U, f y ≤ f z) : y = x := by
    apply (unique_pattern hf F x F).unique
    · refine ⟨(mem_filter.mp hy).2, fun i hi => iff_of_true ?_ hi⟩
      have h : flip y i ∈ U := by
        refine mem_filter.mpr ⟨mem_univ _,fun j hj => ?_⟩
        rw [kept _ (show j ≠ i from fun e => hj (e.symm ▸ hi)), (mem_filter.mp hy).2 j hj]
      exact lt_of_le_of_ne (small _ h) (hf.1 y i).symm
    · exact ⟨fun _ _ => rfl, fun i hi => iff_of_true (mem_filter.mp hi).2 hi⟩
  obtain ⟨y,hy,small⟩ := exists_min_image U f ⟨x,hx⟩
  have eq := least y hy small
  subst y
  exact lt_of_not_ge fun bad => hm (least _ hj fun z hz => bad.trans (small z hz))

/-- The first stationary index exists and is strictly smaller than the vertex count. -/
theorem terminates (hf : AbstractCube f) (x : Vertex n) :
    ∃ m : ℕ, Long f m x ∧ m < 2^n := by
  classical
  let v := fun i : ℕ => (jump f)^[i] x
  have inc (m : ℕ) (h : ∀ i < m, v (i+1) ≠ v i) :
      StrictMonoOn (fun i => f (v i)) (Set.Iic m) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
    intro a _ _ hb
    change a+1 ≤ m at hb
    change f (v a) < f ((jump f)^[a+1] x)
    rw [Function.iterate_succ_apply']
    apply progress hf
    simpa [v, Function.iterate_succ_apply'] using h a hb
  have bound (m : ℕ) (h : ∀ i < m, v (i+1) ≠ v i) : m < 2^n := by
    have card : (Icc 0 m).card ≤ (univ : Finset (Vertex n)).card := by
      apply card_le_card_of_injOn v (fun _ _ => mem_univ _)
      intro a ha b hb eq
      exact (inc m h).injOn (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 (congrArg f eq)
    simpa [Nat.card_Icc,Vertex,Bits] using card
  have hit : ∃ i, v (i+1) = v i := by
    by_contra! never
    exact lt_irrefl _ (bound (2^n) fun i _ => never i)
  have minimal : ∀ i < Nat.find hit, v (i+1) ≠ v i := fun _ hi => Nat.find_min hit hi
  refine ⟨Nat.find hit, ⟨?_, Nat.find_spec hit⟩, bound _ minimal⟩
  intro i j lt hj eq
  exact (inc _ minimal (lt.le.trans hj) hj lt).ne (congrArg f eq)

/-- The obstruction persists even for bounds on the uniform-start
mean, allowing any integer stopping times certified by stationarity. -/
theorem mean {r : ℝ} (lo : 1 < r) (hi : r < 2) :
    ∀ᶠ n : ℕ in atTop, ∃ f : Bits (Fin n) → ℕ, AbstractCube f ∧
      ∀ T : Bits (Fin n) → ℕ, (∀ x, (jump f)^[T x+1] x = (jump f)^[T x] x) →
        (2:ℝ)^n * r^n < ∑ x, (T x : ℝ) := by
  obtain ⟨b,br,bt⟩ := exists_between hi
  have rp : 0 < r := by linarith
  have lim := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div rp).mpr br)
  obtain ⟨d,pd,slow⟩ := near_full (b := b) (lo.trans br) bt
  filter_upwards [slow,eventually_ge_atTop d,
    lim.eventually (eventually_gt_atTop (2:ℝ))] with n h large ratio
  obtain ⟨m,f,E,long,cube,small,path⟩ := h
  refine ⟨f,cube,?_⟩
  intro T good
  change 2 < (b / r)^n at ratio
  rw [div_pow,lt_div_iff₀ (by positivity)] at ratio
  have pos : 0 < n/d := Nat.div_pos large pd
  have ge : 2 ≤ 2^(n/d) := one_lt_pow₀ (show 1 < (2:ℕ) by decide) pos.ne'
  let U := (univ : Finset (Bits (Fin n))) \ E
  have sz : 2^n ≤ 2 * U.card := by
    have u : U.card + E.card = 2^n := by
      rw [show U = univ \ E from rfl,card_sdiff_add_card_eq_card (subset_univ E)]
      simp
    have s := (Nat.mul_le_mul_right E.card ge).trans small
    omega
  have sz' : (2:ℝ)^n ≤ 2 * (U.card : ℝ) := by exact_mod_cast sz
  have up : 0 < (U.card : ℝ) := by
    have : 0 < (2:ℝ)^n := by positivity
    linarith
  calc
    _ ≤ 2 * (U.card : ℝ) * r^n := mul_le_mul_of_nonneg_right sz' (by positivity)
    _ = (U.card : ℝ) * (2*r^n) := by ring
    _ < (U.card : ℝ) * m := mul_lt_mul_of_pos_left (ratio.trans long) up
    _ = ∑ _x ∈ U, (m : ℝ) := by simp
    _ ≤ ∑ x ∈ U, (T x : ℝ) := by
      apply sum_le_sum
      intro x hx
      have tm : m ≤ T x := by
        by_contra! bad
        exact (path x (mem_sdiff.mp hx).2).1 _ _ (Nat.lt_succ_self _) bad (good x).symm
      exact_mod_cast tm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity

end JumpBounds
