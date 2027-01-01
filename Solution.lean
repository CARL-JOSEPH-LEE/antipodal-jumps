module

public import Mathlib
public import Paper.Extrema
public import Paper.Rates

@[expose] public section

namespace Registry

open Filter Topology Finset

/-- Vertices indexed by a finite coordinate type. -/
abbrev Bits (I : Type) := I → Bool

/-- Move to the neighboring vertex in coordinate i. -/
def flip {I : Type} [DecidableEq I] (p : Bits I) (i : I) : Bits I := Function.update p i (!(p i))

/-- Edges point to strictly higher potential. Every face has one sink. -/
def AbstractCube {I : Type} [DecidableEq I] (f : Bits I → ℕ) : Prop :=
  (∀ p i, f (flip p i) ≠ f p) ∧
  ∀ (base : Bits I) (free : Finset I), ∃! p : Bits I,
    (∀ i, i ∉ free → p i = base i) ∧ ∀ i ∈ free, f (flip p i) ≤ f p

/-- All improving coordinates are flipped in one simultaneous jump. -/
def jump {I : Type} [DecidableEq I] (f : Bits I → ℕ) (p : Bits I) : Bits I :=
  fun i => if f p < f (flip p i) then !(p i) else p i

/-- The trajectory visits distinct vertices through time m and then stops. -/
def Long {J : Type} [DecidableEq J] (f : Bits J → ℕ) (m : ℕ) (x : Bits J) : Prop :=
  (∀ a b : ℕ, a < b → b ≤ m → (jump f)^[a] x ≠ (jump f)^[b] x) ∧
    (jump f)^[m+1] x = (jump f)^[m] x

/-- Vertex of the n-cube. -/
abbrev Vertex (n : ℕ) := Bits (Fin n)

/-- At most 2^d initial vertices can miss the common time. -/
def Common (d e m : ℕ) : Prop :=
  ∃ (f : Vertex (d+e) → ℕ) (E : Finset (Vertex (d+e))),
    AbstractCube f ∧ E.card ≤ 2^d ∧ ∀ x ∉ E, Long f m x

/-- Extremal common time. -/
noncomputable def C (d e : ℕ) := sSup {m | Common d e m}

/-- A hitting-time profile realized by one orientation. -/
def attainable {n : ℕ} (T : Vertex n → ℕ) :=
  ∃ f : Vertex n → ℕ, AbstractCube f ∧ ∀ x, Long f (T x) x

/-- Possible individual times. -/
def peaks (n : ℕ) := {m : ℕ | ∃ T : Vertex n → ℕ, attainable T ∧ ∃ x, T x = m}
/-- Possible sums of times over the vertices. -/
def totals (n : ℕ) := {s : ℕ | ∃ T : Vertex n → ℕ, attainable T ∧ (∑ x, T x) = s}
/-- Worst time over orientations and individual starts. -/
noncomputable def H (n : ℕ) := sSup (peaks n)
/-- Maximum uniform-start mean over orientations. -/
noncomputable def A (n : ℕ) : ℝ := (↑(sSup (totals n) : ℕ) : ℝ) / (2:ℝ)^n

/-- The supremum is attained and the exceptional-set budget bounds the common time. -/
theorem optimal_budget (d e : ℕ) (he : 1 ≤ e) : Common d e (C d e) ∧
    (∀ m, Common d e m → m ≤ C d e) ∧ C d e ≤ 2^d := JumpBounds.greatest d e he

/-- The same coefficient tending to two works simultaneously for every positive excess dimension. -/
theorem uniform_lower : ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 2) ∧
    ∀ᶠ d : ℕ in atTop, ∀ e : ℕ, 1 ≤ e →
      (2:ℝ)^((d:ℝ)-g d * Real.sqrt ((d:ℝ)*Real.logb 2 d)) ≤ C d e := ⟨JumpBounds.gamma, JumpBounds.gamma_limit, JumpBounds.common_time⟩

/-- The maximal mean and maximal worst-case running times both have exponential base two. -/
theorem rates : Tendsto (fun n : ℕ => (A n)^(1 / (n:ℝ))) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => (H n:ℝ)^(1 / (n:ℝ))) atTop (𝓝 2) := JumpBounds.rates

/-- In every sufficiently large dimension some run exceeds the proposed Fibonacci bound. -/
theorem fibonacci : ∀ᶠ n : ℕ in atTop, Nat.fib (n+2) < H n := JumpBounds.peak_fibonacci

end Registry
