module

public import ReflectedPatterns.Paper
public import ReflectedPatterns.Fourier

/-! # All four main assertions from the sole binary Möbius estimate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}
variable {θ β C : ℝ}

theorem mob_AP_of_pairs (h : MobPairs) : MobAP := by
  let a := fun n => (mob n:ℂ)
  have hb (n : ℕ) : ‖a n‖≤1 := by
    simpa [a,Complex.norm_real,Real.norm_eq_abs] using mob_abs n
  have hc : SmallPairs a := by
    intro ε he
    filter_upwards [h _ he] with n hn
    simpa [selfSum,sum_range_succ,a,mob_zero,←Complex.ofReal_mul,←Complex.ofReal_sum,
      Complex.norm_real,Real.norm_eq_abs] using hn
  intro d hd r hr ε he
  simpa only [a,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using
    residue_from_pairs hb hc hd hr he

/-- A single, unrestricted asymptotic statement about Möbius suffices for
uniform linear lower bounds on independent tight perturbations. -/
theorem single_input (hp : MobPairs) (hf : ∀ f∈F,Signs f) (ht : Tight F) :
    UniformDensity F :=
  moebius_transfer (mob_AP_of_pairs hp) hp hf ht

/-- Source Theorems 1.1 and 1.2 and a simultaneous extension with a linear rate. -/
theorem single_budget (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) :=
  budget_density (mob_AP_of_pairs hp) hp hθ M

/-- The single-input form of Corollary 1.3. -/
theorem single_counting (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) :=
  counting_density (mob_AP_of_pairs hp) hp hb hb' hc

/-- The single-input form of the strengthened Theorem 1.4. -/
theorem single_prime (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) :=
  no_exceptions (mob_AP_of_pairs hp) hp

end
end ReflectedPatterns
end
