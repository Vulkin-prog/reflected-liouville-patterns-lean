module

public import ReflectedPatterns.Model
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Ordered pairs with independent prime perturbations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Mathlib's zero-extended Liouville function. -/
def L (n : ℕ) : ℤ := ArithmeticFunction.liouville n

/-- Sites n = d m with m avoiding every prime in P. The total is X+1. -/
def sites (X d : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => d ∣ n ∧ ∀ p ∈ P, ¬ d*p ∣ n

/-- Ordered sign patterns, indexed by the total. -/
def patterns (N : ℕ) (f g : ℕ → ℤ) (s t : ℤ) : Finset ℕ :=
  (Ioo 0 N).filter fun n => f n = s ∧ g (N-n) = t

/-- Sifted Liouville counts. -/
def matchAt (X d : ℕ) (P : Finset ℕ) (s t : ℤ) :=
  sites X d P ∩ patterns (X+1) L L s t

/-- Fixed-progression marginal means. -/
def Marginals : Prop := ∀ d : ℕ, 0 < d → ∀ r : ℕ, r < d →
  Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with n%d=r, (L n : ℝ))/X) atTop (𝓝 0)

/-- Fixed divisibility masks only. No uniformity in d. -/
def Reflections : Prop := ∀ d : ℕ, 0 < d →
  Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L n : ℝ)*L (X+1-n))/X) atTop (𝓝 0)

/-- Uniform tightness of the reciprocal prime mass. -/
def Tight (F : Set (ℕ → ℤ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ f ∈ F, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ f p = 1 ∧ Y < p) → ∑ p ∈ P, 1/(p:ℝ) ≤ ε

/-- Linear lower bound simultaneous in the two sign functions and the two targets. -/
def UniformDensity (F : Set (ℕ → ℤ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ f ∈ F, ∀ g ∈ F, ∀ s t : ℤ,
    (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → c*N ≤ (#(patterns N f g s t) : ℝ)

theorem L_signs : Signs L := by
  refine ⟨by simp [L],fun n hn => ?_,ArithmeticFunction.liouville_apply_mul⟩
  rw [L,ArithmeticFunction.liouville_apply hn.ne']
  generalize ArithmeticFunction.cardFactors n = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h|h <;> simp [h]

theorem L_prime (hp : p.Prime) : L p = -1 := by
  simp [L,ArithmeticFunction.liouville_apply hp.ne_zero,ArithmeticFunction.cardFactors_apply_prime hp]

/-- No exceptional prime divisor means exact agreement. -/
theorem clean_value (hf : Signs f) (h : ∀ p : ℕ, p.Prime → p ∣ n → f p ≠ 1) :
    f n = L n := by
  induction n using Nat.recOnMul with
  | zero => rw [hf.1,L_signs.1]
  | one => rw [sign_one hf,sign_one L_signs]
  | prime p hp =>
    rw [L_prime hp]
    exact (hf.2.1 _ hp.pos).resolve_left (h p hp (dvd_refl _))
  | mul a b ha hb =>
    rw [hf.2.2,L_signs.2.2,ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _)),
      hb (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))]

theorem mem_sites :
    n ∈ sites X d P ↔ (0<n ∧ n≤X) ∧ d ∣ n ∧ ∀ p∈P, ¬d*p ∣ n := by
  simp only [sites,mem_filter,mem_Ioc]

theorem mem_patterns :
    n ∈ patterns X f g s t ↔ (0<n ∧ n<X) ∧ f n=s ∧ g (X-n)=t := by
  simp only [patterns,mem_filter,mem_Ioo]

end
end ReflectedPatterns
end
