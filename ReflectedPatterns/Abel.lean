module

public import ReflectedPatterns.Moebius
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # An Abel bound from the self-convolution alone -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

/-- Ordinary additive convolution, with both endpoints included. -/
def selfSum (a : ℕ → ℂ) (n : ℕ) := ∑ j∈range (n+1),a j*a (n-j)

/-- Uniformity is in the integer total, with no twisting assumption. -/
def SmallPairs (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ‖selfSum a n‖ ≤ ε*n

/-- A damped ordinary generating function. -/
def generating (a : ℕ → ℂ) (q : ℝ) := ∑' n : ℕ,a n*(q:ℂ)^n

theorem initial_cost (ha : SmallPairs a) (he : 0<ε) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ, ‖selfSum a n‖ ≤ C+ε*n := by
  obtain ⟨N,h⟩ := eventually_atTop.mp (ha ε he)
  let C := ∑ n∈range N,‖selfSum a n‖
  have hc : 0≤C := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C,hc,fun n => ?_⟩
  rcases lt_or_ge n N with hn|hn
  · exact (single_le_sum (f:=fun i => ‖selfSum a i‖) (fun _ _ => norm_nonneg _)
      (mem_range.mpr hn)).trans (le_add_of_nonneg_right (by positivity))
  · exact (h _ hn).trans (le_add_of_nonneg_left hc)

theorem damped_sum (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1) :
    Summable fun n : ℕ => ‖a n*(q:ℂ)^n‖ := by
  apply (summable_geometric_of_lt_one h h').of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h]
  exact mul_le_of_le_one_left (by positivity) (hb n)

theorem generating_square (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1) :
    generating a q * generating a q = ∑' n : ℕ, selfSum a n*(q:ℂ)^n := by
  rw [generating,tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (damped_sum hb h h') (damped_sum hb h h')]
  apply tsum_congr
  intro n
  rw [selfSum,sum_mul]
  apply sum_congr rfl
  intro i hi
  have he : (q:ℂ)^i * (q:ℂ)^(n-i) = (q:ℂ)^n := by
    rw [←pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [←he]
  ring

/-- Quantitative Abelian estimate. -/
theorem abel_bound (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1)
    (hc : ∀ n : ℕ, ‖selfSum a n‖ ≤ C+ε*n) :
    ‖generating a q‖^2 ≤ C*(1-q)⁻¹ + ε*(q/(1-q)^2) := by
  have hq : ‖q‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg h]
  have h₁ := summable_geometric_of_lt_one h h'
  have h₂ : Summable fun n : ℕ => (n:ℝ)*q^n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hq
  have h₃ := (h₁.mul_left C).add (h₂.mul_left ε)
  have hh (n : ℕ) : ‖selfSum a n*(q:ℂ)^n‖ ≤ C*q^n+ε*((n:ℝ)*q^n) := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,←mul_assoc,←add_mul]
    exact mul_le_mul_of_nonneg_right (hc n) (by positivity)
  have ht := h₃.of_nonneg_of_le (fun _ => norm_nonneg _) hh
  rw [pow_two,←norm_mul,generating_square hb h h']
  apply (norm_tsum_le_tsum_norm ht).trans
  apply (ht.tsum_le_tsum hh h₃).trans
  rw [Summable.tsum_add (h₁.mul_left C) (h₂.mul_left ε), h₁.tsum_mul_left,h₂.tsum_mul_left,
    tsum_geometric_of_lt_one h h',tsum_coe_mul_geometric_of_norm_lt_one hq]

end
end ReflectedPatterns
end
