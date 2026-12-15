module

public import ReflectedPatterns.Poly

/-! # An elementary cutoff on the Abel grid -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

/-- Ramp rising immediately above exp(−1). -/
def ramp (δ y : ℝ) := min 1 (max 0 ((exp 1*y-1)/δ))

/-- Divide the ramp by its input away from zero. -/
def profile (δ y : ℝ) := ramp δ y / max (exp (-1)) y

theorem profile_identity (h : 0<δ) (y : ℝ) : y*profile δ y=ramp δ y := by
  unfold profile
  by_cases hy : y≤exp (-1)
  · have h₁ : exp 1*y-1≤0 := by
      have hx := mul_le_mul_of_nonneg_left hy (exp_pos 1).le
      rw [←exp_add,add_neg_cancel,exp_zero] at hx
      linarith
    have hz : ramp δ y=0 := by
      rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg h₁ h.le),min_eq_right zero_le_one]
    simp [hz]
  · rw [max_eq_right (le_of_not_ge hy)]
    exact mul_div_cancel₀ _ ((exp_pos _).trans (lt_of_not_ge hy)).ne'

theorem polynomial_cutoff (h : 0<δ) :
    ∃ P : Polynomial ℝ, ∀ y∈Set.Icc (0:ℝ) 1, |y*P.eval y-ramp δ y| ≤ δ*y := by
  have hc : Continuous (profile δ) := by
    apply Continuous.div
    · unfold ramp
      fun_prop
    · fun_prop
    exact fun x => ((exp_pos _).trans_le (le_max_left _ x)).ne'
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc.continuousOn δ h
  refine ⟨P,fun y hy => ?_⟩
  rw [←profile_identity h,←mul_sub,abs_mul,abs_of_nonneg hy.1,mul_comm δ]
  exact mul_le_mul_of_nonneg_left (hP y hy).le hy.1

theorem ramp_zero (h : 0<δ) (hN : 0<N) (hn : N≤n) : ramp δ (radius N^n)=0 := by
  have h₁ : 1-(n:ℝ)/N ≤ 0 := by
    have h₂ : (N:ℝ)≤n := by exact_mod_cast hn
    field_simp
    linarith
  have h₂ : exp 1*radius N^n-1 ≤ 0 := by
    rw [radius_pow,←exp_add,←sub_eq_add_neg]
    exact sub_nonpos.mpr (Real.exp_le_one_iff.mpr h₁)
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg h₂ h.le),min_eq_right zero_le_one]

theorem ramp_one (h : 0<δ) (hN : 0<N) (hn : δ*N≤N-(n:ℝ)) :
    ramp δ (radius N^n)=1 := by
  have h₁ : δ≤1-(n:ℝ)/N := by
    field_simp
    linarith
  rw [ramp,radius_pow,←exp_add,←sub_eq_add_neg,min_eq_left]
  apply le_max_of_le_right
  rw [le_div_iff₀ h,one_mul]
  linarith [add_one_le_exp (1-(n:ℝ)/N)]

theorem ramp_width (h : 0<δ) (N : ℕ) :
    (#((range N).filter fun n : ℕ => (N:ℝ)-n<δ*N):ℝ) ≤ δ*N := by
  apply le_trans (b:=(↑⌊δ*N⌋₊:ℝ)) _ (Nat.floor_le (by positivity))
  apply Nat.cast_le.mpr
  conv_rhs => rw [show ⌊δ*N⌋₊ = #(Ioc 0 ⌊δ*N⌋₊) by simp]
  apply card_le_card_of_injOn (fun n => N-n)
  · intro n h
    obtain ⟨hn,he⟩ := mem_filter.mp h
    replace hn := mem_range.mp hn
    apply mem_Ioc.mpr
    refine ⟨Nat.sub_pos_of_lt hn,Nat.le_floor ?_⟩
    rw [Nat.cast_sub hn.le]
    exact he.le
  intro i hi j hj he
  have h₁ := mem_range.mp (mem_filter.mp hi).1
  have h₂ := mem_range.mp (mem_filter.mp hj).1
  dsimp at he
  omega

end
end ReflectedPatterns
end
