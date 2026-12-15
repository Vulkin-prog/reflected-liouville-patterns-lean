module

public import ReflectedPatterns.Abel

/-! # A single scale for every positive integral power of the Abel kernel -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

/-- The cutoff N corresponds to the argument exp(−1). -/
def radius (N : ℕ) := exp (-(1/(N:ℝ)))

theorem radius_pos (N : ℕ) : 0<radius N := exp_pos _

theorem radius_lt (hn : 0<N) : radius N<1 := by
  rw [radius,exp_lt_one_iff]
  exact neg_lt_zero.mpr (by positivity)

theorem radius_pow (n N : ℕ) : radius N^n = exp (-(n/(N:ℝ))) := by
  rw [radius,←exp_natCast_mul]
  congr 1
  ring

theorem radius_size (hn : 0<N) :
    (1-radius N)⁻¹ ≤ 2*(N:ℝ) := by
  have h₁ : (1:ℝ)≤N := by exact_mod_cast hn
  have hp : (0:ℝ)<N := by positivity
  have hh := Real.add_one_le_exp (1/(N:ℝ))
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr (radius_lt hn)),radius,exp_neg]
  have hh' := mul_le_mul_of_nonneg_left hh hp.le
  have h₀ : (N:ℝ)*(1/N+1)=1+N := by field_simp
  rw [h₀] at hh'
  have h₂ := mul_le_mul_of_nonneg_right hh (show 0≤2*(N:ℝ)-1 by linarith)
  have h₃ : (1/(N:ℝ)+1)*(2*(N:ℝ)-1) ≥ 2*N := by field_simp;linarith
  field_simp
  nlinarith

theorem radial_saving (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ radius N →
      ‖generating a q‖ ≤ ε*N := by
  obtain ⟨C,hc,hC⟩ := initial_cost ha (show 0<ε^2/8 by positivity)
  have hlim := (tendsto_natCast_atTop_atTop.const_div_atTop C (α:=ℕ)).eventually_lt_const
    (show 0<ε^2/4 by positivity)
  filter_upwards [hlim,eventually_gt_atTop (0:ℕ)] with N hN hn
  intro q h h'
  have h₁ := h'.trans_lt (radius_lt hn)
  have hh := abel_bound hb h h₁ hC
  have hd : (1-q)⁻¹ ≤ 2*(N:ℝ) := by
    apply le_trans _ (radius_size hn)
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr (radius_lt hn))
      (sub_le_sub_left h' 1)
  have hq : q/(1-q)^2 ≤ (2*(N:ℝ))^2 := by
    rw [div_eq_mul_inv,←inv_pow]
    apply (mul_le_of_le_one_left (by positivity) h₁.le).trans
    exact pow_le_pow_left₀ (inv_nonneg.mpr (by linarith)) hd _
  have h₀ := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hN
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  have h₂ := mul_le_mul h₀.le hd (by exact inv_nonneg.mpr (by linarith)) (by positivity)
  nlinarith only [h₂,mul_le_mul_of_nonneg_left hq (show 0≤ε^2/8 by positivity)]

end
end ReflectedPatterns
end
