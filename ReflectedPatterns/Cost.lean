module

public import ReflectedPatterns.Lower

/-! # A quadratic remainder preserves the coefficient of the harmonic budget -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section


variable {p : ℕ} {s t : ℤ}

theorem reduced_loss {x : ℝ} (hx : 0≤x) (hu : x≤22/25)
    (hp : p.Prime) (h5 : 5≤p) (hb : x*p ≤ 22/5) :
    exp (-(x+40/(p:ℝ)^2)) ≤ 1-x := by
  have hm : exp (-(40/(p:ℝ)^2)) ≤ 1-x^2 := by
    by_cases h : p=5
    · have he : (1+1/10:ℝ)^16 ≤ exp (40/(5:ℝ)^2) := by
        rw [show (40/(5:ℝ)^2) = (16:ℕ)*(1/10:ℝ) by norm_num,Real.exp_natCast_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (1/10)]) _
      subst p
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      apply le_trans _ (mul_le_mul_of_nonneg_left he (by nlinarith : 0≤1-x^2))
      norm_num
      nlinarith
    have h7 : (7:ℝ) ≤ p := by
      have hh : p≠6 := fun e => (by decide : ¬Nat.Prime 6) (e ▸ hp)
      exact_mod_cast (show 7≤p by omega)
    have h₂ : 2*x^2≤40/(p:ℝ)^2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [mul_assoc,←mul_pow]
      nlinarith [show (0:ℝ)≤x*p by positivity]
    have hl : 2*x^2 ≤ 1 := h₂.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith : 0≤1-x^2))
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add_left h₂ 1) (by linarith : 0≤1-x^2))
    nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1-2*x^2 by linarith)]
  rw [neg_add,exp_add]
  apply (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact le_trans (by nlinarith) (mul_le_mul_of_nonneg_right (add_one_le_exp _) (by linarith : 0≤1-x))

theorem charge_times (hp : 5≤p) (s : ℤ) : charge p s * p ≤ 11/5 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h₁ : (0:ℝ)<p := by linarith
  have h₂ : 1/(p:ℝ)^2 * p ≤ 1/5 := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  unfold charge
  rw [add_mul]
  split
  · rw [div_mul_cancel₀ _ h₁.ne']
    linarith
  · linarith

/-- The correction to the two first-order prime costs is absolutely summable. -/
theorem refined_local (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-(charge p s + charge p t + 40/(p:ℝ)^2)) ≤ |cyclicMean (p^2) (both N p s t)| := by
  have hx := add_nonneg (charge_nn p s) (charge_nn p t)
  by_cases h : p=2 ∨ p=3
  · apply le_trans _ (small_factor h hs ht N)
    rw [exp_neg,←one_div]
    have hp0 := hp.pos
    apply one_div_le_one_div_of_le (by positivity)
    have he : (2:ℝ)^4 ≤ exp 4 := by
      rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num,Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    apply le_trans _ (he.trans (exp_le_exp.mpr _))
    · rcases h with rfl|rfl <;> norm_num
    · rcases h with rfl|rfl <;> norm_num <;> linarith
  have h₅ : 5≤p := by
    have := hp.two_le
    have h₄ : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    omega
  have he := reduced_loss hx (by linarith [charge_le h₅ s,charge_le h₅ t]) hp h₅
    (by rw [add_mul];linarith [charge_times h₅ s,charge_times h₅ t])
  exact he.trans ((combined_loss h₅ hs ht N).trans (le_abs_self _))

end
end ReflectedPatterns
end
