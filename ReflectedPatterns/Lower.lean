module

public import ReflectedPatterns.Majorant

/-! # A uniform absolute lower bound on each prime factor -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem charge_nn (p : ℕ) (s : ℤ) : 0 ≤ charge p s := by
  unfold charge
  split <;> positivity

theorem charge_le (hp : 5 ≤ p) (s : ℤ) : charge p s ≤ 11/25 := by
  have h : (5:ℝ) ≤ p := by exact_mod_cast hp
  have h' : (25:ℝ) ≤ (p:ℝ)^2 := by nlinarith
  have h₁ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) h'
  have h₂ := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2 by norm_num) (by norm_num) h
  unfold charge
  split <;> linarith

theorem exp_minorant {x : ℝ} (h : 0≤x) (h' : x≤9/10) :
    exp (-64*x) ≤ 1-x := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith : 0≤1-x))
  nlinarith

theorem tiny_exp (hp : p=2 ∨ p=3) (s t : ℤ) :
    exp (-64*(charge p s + charge p t)) ≤ 1/(p:ℝ)^2 := by
  have hh (v : ℤ) : 1/(p:ℝ)^2 ≤ charge p v := by
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [neg_mul,exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by rcases hp with rfl|rfl <;> norm_num)
  apply le_trans _ (add_one_le_exp _)
  have h₁ := hh s
  have h₂ := hh t
  rcases hp with rfl|rfl <;> norm_num at * <;> linarith

/-- No local hypothesis beyond primality. Small-prime signs enter independently. -/
theorem absolute_local (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-64*(charge p s + charge p t)) ≤ |cyclicMean (p^2) (both N p s t)| := by
  by_cases h : p=2 ∨ p=3
  · exact (tiny_exp h s t).trans (small_factor h hs ht N)
  have h₅ : 5≤p := by
    have := hp.two_le
    have h₄ : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    omega
  have he := exp_minorant (add_nonneg (charge_nn p s) (charge_nn p t))
    (by linarith [charge_le h₅ s,charge_le h₅ t])
  exact he.trans ((combined_loss h₅ hs ht N).trans (le_abs_self _))

end
end ReflectedPatterns
end
