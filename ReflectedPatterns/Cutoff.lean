module

public import ReflectedPatterns.Ramp

/-! # Removing the Abel weight without losing cancellation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

/-- Sequence after smoothing the sharp cutoff. -/
def rampTerm (a : ℕ → ℂ) (δ : ℝ) (N n : ℕ) := a n * (ramp δ (radius N^n) : ℂ)

theorem ramp_support (a : ℕ → ℂ) (h : 0<δ) (hN : 0<N) :
    ∀ n∉range N,rampTerm a δ N n=0 := by
  intro n hn
  rw [rampTerm,ramp_zero h hN (le_of_not_gt (mt mem_range.mpr hn)),Complex.ofReal_zero,mul_zero]

theorem ramp_cost (hb : ∀ n,‖a n‖≤1) (h : 0<δ) (hN : 0<N) :
    ‖(∑ n∈range N,a n) - ∑' n : ℕ,rampTerm a δ N n‖ ≤ δ*N := by
  rw [tsum_eq_sum (ramp_support a h hN),←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (ramp_width h N)
  rw [←sum_boole]
  apply sum_le_sum
  intro n _
  split
  · have h₁ : 0≤ramp δ (radius N ^ n) := le_min zero_le_one (le_max_left _ _)
    have h₂ : ramp δ (radius N ^ n)≤1 := min_le_left _ _
    rw [rampTerm,←mul_one_sub,norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
    exact (mul_le_of_le_one_left (by linarith) (hb n)).trans (by linarith)
  · rename_i hn
    simp [rampTerm,ramp_one h hN (le_of_not_gt hn)]

theorem polynomial_cost (hb : ∀ n,‖a n‖≤1) (h : 0<δ) (hN : 0<N)
    (P : Polynomial ℝ) (hp : ∀ y∈Set.Icc (0:ℝ) 1,|y*P.eval y-ramp δ y|≤δ*y)
    (hs : Summable (polyTerm a P N)) :
    ‖(∑' n : ℕ,polyTerm a P N n) - ∑' n : ℕ,rampTerm a δ N n‖ ≤ δ*(2*N) := by
  have h₁ := radius_pos N
  have h₂ := radius_lt hN
  have hr : Summable (rampTerm a δ N) := summable_of_ne_finset_zero (ramp_support a h hN)
  rw [←hs.tsum_sub hr]
  have hbound (n : ℕ) : ‖polyTerm a P N n - rampTerm a δ N n‖ ≤ δ*radius N^n := by
    rw [polyTerm,rampTerm,←mul_sub,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans
    exact hp _ ⟨(pow_pos h₁ _).le,pow_le_one₀ h₁.le h₂.le⟩
  have hh := summable_geometric_of_lt_one h₁.le h₂
  have ht := (hh.mul_left δ).of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  apply (norm_tsum_le_tsum_norm ht).trans
  apply (ht.tsum_le_tsum hbound (hh.mul_left δ)).trans
  rw [hh.tsum_mul_left,tsum_geometric_of_lt_one h₁.le h₂]
  exact mul_le_mul_of_nonneg_left (radius_size hN) h.le

/-- For any bounded complex sequence, o(n) cancellation of the additive
self-convolution implies o(N) cancellation of the ordinary prefixes. -/
theorem ordinary_from_pairs (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n‖ ≤ ε*N := by
  have h : 0<ε/4 := by positivity
  obtain ⟨P,hp⟩ := polynomial_cutoff h
  filter_upwards [polynomial_saving hb ha P h,eventually_gt_atTop (0:ℕ)] with N hs hn
  have hh := polynomial_cost hb h hn P hp hs.1
  rw [norm_sub_rev] at hh
  apply (norm_le_norm_sub_add _ (∑' n : ℕ,rampTerm a (ε/4) N n)).trans
  linarith [ramp_cost hb h hn,hs.2,norm_le_norm_sub_add (∑' n : ℕ,rampTerm a (ε/4) N n)
    (∑' n : ℕ,polyTerm a P N n)]

end
end ReflectedPatterns
end
