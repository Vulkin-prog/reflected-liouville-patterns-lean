module

public import ReflectedPatterns.Radius
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Passing from Abel kernels to polynomial tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

/-- The extra x makes the approximation error summable. -/
def polyTerm (a : ℕ → ℂ) (P : Polynomial ℝ) (N n : ℕ) : ℂ :=
  a n * ((radius N ^ n * P.eval (radius N ^ n) : ℝ) : ℂ)

theorem polynomial_saving (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (P : Polynomial ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Summable (polyTerm a P N) ∧
      ‖∑' n : ℕ,polyTerm a P N n‖ ≤ ε*N := by
  induction P using Polynomial.induction_on' generalizing ε with
  | add p q ip iq =>
    filter_upwards [ip (half_pos he),iq (half_pos he)] with N hp hq
    have eq : polyTerm a (p+q) N = fun n => polyTerm a p N n + polyTerm a q N n := by
      funext n
      simp [polyTerm,mul_add]
    rw [eq]
    refine ⟨hp.1.add hq.1,?_⟩
    rw [hp.1.tsum_add hq.1]
    exact (norm_add_le _ _).trans (by linarith [hp.2,hq.2])
  | monomial k c =>
    let δ := ε/(|c|+1)
    have hδ : 0<δ := by unfold δ;positivity
    filter_upwards [radial_saving hb ha hδ,eventually_gt_atTop (0:ℕ)] with N h hn
    let q := radius N ^ (k+1)
    have hpos := radius_pos N
    have hl : 0≤q := (pow_pos hpos _).le
    have hu : q ≤ radius N := by
      unfold q
      rw [pow_succ]
      exact mul_le_of_le_one_left hpos.le (pow_le_one₀ hpos.le (radius_lt hn).le)
    have eq : polyTerm a (Polynomial.monomial k c) N =
        fun n => (c:ℂ) * (a n*(q:ℂ)^n) := by
      funext n
      rw [polyTerm,Polynomial.eval_monomial]
      unfold q
      push_cast
      rw [←pow_mul _ (k+1) n,mul_comm (k+1) n,pow_mul,pow_succ]
      ring
    rw [eq]
    have hs := (damped_sum hb hl (hu.trans_lt (radius_lt hn))).of_norm
    refine ⟨hs.mul_left _,?_⟩
    rw [hs.tsum_mul_left,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply (mul_le_mul_of_nonneg_left (h q hl hu) (abs_nonneg c)).trans
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold δ
    field_simp
    linarith

end
end ReflectedPatterns
end
