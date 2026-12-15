module

public import ReflectedPatterns.Cost
public import Mathlib.Analysis.PSeries

/-! # Uniform positivity on arbitrarily large panels -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- A convenient finite constant independent of the functions. -/
def squareMass : ℝ := ∑' n : ℕ, if n.Prime then 1/(n:ℝ)^2 else 0

/-- A deliberately conservative positive lower bound. -/
def margin (M : ℝ) := exp (-(42*squareMass + 4*M))

theorem square_summable : Summable (fun n : ℕ => 1/(n:ℝ)^2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

theorem prime_mass (Y : ℕ) : (∑ p∈Y.primesLE,1/(p:ℝ)^2) ≤ squareMass := by
  have hs : Summable (fun n : ℕ => if n.Prime then 1/(n:ℝ)^2 else 0) := by
    apply Summable.of_nonneg_of_le _ _ square_summable
    · intro n;split <;> positivity
    · intro n;split <;> first | exact le_rfl | positivity
  apply le_trans _ (hs.sum_le_tsum Y.primesLE (fun _ _ => by split <;> positivity))
  exact le_of_eq (sum_congr rfl fun p hp => by simp [(Nat.mem_primesLE.mp hp).2])

theorem square_tail (he : 0<ε) : ∃ Y : ℕ, ∀ P : Finset ℕ,
    (∀ p∈P,Y<p) → ∑ p∈P,1/(p:ℝ)^2 ≤ ε := by
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp square_summable _ (gt_mem_nhds he)
  refine ⟨S.sup id,fun P hp => le_of_lt (hS P (disjoint_left.mpr ?_))⟩
  exact fun p h h' => (not_le.mpr (hp p h)) (Finset.le_sup (f:=id) h')

theorem total_charge (f : ℕ → ℤ) (Y : ℕ) :
    ∑ p∈Y.primesLE,charge p (f p) ≤ squareMass + 2*∑ p∈marks f Y,1/(p:ℝ) := by
  have he : Y.primesLE.filter (fun p => f p=1) = marks f Y := by
    ext p
    rw [mem_filter,Nat.mem_primesLE,mark_iff]
    tauto
  simp only [charge,sum_add_distrib]
  apply add_le_add (prime_mass Y)
  rw [←sum_filter,he,mul_sum]
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

theorem uniform_mass (ht : Tight F) :
    ∃ M : ℝ, ∀ f∈F, ∀ Y, ∑ p∈marks f Y,1/(p:ℝ) ≤ M := by
  obtain ⟨M,hM⟩ := joint_mass_bound ht
  exact ⟨M,fun f hf Y => by simpa [jointMarks] using hM f hf f hf Y⟩

theorem product_lower (hf : Signs f) (hg : Signs g)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M ≤ |∏ p∈Y.primesLE,cyclicMean (p^2) (both N p (f p) (g p))| := by
  rw [Finset.abs_prod]
  apply le_trans (b:=∏ p∈Y.primesLE,exp (-(charge p (f p) + charge p (g p) + 40/(p:ℝ)^2)))
  · rw [margin,←Real.exp_sum,exp_le_exp,sum_neg_distrib,sum_add_distrib,sum_add_distrib]
    have h₀ : (∑ p∈Y.primesLE,40/(p:ℝ)^2) ≤ 40*squareMass := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (prime_mass Y) (by norm_num : (0:ℝ)≤40))
      rw [mul_sum]
      exact le_of_eq (sum_congr rfl fun p _ => by ring)
    linarith [total_charge f Y,total_charge g Y]
  apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro p hp
  have h := (Nat.mem_primesLE.mp hp).2
  exact refined_local h (hf.2.1 p h.pos) (hg.2.1 p h.pos) N

end
end ReflectedPatterns
end
