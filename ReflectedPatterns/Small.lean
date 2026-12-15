module

public import ReflectedPatterns.Tensor

/-! # The exceptional local factors at two and three -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Integer version of the local weight, for exact reductions. -/
def localZ (p : ℕ) (s : ℤ) (r n : ℕ) : ℤ :=
  if n%(p^2)=r%(p^2) then 0 else if n%p=r%p then -s else 1

/-- Local numerator over a full prime square period. -/
def totalZ (N p : ℕ) (s t : ℤ) : ℤ :=
  ∑ n ∈ range (p^2), (if p=2 ∧ N%2=1 ∧ n%2=1 then 0 else 1) *
    localZ p s 0 n * localZ p t N n

theorem local_cast (p : ℕ) (s : ℤ) (r n : ℕ) :
    (localZ p s r n : ℝ)=atom p s r n := by
  simp [localZ,atom]

theorem total_cast (N p : ℕ) (s t : ℤ) :
    (totalZ N p s t:ℝ) = ∑ n ∈ range (p^2),both N p s t n := by
  rw [totalZ, Int.cast_sum]
  apply sum_congr rfl
  intro n _
  simp only [Int.cast_mul,local_cast,both,keep]
  split_ifs <;> norm_num <;> tauto

theorem total_reduce (N p : ℕ) (s t : ℤ) :
    totalZ (N%(p^2)) p s t=totalZ N p s t := by
  have he : N%(p^2)%p=N%p :=
    (Nat.mod_modEq N (p^2)).of_dvd (dvd_pow_self _ (by decide : 2≠0))
  unfold totalZ localZ
  by_cases h : p=2
  · subst p
    simp only [he,Nat.mod_mod]
  · simp only [h,he,Nat.mod_mod,false_and]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem small_exact (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1 ≤ |totalZ N p s t| := by
  have hall : ∀ i : Fin (p^2), 1 ≤ |totalZ i.val p s t| := by
    rcases hp with rfl|rfl <;> rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> decide
  rw [←total_reduce N p]
  exact hall ⟨_,Nat.mod_lt _ (by rcases hp with rfl|rfl <;> decide)⟩

theorem small_factor (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1/(p:ℝ)^2 ≤ |cyclicMean (p^2) (both N p s t)| := by
  rw [cyclicMean,←total_cast,abs_div,Nat.abs_cast,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast small_exact hp hs ht N

end
end ReflectedPatterns
end
