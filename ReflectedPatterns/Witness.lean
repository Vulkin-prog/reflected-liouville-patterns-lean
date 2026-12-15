module

public import ReflectedPatterns.Omissions

/-! # A signed Möbius test for a single ordered pattern -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Weighted reflected sum over n=0,…,N−1. -/
def coupled (N : ℕ) (u v : ℕ → ℝ) :=
  ∑ n∈range N, keep N n * u n * v (N-n)

/-- A coefficient bounded by four, supported on the prescribed pattern. -/
def detector (f : ℕ → ℤ) (s : ℤ) (n : ℕ) := weight f n + s*mob n

theorem detector_eq (f : ℕ → ℤ) (s : ℤ) (n : ℕ) :
    detector f s n = ((f n:ℝ) + s)*mob n := by
  rw [detector,weight];ring

theorem detector_zero (f : ℕ → ℤ) (s : ℤ) : detector f s 0=0 := by
  rw [detector_eq,mob_zero,mul_zero]

theorem detector_bound (hf : Signs f) (hs : s=1 ∨ s= -1) (n : ℕ) : |detector f s n|≤2 := by
  rw [detector]
  apply (abs_add_le _ _).trans
  rw [abs_mul,sign_abs hs,one_mul]
  linarith [weight_abs hf n,mob_abs n]

theorem detector_support (hf : Signs f) (hs : s=1 ∨ s= -1) (hn : f n≠s) :
    detector f s n=0 := by
  rcases n.eq_zero_or_pos with rfl|h
  · exact detector_zero _ _
  rw [detector_eq]
  rcases hf.2.1 n h with e|e <;> rcases hs with rfl|rfl <;>
    first | contradiction | norm_num [e]

theorem witness_bound (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (N : ℕ) :
    |coupled N (detector f s) (detector g t)| ≤ 4*(#(patterns N f g s t):ℝ) := by
  have he : coupled N (detector f s) (detector g t) =
      ∑ n∈patterns N f g s t,keep N n * detector f s n * detector g t (N-n) := by
    symm
    apply sum_subset
    · exact fun n h => mem_range.mpr (mem_patterns.mp h).1.2
    intro n hn h
    replace hn := mem_range.mp hn
    rcases n.eq_zero_or_pos with rfl|h'
    · simp [detector_zero]
    by_cases hu : f n=s
    · have hu' : g (N-n)≠t := fun e => h (mem_patterns.mpr ⟨⟨h',hn⟩,hu,e⟩)
      rw [detector_support hg ht hu',mul_zero]
    · rw [detector_support hf hs hu,mul_zero,zero_mul]
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _∈patterns N f g s t,(4:ℝ)) _ (by simp [mul_comm])
  apply sum_le_sum
  intro n _
  rw [abs_mul,abs_mul]
  have h₁ := mul_le_mul (keep_abs N n) (detector_bound hf hs n) (abs_nonneg _) zero_le_one
  exact (mul_le_mul h₁ (detector_bound hg ht (N-n)) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem witness_expand (N : ℕ) (f g : ℕ → ℤ) (s t : ℤ) :
    coupled N (detector f s) (detector g t) =
    coupled N (weight f) (weight g) + s*coupled N mob (weight g) +
      t*coupled N (weight f) mob + (s:ℝ)*t*coupled N mob mob := by
  simp only [coupled,detector,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro n _
  ring

theorem witness_inequality (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (N : ℕ) :
    |coupled N (weight f) (weight g)| ≤ 4*(#(patterns N f g s t):ℝ) +
      |coupled N mob (weight g)| + |coupled N (weight f) mob| + |coupled N mob mob| := by
  have hb := witness_bound hf hg hs ht N
  have he : coupled N (weight f) (weight g) =
      coupled N (detector f s) (detector g t) - s*coupled N mob (weight g) -
      t*coupled N (weight f) mob - (s:ℝ)*t*coupled N mob mob := by
    rw [witness_expand];ring
  rw [he]
  apply (abs_sub _ _).trans
  simp only [abs_mul, sign_abs hs,sign_abs ht,one_mul]
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul,sign_abs ht,one_mul]
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul,sign_abs hs,one_mul]
  exact add_le_add hb le_rfl

end
end ReflectedPatterns
end
