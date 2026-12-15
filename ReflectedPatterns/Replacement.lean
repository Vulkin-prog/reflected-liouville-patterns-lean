module

public import ReflectedPatterns.Witness

/-! # Replacing either variable under the parity mask -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem replace_cost {u v : ℕ → ℝ} {A : Finset ℕ} (hu : ∀x,|u x|≤1)
    (hv : ∀x,|v x|≤1) (he : ∀x<N,x∉A → u x=v x) :
    |(∑ n∈range N,u n) - ∑ n∈range N,v n| ≤ 2*(#A:ℝ) := by
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ n∈range N,if n∈A then (2:ℝ) else 0)
  · apply sum_le_sum
    intro n hn
    split
    · exact (abs_sub _ _).trans (by linarith [hu n,hv n])
    · rename_i ha
      rw [he n (mem_range.mp hn) ha, sub_self,abs_zero]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hs : (range N).filter (fun n => n∈A) ⊆ A := fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by norm_num)

theorem replace_left (hf : Signs f) (hy : 2≤Y) {v : ℕ → ℝ} (hv : ∀x,|v x|≤1)
    (N : ℕ) :
    |coupled N (weight f) v - coupled N (panel Y.primesLE f 0) v| ≤
      2*(#(omitted N Y f):ℝ) := by
  apply replace_cost
  · exact fun n => mul_abs (mul_abs (keep_abs N n) (weight_abs hf n)) (hv _)
  · exact fun n => mul_abs (mul_abs (keep_abs N n)
      (panel_abs hf (fun _ h => (Nat.mem_primesLE.mp h).2) 0 n)) (hv _)
  intro n hn h
  rw [exact_outside hf hn.le h hy]

theorem replace_right (hg : Signs g) (hy : 2≤Y) {u : ℕ → ℝ} (hu : ∀x,|u x|≤1)
    (N : ℕ) :
    |coupled N u (weight g) - coupled N u (panel Y.primesLE g 0)| ≤
      2*(#(omitted N Y g):ℝ) := by
  let A := (omitted N Y g).image (fun n => N-n)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show #A ≤ #(omitted N Y g) from card_image_le)) (by norm_num : (0:ℝ)≤2))
  apply replace_cost
  · exact fun n => mul_abs (mul_abs (keep_abs N n) (hu n)) (weight_abs hg _)
  · exact fun n => mul_abs (mul_abs (keep_abs N n) (hu n))
      (panel_abs hg (fun _ h => (Nat.mem_primesLE.mp h).2) 0 _)
  intro n hn h
  have h' : N-n∉omitted N Y g := fun e => h (mem_image.mpr ⟨N-n,e,Nat.sub_sub_self hn.le⟩)
  rw [exact_outside hg (Nat.sub_le N n) h' hy]

theorem main_component (hf : Signs f) (hg : Signs g) (hy : 2≤Y)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M*N ≤ |coupled N (weight f) (weight g)| +
      2*(#(omitted N Y f):ℝ) + 2*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE := by
  have hP : ∀p∈Y.primesLE,p.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  have h₃ : 2∈Y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
  have h₄ : coupled N (panel Y.primesLE f 0) (panel Y.primesLE g 0) =
      ∑ n∈range N,keep N n * panel Y.primesLE f 0 n * panel Y.primesLE g N n := by
    apply sum_congr rfl
    intro n hn
    rw [panel_mirror (mem_range.mp hn).le]
  have he := blocks_error hf hg hP h₃ N
  rw [←h₄] at he
  have ha := replace_left hf hy (weight_abs hg) N
  have hb := replace_right hg hy (panel_abs hf hP 0) N
  have hc := mul_le_mul_of_nonneg_left (product_lower hf hg h₁ h₂ N) (Nat.cast_nonneg (α:=ℝ) N)
  conv_rhs at hc => rw [←Nat.abs_cast (R:=ℝ) N,←abs_mul]
  rw [abs_le] at he ha hb
  rw [le_abs] at hc
  rcases hc with h|h <;>
    linarith [le_abs_self (coupled N (weight f) (weight g)),
      neg_le_abs (coupled N (weight f) (weight g))]

end
end ReflectedPatterns
end
