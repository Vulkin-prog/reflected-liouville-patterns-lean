module

public import ReflectedPatterns.Prefixes

/-! # The exact four-sign identity with a divisibility mask -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem ind_sign {a b : ℤ} (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    (if a=b then (2:ℝ) else 0) = 1+(b:ℝ)*a := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

/-- Exact indicator expansion for two functions and a divisor mask. -/
theorem signed_count (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (X d : ℕ) :
    4*(#(sites X d ∅ ∩ patterns (X+1) f g s t) : ℝ) =
      ((X/d:ℕ):ℝ) + s*(∑ n ∈ Ioc 0 X with d ∣ n, (f n : ℝ)) +
      t*(∑ n ∈ Ioc 0 X with d ∣ n, (g (X+1-n) : ℝ)) +
      (s:ℝ)*t*(∑ n ∈ Ioc 0 X with d ∣ n, (f n:ℝ)*g (X+1-n)) := by
  let A := (Ioc 0 X).filter fun n => d ∣ n
  have h₁ : sites X d ∅ ∩ patterns (X+1) f g s t =
      A.filter fun n => f n=s ∧ g (X+1-n)=t := by
    ext n
    simp only [A,mem_inter,mem_patterns,mem_sites,mem_filter,mem_Ioc]
    simp only [notMem_empty,false_implies,implies_true,and_true]
    grind
  have h₂ : ((X/d:ℕ):ℝ) = ∑ _ ∈ A,(1:ℝ) := by simp [A,Nat.Ioc_filter_dvd_card_eq_div]
  rw [h₁, show 4*(#(A.filter fun n => f n=s ∧ g (X+1-n)=t) : ℝ) =
      ∑ _ ∈ A.filter (fun n => f n=s ∧ g (X+1-n)=t), (4:ℝ) by simp [mul_comm],
    sum_filter,h₂,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have eq : (if f n=s ∧ g (X+1-n)=t then (4:ℝ) else 0) =
      (if f n=s then (2:ℝ) else 0)*(if g (X+1-n)=t then 2 else 0) := by
    split_ifs <;> norm_num <;> tauto
  rw [eq,ind_sign (hf.2.1 n hl) hs,ind_sign (hg.2.1 _ (by omega : 0<X+1-n)) ht]
  ring

theorem unsifted_limit (hm : Marginals) (hr : Reflections) (hd : 0 < d)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) :
    Tendsto (fun X : ℕ => (#(matchAt X d ∅ s t) : ℝ)/X) atTop (𝓝 (1/(4*(d:ℝ)))) := by
  have h := ((((floor_limit hd).add ((first_mean hm hd).const_mul (s:ℝ))).add
    ((reflected_mean hm hd).const_mul (t:ℝ))).add
    ((hr d hd).const_mul ((s:ℝ)*t))).div_const 4
  simp only [mul_zero, add_zero] at h
  rw [show 1/(4*(d:ℝ))=1/(d:ℝ)/4 by ring]
  apply h.congr'
  filter_upwards with X
  have he := signed_count L_signs L_signs hs ht X d
  unfold matchAt
  simp only [←mul_div_assoc,←add_div,←he]
  ring

end
end ReflectedPatterns
end
