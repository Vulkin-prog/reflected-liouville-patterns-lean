module

public import ReflectedPatterns.Collisions

/-! # Uniform reciprocal tails and the rounding error -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem tail_mass (ht : Tight F) (he : 0<ε) :
    ∃ Y : ℕ, ∀ f∈F, ∀ X, ∑ p∈tail f X Y,1/(p:ℝ) ≤ ε := by
  obtain ⟨Y,hY⟩ := ht _ he
  refine ⟨Y,fun f hf X => hY f hf _ fun p hp => ?_⟩
  obtain ⟨hp,hy⟩ := mem_filter.mp hp
  exact ⟨(mark_iff.mp hp).1,(mark_iff.mp hp).2.1,hy⟩

theorem marks_split (f : ℕ → ℤ) (X Y : ℕ) :
    marks f X ⊆ marks f Y ∪ tail f X Y := by
  intro p hp
  by_cases h : Y<p
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hp,h⟩))
  · exact mem_union.mpr (Or.inl (mark_iff.mpr ⟨(mark_iff.mp hp).1,(mark_iff.mp hp).2.1,
      le_of_not_gt h⟩))

theorem marks_small (f : ℕ → ℤ) (X : ℕ) : #(marks f X) ≤ X :=
  (card_le_card (filter_subset _ (Ioc 0 X))).trans (by simp)

theorem union_mass (P Q : Finset ℕ) :
    (∑ p∈P ∪ Q,1/(p:ℝ)) ≤ (∑ p∈P,1/(p:ℝ)) + (∑ p∈Q,1/(p:ℝ)) := by
  rw [←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

theorem joint_mass_bound (ht : Tight F) :
    ∃ M : ℝ, ∀ f∈F, ∀ g∈F, ∀ Y, ∑ p∈jointMarks f g Y,1/(p:ℝ) ≤ M := by
  obtain ⟨Y,hY⟩ := tail_mass ht (show (0:ℝ)<1 by norm_num)
  let A := ∑ p ∈ Ioc 0 Y, 1/(p:ℝ)
  have H (f : ℕ → ℤ) (hf : f ∈ F) (X : ℕ) : ∑ p∈marks f X,1/(p:ℝ) ≤ A+1 := by
    apply (sum_le_sum_of_subset_of_nonneg (marks_split f X Y) (fun _ _ _ => by positivity)).trans
    exact (union_mass _ _).trans (add_le_add
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)) (hY f hf X))
  exact ⟨A+1+(A+1),fun _ hf _ hg X =>
    (union_mass _ _).trans (add_le_add (H _ hf X) (H _ hg X))⟩

theorem tail_card (X Y : ℕ) (f : ℕ → ℤ) :
    (#(tail f X Y):ℝ) ≤ X*(∑ p∈tail f X Y,1/(p:ℝ)) := by
  rw [mul_sum]
  apply le_trans (b:=∑ _∈tail f X Y,(1:ℝ)) (by simp)
  apply sum_le_sum
  intro p hp
  obtain ⟨h,_,hl⟩ := mark_iff.mp (mem_filter.mp hp).1
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (Nat.cast_pos.mpr h.pos),one_mul]
  exact_mod_cast hl

/-- Tightness also forces a uniform little-o count of *all* positive primes. -/
theorem negligible_count (ht : Tight F) (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f∈F, (#(marks f X):ℝ) ≤ ε*X := by
  obtain ⟨Y,hY⟩ := tail_mass ht (half_pos he)
  have h₀ := (tendsto_natCast_atTop_atTop.const_div_atTop (Y:ℝ) (α:=ℕ)).eventually_lt_const
    (half_pos he)
  filter_upwards [h₀,eventually_gt_atTop (0:ℕ)] with X hX hx
  intro f hf
  have hs : (#(marks f X):ℝ) ≤ Y+(#(tail f X Y):ℝ) := by
    exact_mod_cast (card_le_card (marks_split f X Y)).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (marks_small _ _) _))
  have h₁ := (tail_card X Y f).trans (mul_le_mul_of_nonneg_left (hY f hf X) (by positivity))
  linarith [(div_lt_iff₀ (Nat.cast_pos.mpr hx)).mp hX]

end
end ReflectedPatterns
end
