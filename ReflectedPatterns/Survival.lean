module

public import ReflectedPatterns.Sift

/-! # Uniform lower bounds on all fixed finite masks -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- A bound involving only the reciprocal mass of the excluded primes. -/
theorem survival_bound (hP : ∀ p∈P,p.Prime) (hM : ∑ p ∈ P, 1/(p:ℝ) ≤ M) :
    exp (-2*M) ≤ survival P := by
  apply le_trans (b:=exp (∑ p∈P,-2*(1/(p:ℝ))))
  · rw [←mul_sum,exp_le_exp]
    linarith
  rw [Real.exp_sum]
  unfold survival
  apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
  intro p hp
  have h : (2:ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have h' : (0:ℝ) < p := by linarith
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _),mul_comm (1-_)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (add_one_le_exp _)
    (sub_nonneg.mpr ((div_le_one h').mpr (by linarith)) : (0:ℝ)≤1-1/(p:ℝ)))
  field_simp
  linarith

theorem mask_supply (hm : Marginals) (hr : Reflections) (hd : 0 < d)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hP : ∀ p∈P,p.Prime)
    (hM : ∑ p∈P, 1/(p:ℝ) ≤ M) :
    ∀ᶠ X : ℕ in atTop, exp (-2*M)/8*(X/d:ℝ) ≤ (#(matchAt X d P s t):ℝ) := by
  have h : exp (-2*M)/(8*d) < survival P/(4*d) := by
    have hp := exp_pos (-2*M)
    have hl := survival_bound hP hM
    rw [neg_mul] at hp hl
    field_simp
    linarith
  filter_upwards [(sift_limit hm hr hd hs ht hP).eventually_const_lt h,
    eventually_gt_atTop (0:ℕ)] with X hx hx'
  apply le_trans _ ((lt_div_iff₀ (Nat.cast_pos.mpr hx')).mp hx).le
  exact le_of_eq (by ring)

theorem uniform_masks (hm : Marginals) (hr : Reflections) (D Y : ℕ) (M : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ d∈Ioc 0 D, ∀ P∈(Ioc 0 Y).powerset,
      (∀ p∈P,p.Prime) → (∑ p∈P, 1/(p:ℝ)) ≤ M → ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      exp (-2*M)/8*(X/d:ℝ) ≤ (#(matchAt X d P s t):ℝ) := by
  refine (eventually_all_finset _).mpr fun d hd => (eventually_all_finset _).mpr fun P _ => ?_
  by_cases hP : ∀ p∈P,p.Prime
  · by_cases h : ∑ p∈P, 1/(p:ℝ) ≤ M
    · have H := fun s t hs ht => mask_supply (s:=s) (t:=t) hm hr (mem_Ioc.mp hd).1 hs ht hP h
      filter_upwards [H 1 1 (Or.inl rfl) (Or.inl rfl), H 1 (-1) (Or.inl rfl) (Or.inr rfl),
        H (-1) 1 (Or.inr rfl) (Or.inl rfl), H (-1) (-1) (Or.inr rfl) (Or.inr rfl)]
        with X h₁ h₂ h₃ h₄
      rintro _ _ s t (rfl|rfl) (rfl|rfl) <;> assumption
    · exact Eventually.of_forall fun _ _ hh => (h hh).elim
  · exact Eventually.of_forall fun _ hh => (hP hh).elim

end
end ReflectedPatterns
end
