module

public import ReflectedPatterns.Density
public import ReflectedPatterns.Linear

/-! # The source budget and explicit uniform constants -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}
variable {θ β C : ℝ}

/-- The power budget in nonnegative finite-prefix form. -/
def budget (θ M : ℝ) : Set (ℕ → ℤ) :=
  { f | Signs f ∧ ∀ Y : ℕ, ∑ p∈marks f Y, 1/(p:ℝ)^θ ≤ M }

/-- Exceptional-prime upper counts, with integer endpoints. -/
def counting (β C : ℝ) : Set (ℕ → ℤ) :=
  { f | Signs f ∧ ∀ X : ℕ, 2 ≤ X → (#(marks f X):ℝ) ≤ C*(X:ℝ)^β }

theorem budget_subset (hf : f∈budget θ M) (hP : ∀p∈P,p.Prime ∧ f p=1) :
    ∑ p∈P, 1/(p:ℝ)^θ ≤ M := by
  have hs : P ⊆ marks f (P.sup id) := fun p hp =>
    mark_iff.mpr ⟨(hP p hp).1,(hP p hp).2,Finset.le_sup (f:=id) hp⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans (hf.2 _)

/-- Reciprocal mass needs no change of constant. -/
theorem budget_mass (hθ : θ≤1) (hf : f∈budget θ M) (Y : ℕ) :
    ∑ p∈marks f Y,1/(p:ℝ) ≤ M := by
  apply le_trans _ (hf.2 Y)
  apply sum_le_sum
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast (mark_iff.mp hp).1.pos
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) (by
    simpa using Real.rpow_le_rpow_of_exponent_le h hθ)

theorem budget_tight (hθ : θ<1) (M : ℝ) : Tight (budget θ M) := by
  intro ε he
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (sub_pos.mpr hθ)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (M/ε)))
  refine ⟨max Y 1,fun f hf P hP => ?_⟩
  let A := ((max Y 1:ℕ):ℝ)^(1-θ)
  have hA : 0<A := Real.rpow_pos_of_pos (by positivity) _
  have ha : M/ε ≤ A := hY _ (le_max_left _ _)
  apply le_of_mul_le_mul_right _ hA
  rw [sum_mul]
  apply le_trans _ ((budget_subset hf (P:=P) (fun p h =>
    ⟨(hP p h).1,(hP p h).2.1⟩)).trans ((div_le_iff₀ he).mp ha |>.trans (le_of_eq (mul_comm A ε))))
  apply sum_le_sum
  intro p hp
  have h := (hP p hp).2.2
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr (hP p hp).1.pos
  apply le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h.le) (sub_nonneg.mpr hθ.le))
    (by positivity : (0:ℝ)≤1/(p:ℝ)))
  rw [Real.rpow_sub hp',Real.rpow_one]
  field_simp
  exact le_rfl

/-- The two-function extension of Theorem 1.2 with a linear lower bound. -/
theorem budget_density (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) :=
  explicit_transfer hm hp (fun _ h => h.1) (budget_tight hθ M)
    (fun _ h => budget_mass hθ.le h)

/-- The same extension using instead the fixed-mask inputs. -/
theorem budget_density_masks (hm : Marginals) (hp : Reflections) (hθ : θ<1) (M : ℝ) :
    UniformDensity (budget θ M) :=
  mask_transfer hm hp (fun _ h => h.1) (budget_tight hθ M)

end
end ReflectedPatterns
end
