module

public import ReflectedPatterns.Survival
public import ReflectedPatterns.Transport
public import ReflectedPatterns.Tightness

/-! # Uniform linear density by the fixed-mask route -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem losses_small (ht : Tight F) (hδ : 0<δ) (hD : 0<D) :
    ∀ᶠ X : ℕ in atTop, ∀ f∈F, ∀ d∈Ioc 0 D, ∀ Y : ℕ, (#(tail f X Y):ℝ) ≤ δ*(X/d:ℝ) := by
  have hD' := Nat.cast_pos (α:=ℝ) |>.mpr hD
  filter_upwards [negligible_count ht (div_pos hδ hD')] with X hX
  intro f hf d hd Y
  apply (Nat.cast_le.mpr (card_le_card (show tail f X Y ⊆ marks f X from
    filter_subset _ _))).trans
  apply (hX f hf).trans
  rw [div_mul_eq_mul_div,←mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr (mem_Ioc.mp hd).1)
    (Nat.cast_le.mpr (mem_Ioc.mp hd).2)

/-- After the cutoff is fixed the multiplier ranges over a finite set. -/
theorem mask_transfer (hm : Marginals) (hr : Reflections) (hf : ∀ f∈F,Signs f)
    (ht : Tight F) : UniformDensity F := by
  obtain ⟨M,hM⟩ := joint_mass_bound ht
  let δ := exp (-2*M)/64
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨Y,hY⟩ := tail_mass ht hδ
  let D := ceilingD Y
  have hd : 0<D := ceilingD_pos _
  refine ⟨δ/D,by positivity,?_⟩
  have hh : ∀ᶠ X : ℕ in atTop, ∀ f∈F, ∀ g∈F, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      δ/D*(X+1:ℝ) ≤ (#(patterns (X+1) f g s t):ℝ) := by
    filter_upwards [uniform_masks hm hr D Y M,losses_small ht hδ hd,
      eventually_gt_atTop (0:ℕ)] with X hX hL hpos
    intro f h g h' s t hs ht'
    let P := jointMarks f g Y
    let d := selector (X+1) P
    have hd' : d ∈ Ioc 0 D := selector_bounds (joint_bounded f g Y) _
    have hd0 := (mem_Ioc.mp hd').1
    have hh (u : ℕ → ℤ) (hu : u∈F) (r : ℕ) :
        (#(lost u X Y d r):ℝ) ≤ 2*δ*(X/d:ℝ) := by
      have hc (p : ℕ) (hp : p∈tail u X Y) : p.Coprime d := by
        obtain ⟨hp,hy⟩ := mem_filter.mp hp
        exact large_coprime (mark_iff.mp hp).1 hy _ _ _
      have e := (lost_bound hc r).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hY u hu X) (by positivity : 0≤X/(d:ℝ)))
        (hL u hu d hd' Y))
      linarith
    have hb := hX d hd' P (mem_powerset.mpr (joint_bounded _ _ _)) (fun _ h => joint_prime h)
      (hM f h g h' Y) _ _ (adjusted_sign (hf f h) hd0 hs) ht'
    have ha := finite_surgery (hf f h) (hf g h') (show d=selector (X+1) P from rfl) s t
    have hz : δ/D*(X+1:ℝ) ≤ 2*δ*(X/d:ℝ) := by
      have hle : (X:ℝ)/D ≤ (X:ℝ)/d := div_le_div_of_nonneg_left (by positivity)
        (by positivity) (Nat.cast_le.mpr (mem_Ioc.mp hd').2)
      apply le_trans _ (mul_le_mul_of_nonneg_left hle (by positivity : 0≤2*δ))
      have h₁ : (1:ℝ)≤X := by exact_mod_cast hpos
      field_simp
      linarith
    apply hz.trans
    rw [show exp (-2*M)/8=8*δ by unfold δ;ring] at hb
    linarith [hh f h 0,hh g h' (X+1),mul_nonneg hδ.le (by positivity : 0≤X/(d:ℝ))]
  obtain ⟨x,hx⟩ := eventually_atTop.mp hh
  refine eventually_atTop.mpr ⟨x+1,fun N hN => ?_⟩
  cases N with
  | zero => omega
  | succ N =>
    simp only [Nat.cast_succ]
    exact hx _ (by omega)

end
end ReflectedPatterns
end
