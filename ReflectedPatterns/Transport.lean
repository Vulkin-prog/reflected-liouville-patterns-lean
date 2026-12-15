module

public import ReflectedPatterns.Collisions

/-! # A finite comparison for two independent exceptional sets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem left_clean (hf : Signs f) (hn : n∈sites X d (jointMarks f g Y))
    (hl : n∉lost f X Y d 0) (he : n=d*m) : f m=L m := by
  obtain ⟨hx,hd,hq⟩ := mem_sites.mp hn
  apply clean_value hf
  intro p hpr hdv hpos
  have hpn : p∣n := he ▸ dvd_mul_of_dvd_right hdv _
  by_cases hpy : p ≤ Y
  · have he' : p ∈ jointMarks f g Y :=
      mem_union.mpr (Or.inl (mark_iff.mpr ⟨hpr,hpos,hpy⟩))
    exact hq p he' (he ▸ Nat.mul_dvd_mul_left _ hdv)
  · apply hl
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mark_iff.mpr ⟨hpr,hpos,
      (Nat.le_of_dvd hx.1 hpn).trans hx.2⟩,by omega⟩,mem_filter.mpr
      ⟨mem_Ioc.mpr hx,hd,Nat.modEq_zero_iff_dvd.mpr hpn⟩⟩

theorem right_clean (hg : Signs g) (hd : d=selector (X+1) (jointMarks f g Y))
    (hn : n∈sites X d (jointMarks f g Y)) (hl : n∉lost g X Y d (X+1)) :
    g (X+1-n)=L (X+1-n) := by
  obtain ⟨hx,hdn,_⟩ := mem_sites.mp hn
  apply clean_value hg
  intro p hpr hdv hpos
  by_cases hpy : p ≤ Y
  · exact separated (fun _ h => joint_prime h) hd hn
      (mem_union.mpr (Or.inr (mark_iff.mpr ⟨hpr,hpos,hpy⟩))) hdv
  apply hl
  have hle := Nat.le_of_dvd (by omega : 0<X+1-n) hdv
  exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mark_iff.mpr ⟨hpr,hpos,by omega⟩,by omega⟩,
    mem_filter.mpr ⟨mem_Ioc.mpr hx,hdn,(Nat.modEq_iff_dvd' (by omega : n≤X+1)).mpr hdv⟩⟩

/-- Target in the unperturbed left coordinate. -/
def adjusted (f : ℕ → ℤ) (d : ℕ) (s : ℤ) := L d * (f d * s)

theorem adjusted_sign (hf : Signs f) (hd : 0<d) (hs : s=1 ∨ s= -1) :
    adjusted f d s=1 ∨ adjusted f d s= -1 := by
  unfold adjusted
  rcases hf.2.1 d hd with h|h <;> rcases L_signs.2.1 d hd with h'|h' <;>
    rcases hs with rfl|rfl <;> simp [h,h']

/-- Finite inclusion, before any density estimates. -/
theorem surgery_cover (hf : Signs f) (hg : Signs g)
    (hd : d=selector (X+1) (jointMarks f g Y)) (s t : ℤ) :
    matchAt X d (jointMarks f g Y) (adjusted f d s) t ⊆ patterns (X+1) f g s t ∪
      (lost f X Y d 0 ∪ lost g X Y d (X+1)) := by
  have hd' : 0<d := hd.symm ▸ (mem_Ioc.mp
    (selector_bounds (joint_bounded f g Y) (X+1))).1
  intro n hn
  obtain ⟨hs,h⟩ := mem_inter.mp hn
  obtain ⟨hx,h₁,h₂⟩ := mem_patterns.mp h
  apply mem_union.mpr
  by_cases hl : n ∈ lost f X Y d 0 ∪ lost g X Y d (X+1)
  · exact Or.inr hl
  rw [mem_union,not_or] at hl
  refine Or.inl (mem_patterns.mpr ⟨hx,?_,(right_clean hg hd hs hl.2).trans h₂⟩)
  obtain ⟨m,hm⟩ := (mem_sites.mp hs).2.1
  rw [hm,L_signs.2.2,adjusted] at h₁
  have h₃ := mul_left_cancel₀ (sign_ne L_signs hd') h₁
  rw [hm,hf.2.2,left_clean hf hs hl.1 hm,h₃]
  rcases hf.2.1 d hd' with he|he <;> simp [he]

theorem finite_surgery (hf : Signs f) (hg : Signs g)
    (hd : d=selector (X+1) (jointMarks f g Y)) (s t : ℤ) :
    (#(matchAt X d (jointMarks f g Y) (adjusted f d s) t):ℝ) ≤
      #(patterns (X+1) f g s t) + ((#(lost f X Y d 0):ℝ) + #(lost g X Y d (X+1))) := by
  exact_mod_cast (card_le_card (surgery_cover hf hg hd s t)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))

end
end ReflectedPatterns
end
