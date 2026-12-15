module

public import ReflectedPatterns.Factor
public import ReflectedPatterns.Product

/-! # Uniform approximation by finitely many prime powers -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Positions at which a modulus occurs. -/
def multiples (N d : ℕ) := (Ioc 0 N).filter (fun n => d∣n)

/-- Union of large square and large exceptional prime multiples. -/
def omitted (N Y : ℕ) (f : ℕ → ℤ) :=
  ((N.primesLE.filter (fun p => Y<p)).biUnion (fun p => multiples N (p^2))) ∪
    (tail f N Y).biUnion (multiples N)

theorem union_price (N : ℕ) (P : Finset ℕ) (u : ℕ → ℕ) :
    (#(P.biUnion (fun p => multiples N (u p))):ℝ) ≤ N*(∑ p∈P,1/(u p:ℝ)) := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro p _
  rw [multiples,Nat.Ioc_filter_dvd_card_eq_div,←mul_div_assoc,mul_one]
  exact Nat.cast_div_le

theorem omitted_small (ht : Tight F) (he : 0<ε) :
    ∃ Y : ℕ, 2≤Y ∧ ∀ N, ∀ f∈F,(#(omitted N Y f):ℝ) ≤ ε*N := by
  obtain ⟨x,hx⟩ := square_tail (half_pos he)
  obtain ⟨y,hy⟩ := ht _ (half_pos he)
  let Y := max 2 (max x y)
  refine ⟨Y,le_max_left _ _,fun N f hf => ?_⟩
  have h₁ := union_price N (N.primesLE.filter (fun p => Y<p)) (fun p => p^2)
  simp only [Nat.cast_pow] at h₁
  have h₂ := union_price N (tail f N Y) id
  have h₃ := hx (N.primesLE.filter (fun p => Y<p)) fun p hp =>
    lt_of_le_of_lt ((le_max_left x y).trans (le_max_right _ _)) (mem_filter.mp hp).2
  have h₄ := hy f hf (tail f N Y) (fun p hp => by
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨(mark_iff.mp h).1,(mark_iff.mp h).2.1,by unfold Y at h';omega⟩)
  unfold omitted
  apply (Nat.cast_le.mpr (card_union_le _ _)).trans
  rw [Nat.cast_add]
  apply (add_le_add h₁ h₂).trans
  simp only [id]
  nlinarith [Nat.cast_nonneg (α:=ℝ) N]

theorem exact_outside (hf : Signs f) (hn : n≤N) (h : n∉omitted N Y f) (hy : 2≤Y) :
    weight f n = panel Y.primesLE f 0 n := by
  by_cases hz : n=0
  · subst n
    have hm : 2∈Y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
    rw [weight,mob_zero,zero_mul,panel,prod_eq_zero hm (by simp [atom])]
  have hN : n∈Ioc 0 N := mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz,hn⟩
  apply panel_agrees hf (fun _ hp => (Nat.mem_primesLE.mp hp).2)
  intro p hp hd he
  have hl : p≤N := (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd).trans hn
  have hu : Y<p := lt_of_not_ge fun hh => he (Nat.mem_primesLE.mpr ⟨hh,hp⟩)
  constructor
  · intro hsq
    exact h (mem_union.mpr (Or.inl (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hl,hp⟩,hu⟩,mem_filter.mpr ⟨hN,hsq⟩⟩)))
  · intro he'
    exact h (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨p,mem_filter.mpr
      ⟨mark_iff.mpr ⟨hp,he',hl⟩,hu⟩,mem_filter.mpr ⟨hN,hd⟩⟩)))

end
end ReflectedPatterns
end
