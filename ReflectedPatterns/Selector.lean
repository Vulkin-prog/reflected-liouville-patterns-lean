module

public import ReflectedPatterns.Patterns

/-! # One-sided divisibility separates the two perturbations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- The multiplier uses exactly the marked primes not dividing the total. -/
def selector (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P with ¬p ∣ N, p

/-- A bound independent of the total and both functions. -/
def ceilingD (Y : ℕ) := ∏ p ∈ Ioc 0 Y, p

/-- Marked primes of one function through Y. -/
def marks (f : ℕ → ℤ) (Y : ℕ) := (Ioc 0 Y).filter fun p => p.Prime ∧ f p=1

/-- The union of the two sets of small exceptional primes. -/
def jointMarks (f g : ℕ → ℤ) (Y : ℕ) := marks f Y ∪ marks g Y

theorem mark_iff : p ∈ marks f Y ↔ p.Prime ∧ f p=1 ∧ p≤Y := by
  simp only [marks,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2.2⟩,h.1,h.2.1⟩⟩

theorem joint_prime (h : p ∈ jointMarks f g Y) : p.Prime :=
  (mem_union.mp h).elim (fun e => (mark_iff.mp e).1) (fun e => (mark_iff.mp e).1)

theorem joint_bounded (f g : ℕ → ℤ) (Y : ℕ) : jointMarks f g Y ⊆ Ioc 0 Y :=
  union_subset (filter_subset _ _) (filter_subset _ _)

theorem ceilingD_pos (Y : ℕ) : 0 < ceilingD Y :=
  prod_pos fun _ h => (mem_Ioc.mp h).1

theorem selector_bounds (hs : P ⊆ Ioc 0 Y) (N : ℕ) :
    selector N P ∈ Ioc 0 (ceilingD Y) := by
  refine mem_Ioc.mpr ⟨prod_pos (fun _ h => (mem_Ioc.mp (hs (mem_filter.mp h).1)).1),?_⟩
  exact Nat.le_of_dvd (ceilingD_pos _) (prod_dvd_prod_of_subset _ _ _
    ((filter_subset _ _).trans hs))

theorem selector_prime (hp : p.Prime) (hP : ∀ q∈P,q.Prime) (N : ℕ) :
    p ∣ selector N P ↔ p∈P ∧ ¬p ∣ N := by
  unfold selector
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    obtain ⟨hq,hn⟩ := mem_filter.mp hq
    have he : p=q := (Nat.dvd_prime (hP q hq)).mp hpq |>.resolve_left hp.ne_one
    exact he.symm ▸ And.intro hq hn
  · exact fun h => ⟨p,mem_filter.mpr h,dvd_refl _⟩

/-- Once the cofactor is sifted, the reflected argument contains no
marked prime, for every valuation pattern of X+1. -/
theorem separated (hP : ∀ q∈P,q.Prime) (hd : d=selector (X+1) P)
    (hn : n ∈ sites X d P) (hp : p∈P) : ¬p ∣ X+1-n := by
  obtain ⟨hx,hdn,hq⟩ := mem_sites.mp hn
  intro hh
  have he : p ∣ d ↔ ¬ p ∣ X+1 := by
    rw [hd,selector_prime (hP p hp) hP,and_iff_right hp]
  by_cases h : p ∣ X+1
  · have hpn : p ∣ n := by
      simpa [Nat.sub_sub_self (by omega : n≤X+1)] using Nat.dvd_sub h hh
    exact hq p hp (((hP p hp).coprime_iff_not_dvd.mpr
      (fun hpd => he.mp hpd h)).symm.mul_dvd_of_dvd_of_dvd hdn hpn)
  · have hc := Nat.dvd_add (dvd_trans (he.mpr h) hdn) hh
    exact h (by rwa [Nat.add_sub_of_le (by omega : n≤X+1)] at hc)

/-- A prime above the cutoff is automatically coprime to the selector. -/
theorem large_coprime (hp : p.Prime) (hy : Y<p) (f g : ℕ → ℤ) (N : ℕ) :
    p.Coprime (selector N (jointMarks f g Y)) := by
  apply hp.coprime_iff_not_dvd.mpr
  rw [selector_prime hp (fun _ h => joint_prime h)]
  exact fun h => (not_le.mpr hy) (mem_Ioc.mp (joint_bounded _ _ _ h.1)).2

end
end ReflectedPatterns
end
