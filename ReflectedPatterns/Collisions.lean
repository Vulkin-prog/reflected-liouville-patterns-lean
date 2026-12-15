module

public import ReflectedPatterns.Selector

/-! # Bounding the exceptional sites on a fixed progression -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- One residue obstruction along d-divisible sites. -/
def hit (X d r p : ℕ) := (Ioc 0 X).filter fun n => d ∣ n ∧ n%p = r%p

/-- Positive primes beyond the initial panel through the terminal argument. -/
def tail (f : ℕ → ℤ) (X Y : ℕ) := (marks f X).filter (fun p => Y<p)

/-- All tail obstructions at either endpoint, with r=0 or r=X+1. -/
def lost (f : ℕ → ℤ) (X Y d r : ℕ) := (tail f X Y).biUnion (hit X d r)

theorem hit_mod {i j : ℕ} (h : p.Coprime d) (hi : i∈hit X d r p)
    (hj : j∈hit X d r p) (hl : i ≤ j) : i ≡ j [MOD d*p] := by
  obtain ⟨_,hdi,hpi⟩ := mem_filter.mp hi
  obtain ⟨_,hdj,hpj⟩ := mem_filter.mp hj
  exact (Nat.modEq_iff_dvd' hl).mpr (h.symm.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hdj hdi)
    ((Nat.modEq_iff_dvd' hl).mp (hpi.trans hpj.symm)))

theorem hit_count (h : p.Coprime d) (X r : ℕ) :
    #(hit X d r p) ≤ X/(d*p) + 1 := by
  rw [←card_range (X/(d*p)+1)]
  apply card_le_card_of_injOn (fun i => i/(d*p))
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Ioc.mp (mem_filter.mp hi).1).2))
  intro i hi j hj he
  dsimp at he
  have hm : i%(d*p)=j%(d*p) := (le_total i j).elim
    (fun hl => hit_mod h hi hj hl) (fun hl => (hit_mod h hj hi hl).symm)
  have eq := Nat.mod_add_div i (d*p)
  rw [hm,he, Nat.mod_add_div] at eq
  exact eq.symm

/-- Each prime costs at most a reciprocal fraction plus one rounding site. -/
theorem lost_bound (h : ∀ p∈tail f X Y,p.Coprime d) (r : ℕ) :
    (#(lost f X Y d r):ℝ) ≤ X/(d:ℝ)*(∑ p∈tail f X Y,1/(p:ℝ)) + #(tail f X Y) := by
  apply le_trans (Nat.cast_le.mpr (card_biUnion_le (s:=tail f X Y) (t:=hit X d r)))
  rw [Nat.cast_sum,mul_sum,show (#(tail f X Y):ℝ) = ∑ _∈tail f X Y,(1:ℝ) by simp,←sum_add_distrib]
  apply sum_le_sum
  intro p hp
  apply (Nat.cast_le.mpr (hit_count (h p hp) X r)).trans
  rw [Nat.cast_add,Nat.cast_one]
  apply add_le_add _ le_rfl
  apply Nat.cast_div_le.trans
  rw [Nat.cast_mul,←div_div,one_div,div_eq_mul_inv _ (p:ℝ)]

end
end ReflectedPatterns
end
