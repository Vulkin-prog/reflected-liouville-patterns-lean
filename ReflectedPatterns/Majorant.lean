module

public import ReflectedPatterns.Small

/-! # A uniform majorant for losses in a complete period -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Charge one square and two units per multiple of a marked prime. -/
def charge (p : ℕ) (s : ℤ) : ℝ := 1/(p:ℝ)^2 + (if s=1 then 2/(p:ℝ) else 0)

theorem fibre_count (r k : ℕ) (hq : 0<q) :
    #((range (k*q)).filter (fun n => n%q=r%q)) ≤ k := by
  conv_rhs => rw [←card_range k]
  apply card_le_card_of_injOn (fun n => n/q)
  · intro n hn
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hq).mpr (mem_range.mp (mem_filter.mp hn).1))
  · intro a ha b hb e
    dsimp at e
    have eq := Nat.mod_add_div a q
    rw [(mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm,e,Nat.mod_add_div] at eq
    exact eq.symm

theorem atom_loss (hs : s=1 ∨ s= -1) (r : ℕ) (hp : 0<p) :
    ∑ n∈range (p^2),(1-atom p s r n) ≤ (p:ℝ)^2 * charge p s := by
  have h (n : ℕ) : 1-atom p s r n ≤ (if n%(p^2)=r%(p^2) then (1:ℝ) else 0) +
      (if s=1 then 2 else (0:ℝ)) * (if n%p=r%p then 1 else 0) := by
    unfold atom
    rcases hs with rfl|rfl <;> split_ifs <;> norm_num
    contradiction
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_add_distrib,←mul_sum,sum_boole,sum_boole]
  have h₁ : (#((range (p^2)).filter (fun n => n%(p^2)=r%(p^2))):ℝ) ≤ 1 := by
    exact_mod_cast (show #((range (p^2)).filter (fun n => n%(p^2)=r%(p^2))) ≤ 1 by
      simpa only [one_mul] using fibre_count r 1 (pow_pos hp 2))
  have h₂ : (#((range (p^2)).filter (fun n => n%p=r%p)):ℝ) ≤ p := by
    rw [pow_two]
    exact_mod_cast fibre_count r p hp
  unfold charge
  split_ifs <;> field_simp <;> linarith

theorem combined_loss (hp : 5≤p) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1-(charge p s+charge p t) ≤ cyclicMean (p^2) (both N p s t) := by
  have h (n : ℕ) : 1-both N p s t n ≤ (1-atom p s 0 n)+(1-atom p t N n) := by
    rw [both,ite_eq_right (by omega : p≠2),one_mul]
    nlinarith [(le_abs_self _).trans (atom_abs hs p 0 n),
      (le_abs_self _).trans (atom_abs ht p N n)]
  have h₀ := sum_le_sum (s:=range (p^2)) fun n _ => h n
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_pow,mul_one,
    sum_add_distrib] at h₀
  have he := h₀.trans (add_le_add (atom_loss hs 0 (by omega : 0<p)) (atom_loss ht N (by omega)))
  rw [cyclicMean,Nat.cast_pow,le_div_iff₀ (by positivity : (0:ℝ)<(p:ℝ)^2)]
  linarith

end
end ReflectedPatterns
end
