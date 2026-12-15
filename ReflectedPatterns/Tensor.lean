module

public import ReflectedPatterns.Cycles

/-! # Product formula for the squarefree weights -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem keep_period (N : ℕ) : Cyclic 2 (keep N) := by
  intro n m he
  simp only [keep,show n%2=m%2 from he]

theorem both_period (N p : ℕ) (s t : ℤ) : Cyclic (p^2) (both N p s t) := by
  intro n m he
  unfold both
  rw [atom_period p _ _ n m he, atom_period p _ _ n m he]
  by_cases h : p=2
  · subst p
    rw [keep_period N n m (he.of_dvd (by decide : 2 ∣ 2^2))]
  · simp [h]

theorem blocks_period (N : ℕ) (P : Finset ℕ) (f g : ℕ → ℤ) :
    Cyclic (spanP P) (fun n => ∏ p ∈ P,both N p (f p) (g p) n) := by
  intro n m he
  exact prod_congr rfl fun p h => both_period N p _ _ n m
    (he.of_dvd (dvd_prod_of_mem (fun p : ℕ => p^2) h))

theorem blocks_mean (hp : ∀p∈P,p.Prime) (N : ℕ) (f g : ℕ → ℤ) :
    cyclicMean (spanP P) (fun n => ∏ p ∈ P,both N p (f p) (g p) n) =
      ∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)) := by
  induction P using Finset.induction_on with
  | empty => simp [cyclicMean,spanP]
  | @insert p P h ih =>
    have h₁ := hp p (mem_insert_self _ _)
    have h₂ : ∀ q∈P,q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
    have hc : (p^2).Coprime (spanP P) :=
      Nat.Coprime.prod_right fun q hq =>
      ((Nat.coprime_primes h₁ (h₂ q hq)).mpr (fun he => h (he.symm ▸ hq))).pow_right _ |>.pow_left _
    have he : spanP (insert p P) = p^2 * spanP P := prod_insert h
    simp only [he,prod_insert h]
    rw [mean_mul (pow_pos h₁.pos _) (span_pos h₂) hc (both_period _ _ _ _) (blocks_period _ _ _ _),
        ih h₂]

theorem blocks_eq (h₂ : 2∈P) (N n : ℕ) (f g : ℕ → ℤ) :
    ∏ p ∈ P,both N p (f p) (g p) n = keep N n * panel P f 0 n * panel P g N n := by
  simp only [both,prod_mul_distrib,panel]
  rw [prod_ite_eq' _ 2,ite_eq_left h₂]

theorem blocks_error (hf : Signs f) (hg : Signs g) (hp : ∀p∈P,p.Prime) (h₂ : 2∈P)
    (N : ℕ) :
    |(∑ n∈range N,keep N n * panel P f 0 n * panel P g N n) -
      N*(∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)))| ≤ 2*spanP P := by
  have hb (x : ℕ) : |∏ p ∈ P,both N p (f p) (g p) x|≤1 := by
    rw [blocks_eq h₂]
    exact mul_abs (mul_abs (keep_abs _ _) (panel_abs hf hp _ _)) (panel_abs hg hp _ _)
  have he := cycles_error (span_pos hp) (blocks_period N P f g) hb N
  simp_rw [blocks_mean hp,blocks_eq h₂] at he
  exact he

end
end ReflectedPatterns
end
