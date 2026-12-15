module

public import ReflectedPatterns.Moebius

/-! # Short-interval error for bounded periodic tests and their CRT products -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem mean_mul {u v : ℕ → ℝ} (hm : 0<m) (hn : 0<n) (hc : m.Coprime n)
    (hu : Cyclic m u) (hv : Cyclic n v) :
    cyclicMean (m*n) (fun a => u a * v a) = cyclicMean m u * cyclicMean n v := by
  unfold cyclicMean
  rw [Nat.cast_mul,div_mul_div_comm, sum_mul_sum,←sum_product']
  congr 1
  apply sum_bij (fun a _ => (a%m,a%n))
  · intro a _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt a hm),mem_range.mpr (Nat.mod_lt a hn)⟩
  · intro a ha b hb he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj he)).eq_of_lt_of_lt
      (mem_range.mp ha) (mem_range.mp hb)
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    let y := Nat.chineseRemainder hc a b
    refine ⟨y.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hc a b hm.ne' hn.ne'),?_⟩
    exact Prod.ext ((show y.val%m=a%m from y.property.1).trans (Nat.mod_eq_of_lt (mem_range.mp ha)))
      ((show y.val%n=b%n from y.property.2).trans (Nat.mod_eq_of_lt (mem_range.mp hb)))
  · intro a _
    exact congrArg₂ (· * ·) (hu _ _ (Nat.mod_modEq a m)).symm (hv _ _ (Nat.mod_modEq a n)).symm

theorem cycles_repeat {u : ℕ → ℝ} (hu : Cyclic m u) (k r : ℕ) :
    ∑ a∈range (k*m+r),u a = k * (∑ a∈range m,u a) + ∑ a∈range r,u a := by
  have h (x : ℕ) : ∑ a∈range (m+x),u a = (∑ a∈range m,u a)+ ∑ a∈range x,u a := by
    rw [sum_range_add]
    exact congrArg _ (sum_congr rfl (fun a _ => hu _ _ (by simp [Nat.ModEq])))
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,add_comm (k*m),add_assoc,h,ih,Nat.cast_succ]; ring

theorem sum_unit {u : ℕ → ℝ} (hu : ∀ x,|u x|≤1) (N : ℕ) :
    |∑ a∈range N,u a| ≤ N :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) fun a _ => hu a).trans (by simp))

/-- The error is uniform over every bounded test sharing the period. -/
theorem cycles_error {u : ℕ → ℝ} (hm : 0<m) (hu : Cyclic m u) (hb : ∀ x,|u x|≤1)
    (N : ℕ) : |(∑ x∈range N,u x)-N*cyclicMean m u| ≤ 2*m := by
  let k := N/m
  let r := N%m
  have he : k*m+r=N := Nat.div_add_mod' _ _
  have hl : (k:ℝ)*m+r=N := by exact_mod_cast he
  have hr : (r:ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt N hm).le
  have h : |cyclicMean m u|≤1 := by
    rw [cyclicMean,abs_div,Nat.abs_cast,div_le_one (by positivity : (0:ℝ)<m)]
    exact sum_unit hb _
  have h₁ : ∑ x∈range N,u x = k * (∑ x∈range m,u x) + ∑ x∈range r,u x := by
    conv_lhs => rw [←he]
    exact cycles_repeat hu _ _
  rw [h₁,←hl,add_mul, mul_assoc, show (m:ℝ)*cyclicMean m u = ∑ x∈range m,u x by
    rw [cyclicMean,mul_div_cancel₀ _ (by positivity : (m:ℝ)≠0)],add_sub_add_left_eq_sub]
  apply (abs_sub _ _).trans
  rw [abs_mul,Nat.abs_cast]
  nlinarith [sum_unit hb r, Nat.cast_nonneg (α:=ℝ) r]

end
end ReflectedPatterns
end
