module

public import ReflectedPatterns.Patterns

/-! # Moving residue classes and fixed masks -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem floor_limit (hd : 0 < d) :
    Tendsto (fun X : ℕ => ((X/d:ℕ):ℝ)/X) atTop (𝓝 (1/(d:ℝ))) := by
  have hl : Tendsto (fun X : ℕ => 1/(d:ℝ) - 1/(X:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa using (tendsto_const_nhds (x:=1/(d:ℝ))).sub
      (tendsto_natCast_atTop_atTop.const_div_atTop (1:ℝ) (α:=ℕ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    have hh : (X:ℝ) < d * (((X/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ X hd
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with X hx
    have hh : (d:ℝ) * ((X/d:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
    field_simp
    linarith

theorem reflect_sum (X d : ℕ) (u : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 X with d ∣ n, u (X+1-n)) =
    ∑ n ∈ Ioc 0 X with n%d=(X+1)%d, u n := by
  apply sum_nbij' (fun n => X+1-n) (fun n => X+1-n)
  · intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    replace h := mem_Ioc.mp h
    refine mem_filter.mpr ⟨mem_Ioc.mpr (by omega),?_⟩
    exact (Nat.modEq_iff_dvd' (Nat.sub_le (X+1) n)).mpr
      (by rw [Nat.sub_sub_self (by omega : n≤X+1)];exact h')
  · intro n hn
    obtain ⟨h,h'⟩ := mem_filter.mp hn
    replace h := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
      (Nat.modEq_iff_dvd' (by omega : n≤X+1)).mp h'⟩
  · intro n hn
    have := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  · intro n hn
    have := mem_Ioc.mp (mem_filter.mp hn).1
    omega
  · exact fun _ _ => rfl

/-- Only finitely many residues occur for a fixed step. -/
theorem reflected_mean (h : Marginals) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L (X+1-n) : ℝ))/X)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : ∀ᶠ X : ℕ in atTop, ∀ r ∈ range d,
      dist ((∑ n ∈ Ioc 0 X with n%d=r, (L n:ℝ))/X) 0 < ε :=
    (eventually_all_finset _).mpr fun r hr =>
      Metric.tendsto_nhds.mp (h d hd r (mem_range.mp hr)) _ hε
  filter_upwards [hc] with X hx
  rw [reflect_sum X d (fun n => (L n:ℝ))]
  exact hx _ (mem_range.mpr (Nat.mod_lt _ hd))

theorem first_mean (h : Marginals) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L n : ℝ))/X)
      atTop (𝓝 0) := by
  simpa only [Nat.dvd_iff_mod_eq_zero] using h d hd 0 hd

end
end ReflectedPatterns
end
