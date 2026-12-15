module

public import ReflectedPatterns.Budget

/-! # Dyadic summation for the counting formulation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}
variable {θ β C : ℝ}

theorem dyadic_charge (hf : f∈counting β C) (ht : 0<θ) (Y j : ℕ) :
    ∑ p∈marks f Y with Nat.log 2 p=j, 1/(p:ℝ)^θ ≤
      C*2^β*((2:ℝ)^β/2^θ)^j := by
  let S := (marks f Y).filter (fun p => Nat.log 2 p=j)
  have hs : S ⊆ marks f (2^(j+1)) := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hp,hp',_⟩ := mark_iff.mp hp
    exact mark_iff.mpr ⟨hp,hp',he ▸ (Nat.lt_pow_succ_log_self (by decide : 1<2) p).le⟩
  have hh : (#S:ℝ) ≤ C*((2:ℝ)^(j+1))^β := by
    have h₁ := hf.2 (2^(j+1)) (by rw [pow_succ];have : 0<(2:ℕ)^j := (by positivity);omega)
    push_cast at h₁
    exact (Nat.cast_le.mpr (card_le_card hs)).trans h₁
  apply le_trans (b:=∑ _∈S,1/((2:ℝ)^j)^θ)
  · apply sum_le_sum
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    apply one_div_le_one_div_of_le (by positivity)
    apply Real.rpow_le_rpow (by positivity) _ ht.le
    rw [←he]
    exact_mod_cast Nat.pow_log_le_self 2 (mark_iff.mp hp).1.ne_zero
  rw [sum_const,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ)≤1/((2:ℝ)^j)^θ)).trans
  apply le_of_eq
  have rp (k : ℕ) (z : ℝ) : ((2:ℝ)^k)^z = ((2:ℝ)^z)^k := by
    rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num : (0:ℝ)≤2),
      Real.rpow_natCast]
  rw [rp,rp,pow_succ,div_pow]
  ring

/-- A finite-prefix power budget from the counting estimate for every θ
strictly between β and one. The geometric constant replaces partial summation. -/
theorem counting_budget (hb : β<θ) (ht : 0<θ) (hc : 0≤C) :
    counting β C ⊆ budget θ (C*2^β*(1-((2:ℝ)^β/2^θ))⁻¹) := by
  intro f hf
  refine ⟨hf.1,fun Y => ?_⟩
  let R := (2:ℝ)^β/2^θ
  have h₁ : 0≤R := by unfold R;positivity
  have h₂ : R<1 := (div_lt_one (by positivity : (0:ℝ)<2^θ)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hb)
  let I := (marks f Y).image (Nat.log 2)
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log 2) (t:=I)
    (fun i (h : i ∈ marks f Y) => mem_image_of_mem _ h)]
  apply (sum_le_sum (fun j _ => dyadic_charge hf ht Y j)).trans
  rw [←mul_sum,←tsum_geometric_of_lt_one h₁ h₂]
  exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one h₁ h₂).sum_le_tsum I
    (fun _ _ => by positivity)) (by positivity)

/-- Linear density under the counting formulation of Corollary 1.3. -/
theorem counting_density (hm : MobAP) (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) := by
  let θ := (β+1)/2
  have hh := counting_budget (show β<θ by unfold θ;linarith)
    (show 0<θ by unfold θ;linarith) hc
  apply moebius_transfer (F:=counting β C) hm hp (fun _ h => h.1)
  intro ε he
  obtain ⟨Y,hY⟩ := budget_tight (show θ<1 by unfold θ;linarith)
    (C*2^β*(1-((2:ℝ)^β/2^θ))⁻¹) ε he
  exact ⟨Y,fun _ h => hY _ (hh h)⟩

end
end ReflectedPatterns
end
