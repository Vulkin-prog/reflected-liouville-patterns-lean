module

public import ReflectedPatterns.Counting

/-! # Consequences for the source theorems -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}
variable {θ β C : ℝ}

/-- The minority product population, expressed directly as the smaller of
the two populations. -/
def minority (N : ℕ) (f : ℕ → ℤ) :=
  min (#(failures N f 1)) (#(failures N f (-1)))

theorem pure_budget (θ : ℝ) : L∈budget θ 0 := by
  refine ⟨L_signs,fun Y => ?_⟩
  have h : marks L Y=∅ := by
    ext p
    rw [mark_iff]
    by_cases hp : p.Prime
    · simp [L_prime hp]
    · simp [hp]
  simp [h]

/-- Theorem 1.2 at its stated exponent, with independent perturbations. -/
theorem robust (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → c*(N:ℝ)^(1-ε) ≤ (#(patterns N f g s t):ℝ) := by
  have hc : 0<margin M/8 := div_pos (exp_pos _) (by norm_num)
  refine ⟨_,hc,?_⟩
  filter_upwards [budget_density hm hp hθ M,eventually_ge_atTop (1:ℕ)] with N hN hn
  intro f hf g hg s t hs ht
  apply le_trans _ (hN f hf g hg s t hs ht)
  apply mul_le_mul_of_nonneg_left _ hc.le
  have h₁ : (1:ℝ)≤N := by exact_mod_cast hn
  simpa using Real.rpow_le_rpow_of_exponent_le h₁ (by linarith : 1-ε≤1)

/-- Theorem 1.1, with a linear rate simultaneously for all four target pairs. -/
theorem liouville_density (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      margin 0/8*N ≤ (#(patterns N L L s t):ℝ) := by
  filter_upwards [budget_density hm hp (show (0:ℝ)<1 by norm_num) 0] with N h
  exact h _ (pure_budget 0) _ (pure_budget 0)

theorem minority_transfer (f : ℕ → ℤ) (N : ℕ) (x : ℝ)
    (h : ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → x ≤ (#(patterns N f f s t):ℝ)) :
    x ≤ (minority N f:ℝ) := by
  rw [minority,Nat.cast_min]
  apply le_min
  · apply (h 1 (-1) (Or.inl rfl) (Or.inr rfl)).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hh,he,he'⟩ := mem_patterns.mp hn
    exact mem_filter.mpr ⟨mem_Ioo.mpr hh,by simp [he,he']⟩
  · apply (h 1 1 (Or.inl rfl) (Or.inl rfl)).trans
    apply Nat.cast_le.mpr
    apply card_le_card
    intro n hn
    obtain ⟨hh,he,he'⟩ := mem_patterns.mp hn
    exact mem_filter.mpr ⟨mem_Ioo.mpr hh,by simp [he,he']⟩

/-- Theorem 1.4 with no exceptional totals after an unspecified initial segment.
In particular the exceptional set at the source threshold is eventually empty. -/
theorem no_exceptions (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) := by
  have hc : 0<margin 0/8 := div_pos (exp_pos _) (by norm_num)
  have hl : Tendsto (fun N : ℕ => (log N)^96) atTop atTop :=
    by
      simpa only [Function.comp_def,Real.rpow_natCast] using
        (tendsto_rpow_atTop (show (0:ℝ)<(↑(96:ℕ):ℝ) by norm_num)).comp
          (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

  filter_upwards [liouville_density hm hp, (hl.const_div_atTop 1).eventually_lt_const hc,
    hl.eventually (eventually_gt_atTop 0)] with N hN h hpos
  have hh : (N:ℝ)/(log N)^96 ≤ margin 0/8*N := by
    simpa only [div_mul_eq_mul_div,one_mul] using mul_le_mul_of_nonneg_right h.le (Nat.cast_nonneg (α:=ℝ) N)
  refine ⟨hh.trans (minority_transfer L N _ hN),fun s t hs ht => ?_⟩
  apply le_trans _ (hh.trans (hN s t hs ht))
  apply div_le_div_of_nonneg_left (by positivity) hpos
  linarith

end
end ReflectedPatterns
end
