module

public import ReflectedPatterns.Reduction
public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! # Exact obstruction to an endpoint estimate -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section


variable {p q n : ℕ} [Fact p.Prime]

/-- Residue primes strictly below the modulus. -/
def residues (p : ℕ) [Fact p.Prime] :=
  (Ioo 0 p).filter fun (q : ℕ) => q.Prime ∧ legendreSym p q = 1

/-- Prescribe the positive prime values by a finite set. -/
def switch (S : Finset ℕ) (n : ℕ) : ℤ :=
  if n=0 then 0 else (n.primeFactorsList.map (fun q => if q∈S then (1:ℤ) else -1)).prod

theorem switch_signs (S : Finset ℕ) : Signs (switch S) := by
  refine ⟨by simp [switch], ?_, ?_⟩
  · intro n hn
    simp only [switch,ite_eq_right hn.ne']
    induction n.primeFactorsList with
    | nil => simp
    | cons a as ih =>
      rw [List.map_cons,List.prod_cons]
      split <;> rcases ih with h|h <;> simp [h]
  · intro a b
    by_cases ha : a=0
    · simp [ha,switch]
    by_cases hb : b=0
    · simp [hb,switch]
    simp only [switch,ite_eq_right ha,ite_eq_right hb,ite_eq_right (mul_ne_zero ha hb)]
    rw [((Nat.perm_primeFactorsList_mul ha hb).map _).prod_eq,List.map_append,List.prod_append]

theorem switch_prime (S : Finset ℕ) (hq : q.Prime) :
    switch S q = if q∈S then 1 else -1 := by
  simp [switch,hq.ne_zero,Nat.primeFactorsList_prime hq]

/-- The prescription extends the quadratic character on the entire open interval. -/
theorem switch_lt (hn : 0<n) (h : n<p) :
    switch (residues p) n = legendreSym p n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n=1
    · simp [h1,switch,legendreSym.at_one]
    have hq := Nat.minFac_prime h1
    have hd := Nat.minFac_dvd n
    have hl := Nat.le_of_dvd hn hd
    have hq' := hl.trans_lt h
    have hχ : switch (residues p) n.minFac = legendreSym p n.minFac := by
      rw [switch_prime _ hq]
      have hz : ((n.minFac:ℤ):ZMod p) ≠ 0 := by
        rw [Int.cast_natCast,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hq.pos hq'
      rcases legendreSym.eq_one_or_neg_one p hz with e|e <;>
        simp [residues,hq.pos,hq',hq,e]
    have hr := Nat.div_lt_self hn hq.one_lt
    have he := ih _ hr (Nat.div_pos hl hq.pos) (hr.trans h)
    conv_lhs => rw [←Nat.mul_div_cancel' hd,(switch_signs _).2.2,hχ,he]
    rw [←legendreSym.mul,←Nat.cast_mul,Nat.mul_div_cancel' hd]

/-- One of two patterns with left sign plus is absent, already at the modulus. -/
theorem switch_misses (p : ℕ) [Fact p.Prime] :
    ∃ t : ℤ, (t=1 ∨ t= -1) ∧ patterns p (switch (residues p)) (switch (residues p)) 1 t = ∅ := by
  have hs := legendreSym.eq_one_or_neg_one p (a:= -1) (by simp)
  refine ⟨-legendreSym p (-1),by omega,eq_empty_of_forall_notMem ?_⟩
  intro n hn
  obtain ⟨⟨hl,hu⟩,he,he'⟩ := mem_patterns.mp hn
  rw [switch_lt hl hu] at he
  rw [switch_lt (by omega) (by omega)] at he'
  have hc : legendreSym p (↑(p-n:ℕ)) = legendreSym p (-1)*legendreSym p n := by
    rw [←legendreSym.mul,Nat.cast_sub hu.le]
    simp [legendreSym]
  rw [he,mul_one,he'] at hc
  omega

/-- Existence of all patterns in every fixed reciprocal budget. -/
def Endpoint : Prop := ∀ M : ℝ, 0<M → ∀ᶠ N : ℕ in atTop, ∀ f∈budget 1 M,
    ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → (patterns N f f s t).Nonempty

/-- Proposition 11.1, including the exact threshold implication. -/
theorem necessary (he : Endpoint) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [Fact N.Prime], M < ∑ q∈residues N,1/(q:ℝ) := by
  filter_upwards [he (max M 1) (by positivity)] with N hN
  intro hN'
  by_contra! h
  have hb : switch (residues N) ∈ budget 1 (max M 1) := by
    refine ⟨switch_signs _,fun Y => ?_⟩
    have sub : marks (switch (residues N)) Y ⊆ residues N := by
      intro q hq
      obtain ⟨hp,hf,_⟩ := mark_iff.mp hq
      rw [switch_prime _ hp] at hf
      split at hf
      · assumption
      · contradiction
    simp only [Real.rpow_one]
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)).trans
      (h.trans (le_max_left _ _))
  obtain ⟨t,ht,h0⟩ := switch_misses N
  simpa [h0] using hN _ hb 1 t (.inl rfl) ht

end
end ReflectedPatterns
end
