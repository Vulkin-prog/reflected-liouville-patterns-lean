module

public import ReflectedPatterns.Cross

/-! # Uniform linear bounds for independent reciprocal-tight families -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Finite form with all three types of error displayed separately. -/
theorem density_step (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (hy : 2≤Y)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M)
    (h₃ : |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N)
    (h₄ : |coupled N (panel Y.primesLE g 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE g 0)| ≤ ε*N)
    (h₅ : |coupled N mob mob| ≤ ε*N) :
    margin M*N ≤ 4*(#(patterns N f g s t):ℝ) +
      4*(#(omitted N Y f):ℝ) + 4*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE + 3*ε*N := by
  linarith only [main_component hf hg hy h₁ h₂ N,witness_inequality hf hg hs ht N,
    (mixed_cost hf hy h₃).1,(mixed_cost hg hy h₄).2,h₅]

/-- Quantitative transfer. The constant uses only an upper bound for
the total reciprocal mass. The threshold also uses its modulus of tightness. -/
theorem explicit_transfer (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F)
    (hM : ∀ f∈F, ∀ Y, ∑ p∈marks f Y,1/(p:ℝ) ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈F, ∀ g∈F, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) := by
  let δ := margin M/24
  have hδ : 0<δ := div_pos (exp_pos _) (by norm_num)
  obtain ⟨Y,hy,hY⟩ := omitted_small ht hδ
  have H := (tendsto_natCast_atTop_atTop.const_div_atTop
    (2*(spanP Y.primesLE:ℝ)) (α:=ℕ)).eventually_lt_const hδ
  filter_upwards [H,eventually_gt_atTop (0:ℕ),finite_cross hm hy hδ,mob_kept hp hδ]
    with N hN hn he hc
  intro f h g h' s t hs ht'
  have hD := density_step (hf f h) (hf g h') hs ht' hy (hM f h Y) (hM g h' Y)
    (he f (hf f h)) (he g (hf g h')) hc
  have h₀ := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hN
  have h₁ := hY N f h
  have h₂ := hY N g h'
  unfold δ at *
  linarith

/-- Uniform positive linear density, with functions chosen separately and
allowed to vary with the total. The analytic inputs concern only Möbius. -/
theorem moebius_transfer (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F) : UniformDensity F := by
  obtain ⟨M,hM⟩ := uniform_mass ht
  exact ⟨margin M/8,div_pos (exp_pos _) (by norm_num),explicit_transfer hm hp hf ht hM⟩

end
end ReflectedPatterns
end
