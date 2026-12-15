module

public import ReflectedPatterns.Moebius

/-! # Exact weight away from prime squares and exceptional tails -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem sign_product (hf : Signs f) (P : Finset ℕ) : f (∏ p∈P,p) = ∏ p∈P,f p := by
  induction P using Finset.induction_on with
  | empty => simp [sign_one hf]
  | @insert p P h ih => rw [prod_insert h,prod_insert h,hf.2.2,ih]

theorem atom_zero (f : ℕ → ℤ) (n p : ℕ) :
    atom p (f p) 0 n = if p^2 ∣ n then 0 else if p∣n then -(f p:ℝ) else 1 := by
  simp [atom,Nat.dvd_iff_mod_eq_zero]
  congr 2

theorem atom_mirror (hn : n ≤ N) (p : ℕ) (s : ℤ) : atom p s N n = atom p s 0 (N-n) := by
  have e (q : ℕ) : n%q=N%q ↔ (N-n)%q=0%q := by
    change n ≡ N [MOD q] ↔ N-n ≡ 0 [MOD q]
    rw [Nat.modEq_iff_dvd' hn,Nat.modEq_zero_iff_dvd]
  simp only [atom,e]

theorem panel_mirror (hn : n ≤ N) (P : Finset ℕ) (f : ℕ → ℤ) :
    panel P f N n = panel P f 0 (N-n) :=
  prod_congr rfl (fun _ _ => atom_mirror hn _ _)

theorem weight_squarefree (hf : Signs f) (hn : Squarefree n) :
    weight f n=panel n.primeFactors f 0 n := by
  have he : mob n = (L n:ℝ) := by
    simp [mob,L,ArithmeticFunction.moebius_apply_of_squarefree hn,
      ArithmeticFunction.liouville_apply hn.ne_zero]
  rw [weight,he]
  have h (g : ℕ → ℤ) (hg : Signs g) : (g n:ℝ)=∏ p∈n.primeFactors,(g p:ℝ) := by
    rw [←Int.cast_prod,←sign_product hg,Nat.prod_primeFactors_of_squarefree hn]
  rw [h L L_signs,h f hf,←prod_mul_distrib,panel]
  apply prod_congr rfl
  intro p hp
  obtain ⟨h₁,h₂,_⟩ := Nat.mem_primeFactors.mp hp
  have h₃ : ¬ p^2∣n := by simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp hn p h₁
  simp [atom_zero,L_prime h₁,h₂,h₃]

/-- Any finite prime panel is exact unless a missing prime contributes a
square or is an exceptional divisor. -/
theorem panel_agrees (hf : Signs f) (hp : ∀p∈P,p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p∉P → ¬ p^2 ∣ n ∧ f p ≠ 1) :
    weight f n = panel P f 0 n := by
  by_cases hs : Squarefree n
  · rw [weight_squarefree hf hs]
    have hh : panel P f 0 n = panel (P ∪ n.primeFactors) f 0 n := by
      apply prod_subset subset_union_left
      intro p h' h''
      obtain ⟨hr,hd,_⟩ := Nat.mem_primeFactors.mp ((mem_union.mp h').resolve_left h'')
      obtain ⟨ha,hb⟩ := h p hr hd h''
      have he := (hf.2.1 p hr.pos).resolve_left hb
      rw [atom_zero]
      simp [ha,he]
    rw [hh]
    apply prod_subset subset_union_right
    intro p h' h''
    have hr := hp p ((mem_union.mp h').resolve_right h'')
    have hn : ¬p∣n := fun he => h'' (Nat.mem_primeFactors.mpr ⟨hr,he,hs.ne_zero⟩)
    have hq : ¬p^2∣n := fun he => hn (dvd_trans (dvd_pow_self p (by decide : 2≠0)) he)
    simp [atom_zero,hq,hn]
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hr,he⟩ := hs
  have hs : ¬ Squarefree n := fun hsq => Nat.squarefree_iff_prime_squarefree.mp hsq p hr he
  have he' : p^2∣n := by simpa [pow_two] using he
  have hh : p∈P := by
    by_contra ha
    exact (h p hr (dvd_trans (dvd_mul_right p p) he) ha).1 he'
  rw [weight,mob,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs,Int.cast_zero,zero_mul,
    panel,prod_eq_zero hh (by simp [atom_zero,he'])]

end
end ReflectedPatterns
end
