module

public import ReflectedPatterns.Tightness
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Primorial

/-! # The Möbius witness and fixed finite panels -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Möbius sign, with its zero at zero. -/
def mob (n : ℕ) : ℝ := ArithmeticFunction.moebius n

/-- The two analytic inputs, separated for independent checking. -/
def MobAP : Prop := ∀ d : ℕ, 0<d → ∀ r : ℕ, r<d → ∀ ε : ℝ, 0<ε →
  ∀ᶠ N : ℕ in atTop, |∑ n ∈ range N with n%d=r,mob n| ≤ ε*N

/-- Unrestricted, unweighted binary reflection, no fixed progressions. -/
def MobPairs : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
  |∑ n ∈ range N, mob n * mob (N-n)| ≤ ε*N

/-- Keep all even totals intact. At odd totals keep only the even first argument. -/
def keep (N n : ℕ) : ℝ := if N%2=1 ∧ n%2=1 then 0 else 1

/-- Periodic local factor at the difference between n and r. -/
def atom (p : ℕ) (s : ℤ) (r n : ℕ) : ℝ :=
  if n%(p^2)=r%(p^2) then 0 else if n%p=r%p then -(s:ℝ) else 1

/-- A finite product of local factors. -/
def panel (P : Finset ℕ) (f : ℕ → ℤ) (r n : ℕ) : ℝ :=
  ∏ p∈P, atom p (f p) r n

/-- Full signed squarefree weight. -/
def weight (f : ℕ → ℤ) (n : ℕ) := mob n * f n

/-- Joint local factor with parity selection only at 2. -/
def both (N p : ℕ) (s t : ℤ) (n : ℕ) : ℝ :=
  (if p=2 then keep N n else 1) * atom p s 0 n * atom p t N n

/-- Full square period of a finite prime panel. -/
def spanP (P : Finset ℕ) : ℕ := ∏ p∈P,p^2

/-- Congruence-invariance of a test. -/
def Cyclic (q : ℕ) (u : ℕ → ℝ) := ∀ n m : ℕ, n ≡ m [MOD q] → u n=u m

/-- Mean on a complete period. -/
def cyclicMean (q : ℕ) (u : ℕ → ℝ) := (∑ n ∈ range q,u n)/q

theorem mob_zero : mob 0=0 := by simp [mob]

theorem mob_abs (n : ℕ) : |mob n|≤1 := by
  unfold mob
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n))

theorem keep_abs (N n : ℕ) : |keep N n| ≤ 1 := by
  unfold keep
  split <;> norm_num

theorem sign_abs (h : s=1 ∨ s= -1) : |(s:ℝ)| = 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem mul_abs {a b : ℝ} (h : |a|≤1) (h' : |b|≤1) : |a*b|≤1 := by
  rw [abs_mul]
  simpa using mul_le_mul h h' (abs_nonneg _) zero_le_one

theorem weight_abs (hf : Signs f) (n : ℕ) : |weight f n|≤1 := by
  rcases n.eq_zero_or_pos with rfl|h
  · simp [weight,mob_zero]
  · exact mul_abs (mob_abs n) (sign_abs (hf.2.1 n h)).le

theorem atom_abs (hs : s=1 ∨ s= -1) (p r n : ℕ) : |atom p s r n| ≤ 1 := by
  unfold atom
  split_ifs <;> simp [sign_abs hs]

theorem panel_abs (hf : Signs f) (hp : ∀p∈P,p.Prime) (r n : ℕ) : |panel P f r n|≤1 := by
  rw [panel, Finset.abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p h => atom_abs (hf.2.1 p (hp p h).pos) _ _ _

theorem atom_period (p r : ℕ) (s : ℤ) : Cyclic (p^2) (atom p s r) := by
  intro n m he
  have h : n%p=m%p := he.of_dvd (dvd_pow_self _ (by decide : 2≠0))
  simp only [atom,h,show n%(p^2)=m%(p^2) from he]

theorem panel_period (P : Finset ℕ) (f : ℕ → ℤ) (r : ℕ) :
    Cyclic (spanP P) (panel P f r) := by
  intro n m he
  exact prod_congr rfl fun p h => atom_period p r _ n m
    (he.of_dvd (dvd_prod_of_mem (fun p : ℕ => p^2) h))

theorem span_pos (hp : ∀p∈P,p.Prime) : 0<spanP P :=
  prod_pos fun p h => pow_pos (hp p h).pos _

end
end ReflectedPatterns
end
