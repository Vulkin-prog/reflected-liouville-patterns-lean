module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-! # The zero-extended sign convention and dilation errors -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

/-- Only the extension to zero is a convention. -/
def Signs (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ (∀ x, 0 < x → f x = 1 ∨ f x = -1) ∧ ∀ a b, f (a*b) = f a * f b

/-- Least nonnegative residue, with the multiplier unreduced. -/
def res (N a x : ℕ) : ℕ := a*x % N

/-- Singular residues count as errors for every positive input. -/
def errors (N : ℕ) (f : ℕ → ℤ) (a : ℕ) : Finset ℕ :=
  (range N).filter fun x => f (res N a x) ≠ f a * f x

/-- Reflection errors against a prescribed orientation. -/
def failures (N : ℕ) (f : ℕ → ℤ) (κ : ℤ) : Finset ℕ :=
  (Ioo 0 N).filter fun x => f (N-x) ≠ κ * f x

/-- Pullback between full residue intervals. -/
def pull (N a : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range N).filter fun x => res N a x ∈ A

theorem sign_ne (hf : Signs f) (hx : 0 < x) : f x ≠ 0 := by
  rcases hf.2.1 _ hx with h | h <;> omega

theorem sign_one (hf : Signs f) : f 1 = 1 := by
  have e := hf.2.2 1 1
  simp at e
  rcases hf.2.1 1 (by decide) with h | h
  · exact h
  · rw [h] at e
    contradiction

theorem res_lt (a x : ℕ) (hN : 0 < N) : res N a x < N := Nat.mod_lt _ hN

theorem res_mul (N a b x : ℕ) : res N a (res N b x) = res N (a*b) x := by
  simp only [res, Nat.mul_mod_mod, mul_assoc]

theorem res_comm (N a b x : ℕ) : res N a (res N b x) = res N b (res N a x) := by
  rw [res_mul, res_mul, mul_comm a]

theorem mem_errors : x ∈ errors N f a ↔ x < N ∧ f (res N a x) ≠ f a * f x := by
  simp [errors]

theorem no_zero (hf : Signs f) (a N : ℕ) : 0 ∉ errors N f a := by
  simp [mem_errors, res, hf.1]

theorem err_one (hf : Signs f) (N : ℕ) : errors N f 1 = ∅ := by
  ext x
  by_cases hx : x < N
  · simp [mem_errors, res, sign_one hf, Nat.mod_eq_of_lt hx]
  · simp [mem_errors, hx]

/-- The missing interval works at all multipliers. -/
theorem missing (hf : Signs f) (hx : x ∈ errors N f b) : N ≤ b*x := by
  by_contra! h
  apply (mem_errors.mp hx).2
  rw [res, Nat.mod_eq_of_lt h, hf.2.2]

theorem pull_bound (ha : 0 < a) (N : ℕ) (A : Finset ℕ) :
    #(pull N a A) ≤ a * #A := by
  let g (x : ℕ) := (a*x / N, res N a x)
  rw [show a * #A = #(range a ×ˢ A) by simp]
  apply card_le_card_of_injOn g
  · intro x hx
    obtain ⟨hx,hr⟩ := mem_filter.mp hx
    have lt := mem_range.mp hx
    apply mem_product.mpr
    refine ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < N)).mpr ?_),hr⟩
    exact Nat.mul_lt_mul_of_pos_left lt ha
  · intro x _ y _ heq
    obtain ⟨hq,hr⟩ := Prod.mk.inj heq
    have hx := Nat.mod_add_div (a*x) N
    have hy := Nat.mod_add_div (a*y) N
    change a*x%N = a*y%N at hr
    rw [hq,hr] at hx
    exact Nat.eq_of_mul_eq_mul_left ha (hx.symm.trans hy)

/-- Unit pullback does not increase cardinality. -/
theorem unit_pull (hu : a.Coprime N) (A : Finset ℕ) : #(pull N a A) ≤ #A := by
  apply card_le_card_of_injOn (res N a)
  · exact fun _ h => (mem_filter.mp h).2
  intro x hx y hy eq
  have h : x ≡ y [MOD N] := Nat.ModEq.cancel_left_of_coprime hu.symm eq
  exact h.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hx).1)
    (mem_range.mp (mem_filter.mp hy).1)

end
end ReflectedPatterns
end
