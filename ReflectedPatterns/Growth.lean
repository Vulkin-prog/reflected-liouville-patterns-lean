module

public import ReflectedPatterns.Descent
public import Mathlib.NumberTheory.Primorial

/-! # Exponential descent by charging only prime steps -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

theorem primorial_prime (hp : b.Prime) : primorial b = b * primorial (b-1) := by
  unfold primorial
  rw [range_add_one, filter_insert,ite_eq_left hp,
    prod_insert (by simp),Nat.sub_add_cancel hp.pos]

theorem composite_step (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a^2 + a*b^2 ≤ (a*b)^2 := by
  have h₁ : 2*a ≤ a^2 := by nlinarith
  have h₂ : 2 ≤ b^2 := by nlinarith
  rw [mul_pow]
  nlinarith [Nat.mul_le_mul_right (b^2) h₁,Nat.mul_le_mul_left (a^2) h₂]

theorem prime_step {E K : ℕ} (hb : 2 ≤ b) (hk : E+1 ≤ K) :
    b-1 + ((b+1)*((b-1)*((b-1)^2*K)) + b*(b-1)*E) ≤
      b^2 * (b^2 * K) := by
  have h : (b+1)*(b-1) ≤ b^2 := by
    rw [Nat.mul_sub,Nat.mul_one]
    nlinarith [Nat.sub_add_cancel (show b+1 ≤ (b+1)*b by nlinarith)]
  have h' : 1+(b-1)^2 ≤ b^2 := by nlinarith [Nat.sub_add_cancel (by omega : 1≤b)]
  have h'' : b-1 ≤ b^2 := by nlinarith [Nat.sub_le b 1]
  have h₁ := Nat.mul_le_mul_right ((b-1)^2*K) h
  have h₂ := Nat.mul_le_mul_right E (show b*(b-1)≤b^2 by nlinarith [Nat.sub_le b 1])
  have h₃ := Nat.mul_le_mul_left (b^2) (Nat.mul_le_mul_right K h')
  nlinarith only [h₁,h₂,h₃,h'',Nat.mul_le_mul_left (b^2) hk]

/-- The square of the primorial suffices. Composite multipliers do not
need another application of the pigeonhole step. -/
theorem primorial_bound (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ b^2 * (primorial b ^ 2 * (#(failures N f κ)+1)) := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases he : b = 1
    · simp [he,err_one hf]
    have hb2 : 2 ≤ b := by omega
    by_cases hp : b.Prime
    · let K := primorial (b-1)^2 * (#(failures N f κ)+1)
      have hk' : #(failures N f κ)+1 ≤ K :=
        Nat.le_mul_of_pos_left _ (pow_pos (primorial_pos _) _)
      have hh : ∑ a ∈ Ico 1 b, #(errors N f a) ≤ (b-1)*((b-1)^2*K) := by
        apply le_trans (b:=∑ _ ∈ Ico 1 b,(b-1)^2*K) _ (by simp)
        apply sum_le_sum
        intro a ha
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        apply (ih a hu hl).trans
        have hal : a ≤ b-1 := by omega
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hal _)
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (primorial_mono hal) _))
      rw [primorial_prime hp,mul_pow,mul_assoc (b^2) (primorial _ ^ 2)]
      exact (short_descent hf hk hb2 N).trans ((Nat.add_le_add_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left (b+1) hh) _) _).trans (prime_step hb2 hk'))
    obtain ⟨a,c,ha,hc,rfl⟩ := (Nat.not_prime_iff_exists_mul_eq hb2).mp hp
    have h₁ : 2 ≤ a := by
      by_contra! h
      rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;> simp at hc
    have h₂ : 2 ≤ c := by
      by_contra! h
      rcases (show c=0 ∨ c=1 by omega) with rfl|rfl <;> simp at ha
    apply (product_cost hf (by omega : 0<a) c N).trans
    let K := primorial (a*c)^2 * (#(failures N f κ)+1)
    have step {n : ℕ} (hn : 0<n) (hlt : n < a*c) : #(errors N f n) ≤ n^2*K :=
      (ih n hlt hn).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_left (primorial_mono hlt.le) _)))
    apply (Nat.add_le_add (step (by omega) ha) (Nat.mul_le_mul_left a (step (by omega) hc))).trans
    change a^2*K + a*(c^2*K) ≤ (a*c)^2*K
    rw [←mul_assoc a,←add_mul]
    exact Nat.mul_le_mul_right _ (composite_step h₁ h₂)

/-- Uniform exponential cost at every total, with no coprimality condition. -/
theorem exponential_descent (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ 64^b * (#(failures N f κ)+1) := by
  apply (primorial_bound hf hk hb N).trans
  rw [←mul_assoc, ←mul_pow]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_two_pow_self (n:=b)).le
    (primorial_le_four_pow b)) 2).trans
  rw [←mul_pow,←pow_mul,mul_comm b 2,pow_mul]
  exact le_rfl

end
end ReflectedPatterns
end
