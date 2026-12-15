module

public import ReflectedPatterns.Model

/-! # Commuting dilations and noninvertible multipliers -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

open scoped symmDiff
variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

theorem regular (hx : x < N) (h : x ∉ errors N f a) : f (res N a x) = f a * f x := by
  by_contra he
  exact h (mem_errors.mpr ⟨hx, he⟩)

theorem err_product (hf : Signs f) (a b N : ℕ) :
    errors N f (a*b) ⊆ errors N f a ∪ pull N a (errors N f b) := by
  intro x hx
  obtain ⟨hx,he⟩ := mem_errors.mp hx
  by_contra h
  rw [mem_union,not_or, pull, mem_filter, mem_range, and_iff_right hx] at h
  apply he
  rw [mul_comm a b, ← res_mul, regular (res_lt a x (by omega : 0 < N)) h.2,
      regular hx h.1, hf.2.2, mul_assoc]

/-- General cocycle, without deleting singular residues. -/
theorem product_cost (hf : Signs f) (ha : 0 < a) (b N : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + a * #(errors N f b) :=
  (card_le_card (err_product hf a b N)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (pull_bound ha N _) _))

theorem unit_product (hf : Signs f) (hu : a.Coprime N) (b : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + #(errors N f b) :=
  (card_le_card (err_product hf a b N)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (unit_pull hu _) _))

/-- Pointwise transport at every multiplier, including when a is not a unit. -/
theorem transport (hf : Signs f) (ha : 0 < a) (hx : x < N)
    (h : x ∉ errors N f a) (h' : res N b x ∉ errors N f a) :
    x ∈ errors N f b ↔ res N a x ∈ errors N f b := by
  have hN : 0 < N := by omega
  simp only [mem_errors, hx, res_lt _ _ hN, true_and]
  rw [res_comm N b a, regular (res_lt _ _ hN) h', regular hx h, mul_left_comm (f b)]
  exact not_congr (mul_right_inj' (sign_ne hf ha)).symm

theorem unchanged_cost (hf : Signs f) (ha : 0 < a) (hu : b.Coprime N) :
    #((errors N f b) ∆ (pull N a (errors N f b))) ≤ 2 * #(errors N f a) := by
  have sub : (errors N f b) ∆ (pull N a (errors N f b)) ⊆
      errors N f a ∪ pull N b (errors N f a) := by
    intro x hx
    by_contra h
    rw [mem_symmDiff] at hx
    have hlt : x < N := hx.elim (fun hz => (mem_errors.mp hz.1).1)
      (fun hz => mem_range.mp (mem_filter.mp hz.1).1)
    rw [mem_union, not_or, pull, mem_filter, mem_range, and_iff_right hlt] at h
    simp only [pull, mem_filter, mem_range, hlt, true_and, ← transport hf ha hlt h.1 h.2] at hx
    tauto
  rw [two_mul]
  exact (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left (unit_pull hu _) _))

end
end ReflectedPatterns
end
