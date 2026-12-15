module

public import ReflectedPatterns.Strip

/-! # A single pigeonhole step instead of a chain of quotients -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

/-- The price of using the multiplier a as a witness. -/
def toll (N : ℕ) (f : ℕ → ℤ) (b a : ℕ) :=
  (errors N f a ∪ pull N b (errors N f a)) ∪ pull N a (edge N f b)

theorem witness_cover (hf : Signs f) (hb : 2 ≤ b) (N : ℕ) :
    errors N f b ⊆ ((Ioo 0 N).filter fun x => res N b x = 0) ∪
      (Ico 1 b).biUnion (toll N f b) := by
  intro x hx
  have lt := (mem_errors.mp hx).1
  have hN : 0 < N := by omega
  have pos : 0 < x := Nat.pos_of_ne_zero (fun e => no_zero hf _ _ (e ▸ hx))
  apply mem_union.mpr
  by_cases hz : res N b x = 0
  · exact Or.inl (mem_filter.mpr ⟨mem_Ioo.mpr ⟨pos,lt⟩,hz⟩)
  obtain ⟨a,ha,he⟩ := landmark x hN hb
  have hp : 0 < a := (mem_Ico.mp ha).1
  right
  refine mem_biUnion.mpr ⟨a,ha,mem_union.mpr ?_⟩
  by_cases h : x ∈ errors N f a ∪ pull N b (errors N f a)
  · exact Or.inl h
  rw [mem_union,not_or,pull,mem_filter,mem_range,and_iff_right lt] at h
  refine Or.inr (mem_filter.mpr ⟨mem_range.mpr lt,mem_filter.mpr
    ⟨(transport hf hp lt h.1 h.2).mp hx,?_,he⟩⟩)
  intro eq
  have hn := regular (res_lt b x hN) h.2
  rw [res_comm,eq,hf.1] at hn
  exact mul_ne_zero (sign_ne hf hp) (sign_ne hf (Nat.pos_of_ne_zero hz)) hn.symm

theorem toll_bound (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (ha : 0 < a)
    (N : ℕ) :
    #(toll N f b a) ≤ (b+1) * #(errors N f a) + 2*a * #(failures N f κ) := by
  have he := edge_estimate hf hk hb N
  unfold toll
  apply (card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (card_union_le _ _).trans
    rw [Nat.succ_mul,add_comm (b*_)]
    exact Nat.add_le_add_left (pull_bound hb N _) _
  · apply (pull_bound ha _ _).trans
    rw [mul_comm 2 a,mul_assoc]
    exact Nat.mul_le_mul_left _ he

theorem twice_progression (hb : 1 ≤ b) :
    ∑ a ∈ Ico 1 b, 2*a = b*(b-1) := by
  induction b, hb using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [sum_Ico_succ_top hb,ih,Nat.succ_sub_one, Nat.succ_mul b b,Nat.mul_sub,
      Nat.mul_one]
    have h : b ≤ b*b := by nlinarith
    omega

/-- A polynomial-cost recurrence for arbitrary multipliers. -/
theorem short_descent (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 2 ≤ b) (N : ℕ) :
    #(errors N f b) ≤ (b-1) + ((b+1)*(∑ a ∈ Ico 1 b, #(errors N f a)) +
      b*(b-1) * #(failures N f κ)) := by
  have hp : 0 < b := by omega
  apply (card_le_card (witness_cover hf hb N)).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (singular_count hp _)
  apply card_biUnion_le.trans
  rw [←twice_progression hp, mul_sum, sum_mul, ←sum_add_distrib]
  exact sum_le_sum fun _ ha => toll_bound hf hk hp (mem_Ico.mp ha).1 _

end
end ReflectedPatterns
end
