module

public import ReflectedPatterns.Cocycle
public import ReflectedPatterns.Dirichlet

/-! # Counting the two end intervals and their singular boundary -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

/-- The end intervals with singular images removed. -/
def edge (N : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  (errors N f b).filter fun y => res N b y ≠ 0 ∧ (b*y ≤ N ∨ b*(N-y) ≤ N)

theorem reflected_res (hx : x < N) (hb : 0 < b) (hle : b*(N-x) ≤ N) :
    res N b x = N - b*(N-x) := by
  have hN : 0 < N := by omega
  have h : 0 < b*(N-x) := Nat.mul_pos hb (by omega)
  have he : b*x ≡ N-b*(N-x) [MOD N] := by
    apply Nat.ModEq.add_right_cancel' (b*(N-x))
    rw [←Nat.mul_add, Nat.add_sub_of_le hx.le, Nat.sub_add_cancel hle]
    simp [Nat.ModEq]
  exact ((Nat.mod_modEq _ _).trans he).eq_of_lt_of_lt (Nat.mod_lt (b*x) hN) (by omega)

theorem edge_estimate (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(edge N f b) ≤ 2 * #(failures N f κ) := by
  let A := failures N f κ
  let B := edge N f b \ A
  have hb' : #B ≤ #A := by
    apply card_le_card_of_injOn (fun x => b*(N-x))
    · intro x hx
      obtain ⟨h,h'⟩ := mem_sdiff.mp hx
      obtain ⟨he,hn,ho⟩ := mem_filter.mp h
      obtain ⟨hl,hd⟩ := mem_errors.mp he
      have hp : 0 < x := Nat.pos_of_ne_zero fun e => no_zero hf _ _ (e ▸ he)
      have le : b*(N-x) ≤ N := ho.resolve_left (fun l => by
        exact hn (by rw [res, le_antisymm l (missing hf he), Nat.mod_self]))
      have eq := reflected_res hl hb le
      have pos : 0 < b*(N-x) := Nat.mul_pos hb (by omega)
      have ht : b*(N-x) < N := by omega
      have e : f (N-x) = κ*f x := by
        by_contra hn
        exact h' (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp,hl⟩,hn⟩)
      refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨pos,ht⟩,fun bad => hd ?_⟩
      rw [eq,bad,hf.2.2,e]
      rcases hk with rfl|rfl <;> ring
    · intro x hx y hy he
      have xlt := (mem_errors.mp (mem_filter.mp (mem_sdiff.mp hx).1).1).1
      have ylt := (mem_errors.mp (mem_filter.mp (mem_sdiff.mp hy).1).1).1
      have he' := Nat.eq_of_mul_eq_mul_left hb he
      omega
  have hc : #(edge N f b) ≤ #B + #A :=
    (card_le_card (show edge N f b ⊆ B ∪ A by unfold B; grind)).trans (card_union_le _ _)
  change #(edge N f b) ≤ 2 * #A
  omega

/-- A singular input contributes at most once per positive quotient. -/
theorem singular_count (hb : 0 < b) (N : ℕ) :
    #((Ioo 0 N).filter fun x => res N b x = 0) ≤ b-1 := by
  rw [←Nat.card_Ico 1 b]
  apply card_le_card_of_injOn (fun x => b*x / N)
  · intro x hx
    obtain ⟨h,hz⟩ := mem_filter.mp hx
    obtain ⟨hx,hx'⟩ := mem_Ioo.mp h
    have pos := Nat.mul_pos hb hx
    have he := Nat.mod_add_div (b*x) N
    rw [show b*x%N = 0 from hz, zero_add] at he
    refine mem_Ico.mpr ⟨?_, (Nat.div_lt_iff_lt_mul (by omega : 0<N)).mpr
      (Nat.mul_lt_mul_of_pos_left hx' hb)⟩
    exact Nat.one_le_iff_ne_zero.mpr fun heq => by dsimp at heq; rw [heq,mul_zero] at he; omega
  · intro x hx y hy hex
    dsimp at hex
    have he := Nat.mod_add_div (b*x) N
    have he' := Nat.mod_add_div (b*y) N
    rw [show b*x%N = 0 from (mem_filter.mp hx).2, hex] at he
    rw [show b*y%N = 0 from (mem_filter.mp hy).2] at he'
    exact Nat.eq_of_mul_eq_mul_left hb (he.symm.trans he')

end
end ReflectedPatterns
end
