module

public import ReflectedPatterns.Model

/-! # A short positive or negative multiple, including ties -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x n m b a r p N X : ℕ} {κ : ℤ} {f : ℕ → ℤ}

theorem dist_same_bin {u v : ℕ} (hN : 0 < N)
    (he : b*u/N = b*v/N) : b*u < b*v + N := by
  have h := Nat.lt_mul_div_succ (b*u) hN
  rw [he, Nat.mul_succ] at h
  exact h.trans_le (Nat.add_le_add_right (Nat.mul_div_le (b*v) N) N)

theorem gap_pair {i j : ℕ} (hN : 0 < N) (hi : i < j)
    (he : b*res N i x/N = b*res N j x/N) :
    b * res N (j-i) x ≤ N ∨ b*(N-res N (j-i) x) ≤ N := by
  let u := res N i x
  let v := res N j x
  let w := res N (j-i) x
  have hu : u < N := res_lt _ _ hN
  have hv : v < N := res_lt _ _ hN
  have hw : w < N := res_lt _ _ hN
  have eq : u + w ≡ v [MOD N] := by
    have e := (Nat.mod_modEq (i*x) N).add (Nat.mod_modEq ((j-i)*x) N)
    rw [← Nat.add_mul, Nat.add_sub_of_le hi.le] at e
    exact e.trans (Nat.mod_modEq _ _).symm
  change b*u/N = b*v/N at he
  change b*w ≤ N ∨ b*(N-w) ≤ N
  by_cases h : u ≤ v
  · have e : w ≡ v-u [MOD N] := Nat.ModEq.add_left_cancel' u (by
      rw [Nat.add_sub_of_le h]
      exact eq)
    left
    rw [e.eq_of_lt_of_lt hw (by omega),Nat.mul_sub]
    have := dist_same_bin hN he.symm
    omega
  · have e : w ≡ N-(u-v) [MOD N] := Nat.ModEq.add_left_cancel' u (by
      rw [show u+(N-(u-v)) = v+N by omega]
      exact eq.trans (by simp [Nat.ModEq]))
    right
    rw [e.eq_of_lt_of_lt hw (by omega), Nat.sub_sub_self (by omega : u-v ≤ N),
        Nat.mul_sub]
    have := dist_same_bin hN he
    omega

/-- Dirichlet's pigeonhole principle with denominator at most b−1. -/
theorem landmark (x : ℕ) (hN : 0 < N) (hb : 2 ≤ b) :
    ∃ a ∈ Ico 1 b, b * res N a x ≤ N ∨ b*(N-res N a x) ≤ N := by
  by_contra! h
  let g := fun a => b * res N a x / N
  have hc : #(Ico 1 (b-1)) < #(Ico 1 b) := by rw [Nat.card_Ico, Nat.card_Ico]; omega
  have hg : Set.MapsTo g ↑(Ico 1 b) ↑(Ico 1 (b-1)) := by
    intro a ha
    obtain ⟨u,v⟩ := h a ha
    apply mem_Ico.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hN).mpr (by simpa using u.le)
    · apply (Nat.div_lt_iff_lt_mul hN).mpr
      rw [Nat.sub_mul,one_mul]
      rw [Nat.mul_sub] at v
      omega
  obtain ⟨i,hi,j,hj,hn,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc hg
  replace hi := mem_Ico.mp hi
  replace hj := mem_Ico.mp hj
  rcases lt_or_gt_of_ne hn with l|l
  · have H := h (j-i) (mem_Ico.mpr (by omega))
    exact (gap_pair (b:=b) (x:=x) hN l he).elim (not_le.mpr H.1) (not_le.mpr H.2)
  · have H := h (i-j) (mem_Ico.mpr (by omega))
    exact (gap_pair (b:=b) (x:=x) hN l he.symm).elim (not_le.mpr H.1) (not_le.mpr H.2)

end
end ReflectedPatterns
end
