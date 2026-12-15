module

public import ReflectedPatterns.Replacement

/-! # No arithmetic-progression version of the binary estimate is needed -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- The selector in the reflected coordinate. -/
def mirrorKeep (N n : ℕ) : ℝ := if N%2=1 ∧ n%2=0 then 0 else 1

theorem keep_flip (hn : n≤N) : keep N n = mirrorKeep N (N-n) := by
  unfold keep mirrorKeep
  split_ifs <;> first | rfl | omega

theorem mirror_abs (N n : ℕ) : |mirrorKeep N n|≤1 := by
  unfold mirrorKeep
  split <;> norm_num

theorem flip_range {u v : ℕ → ℝ} (hu : u 0=0) (hv : v 0=0)
    (he : ∀ n<N,u n=v (N-n)) : ∑ n∈range N,u n = ∑ n∈range N,v n := by
  have h (f : ℕ → ℝ) (hf : f 0=0) : ∑ n∈range N,f n = ∑ n∈Ioo 0 N,f n := by
    symm
    apply sum_subset (fun n hn => mem_range.mpr (mem_Ioo.mp hn).2)
    intro n hn he
    have := mem_range.mp hn
    rw [mem_Ioo] at he
    exact (show n=0 by omega).symm ▸ hf
  rw [h u hu,h v hv]
  apply sum_nbij' (fun n => N-n) (fun n => N-n)
  · intro n hn;rw [mem_Ioo] at *;omega
  · intro n hn;rw [mem_Ioo] at *;omega
  · intro n hn;exact Nat.sub_sub_self (mem_Ioo.mp hn).2.le
  · intro n hn;exact Nat.sub_sub_self (mem_Ioo.mp hn).2.le
  · exact fun n hn => he n (mem_Ioo.mp hn).2

theorem mob_half (N : ℕ) :
    (if N%2=1 then (2:ℝ) else 1)*coupled N mob mob =
      ∑ n∈range N,mob n*mob (N-n) := by
  have he : coupled N mob mob = ∑ n∈range N,mirrorKeep N n * mob n * mob (N-n) := by
    apply flip_range (by simp [mob_zero]) (by simp [mob_zero])
    intro n hn
    rw [keep_flip hn.le,Nat.sub_sub_self hn.le]
    ring
  by_cases h : N%2=1
  · rw [ite_eq_left h,two_mul]
    conv_lhs => rhs;rw [he]
    rw [coupled,←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    have hd : n%2=0 ∨ n%2=1 := by omega
    rcases hd with hn|hn <;> simp [keep,mirrorKeep,h,hn]
  · simp [h,coupled,keep]

theorem mob_kept (h : MobPairs) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, |coupled N mob mob| ≤ ε*N := by
  filter_upwards [h ε he] with N hN
  rw [←mob_half,abs_mul] at hN
  split at hN <;> norm_num at hN <;> linarith [abs_nonneg (coupled N mob mob)]

theorem periodic_mob (hm : MobAP) (hd : 0<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℝ, Cyclic d u → (∀ n,|u n|≤1) →
    |∑ n∈range N,u n * mob n|≤ε*N := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ r∈range d,
      |∑ n ∈ range N with n%d=r,mob n| ≤ ε/d*N := (eventually_all_finset _).mpr
    fun r hr => hm d hd r (mem_range.mp hr) _ (div_pos he (by positivity))
  filter_upwards [h] with N hN
  intro u hu hb
  rw [←sum_fiberwise_of_maps_to (g:=fun i => i%d) (s:=range N) (t:=range d)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hd))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _∈range d,ε/d*N)
  · apply sum_le_sum
    intro r hr
    have heq : (∑ n ∈ range N with n%d=r,u n * mob n) =
        u r * (∑ n ∈ range N with n%d=r,mob n) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      have e : n ≡ r [MOD d] := (mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm
      rw [hu n r e]
    rw [heq,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans (hN r hr)
  · rw [sum_const,nsmul_eq_mul,card_range,←mul_assoc,mul_div_cancel₀ _ (by positivity : (d:ℝ)≠0)]

end
end ReflectedPatterns
end
