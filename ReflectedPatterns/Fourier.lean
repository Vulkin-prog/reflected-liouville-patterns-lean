module

public import ReflectedPatterns.Cutoff
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Ordinary AP cancellation from unweighted additive reflections -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n k d r : ℕ} {x z : ℂ} {ε δ q C : ℝ} {a : ℕ → ℂ}

theorem twist_sum (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    selfSum (fun j => a j*z^j) n = selfSum a n * z^n := by
  rw [selfSum,selfSum,sum_mul]
  apply sum_congr rfl
  intro j hj
  have h : j≤n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [←pow_mul_pow_sub z h]
  ring

theorem twist_ordinary (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hz : ‖z‖=1) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n*z^n‖ ≤ ε*N := by
  apply ordinary_from_pairs (a:=fun n => a n*z^n) _ _ he
  · intro n
    simpa [norm_mul,norm_pow,hz] using hb n
  intro δ hδ
  filter_upwards [ha _ hδ] with n hn
  rwa [twist_sum,norm_mul,norm_pow,hz,one_pow,mul_one]

theorem root_filter (hd : 0<d) (hz : IsPrimitiveRoot z d) (hr : r<d) (n : ℕ) :
    (∑ j∈range d,(z^n/z^r)^j) = if n%d=r then (d:ℂ) else 0 := by
  have h₁ : z^n = z^(n%d) := by
    conv_lhs => rw [←Nat.mod_add_div n d,pow_add,pow_mul,hz.pow_eq_one,one_pow,mul_one]
  have h₂ : z≠0 := fun e => by have := hz.norm'_eq_one hd.ne';simp [e] at this
  split
  · rename_i h
    rw [h₁,h,div_self (pow_ne_zero _ h₂)]
    simp
  · rename_i h
    have hn : z^n/z^r ≠ 1 :=
      fun he => h (hz.pow_inj (Nat.mod_lt n hd) hr
        (h₁.symm.trans ((div_eq_one_iff_eq (pow_ne_zero _ h₂)).mp he)))
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hn)
    rw [geom_sum_mul,div_pow,←pow_mul,←pow_mul,mul_comm n d,mul_comm r d,
      pow_mul,pow_mul,hz.pow_eq_one,one_pow,one_pow,div_one,sub_self]

theorem residue_transform (hd : 0<d) (hz : IsPrimitiveRoot z d) (hr : r<d)
    (a : ℕ → ℂ) (N : ℕ) :
    (d:ℂ)*(∑ n∈range N with n%d=r,a n) =
      ∑ j∈range d,(∑ n∈range N,a n*(z^j)^n)/(z^r)^j := by
  simp_rw [div_eq_mul_inv,Finset.sum_mul]
  rw [sum_comm,sum_filter,mul_sum]
  apply sum_congr rfl
  intro n _
  have he : (d:ℂ)*(if n%d=r then a n else 0) = a n * ∑ j∈range d,(z^n/z^r)^j := by
    rw [root_filter hd hz hr]
    split <;> ring
  rw [he,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [div_pow,←pow_mul,mul_comm n j,pow_mul,div_eq_mul_inv,mul_assoc]

/-- General Tauberian corollary. The single sequence need not be multiplicative. -/
theorem residue_from_pairs (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hd : 0<d) (hr : r<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N with n%d=r,a n‖ ≤ ε*N := by
  let z := Complex.exp (2*Real.pi*Complex.I/(d:ℂ))
  have hz : IsPrimitiveRoot z d := Complex.isPrimitiveRoot_exp d hd.ne'
  have h : ∀ᶠ N : ℕ in atTop, ∀ j∈range d, ‖∑ n∈range N,a n*(z^j)^n‖ ≤ ε*N :=
    (eventually_all_finset _).mpr fun j _ => twist_ordinary hb ha
      (by rw [norm_pow,hz.norm'_eq_one hd.ne',one_pow]) he
  filter_upwards [h] with N hN
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hd : (0:ℝ)<d)
  rw [←Complex.norm_natCast d, ←norm_mul, residue_transform hd hz hr,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _∈range d,ε*N) _ (by simp)
  apply sum_le_sum
  intro j hj
  rw [norm_div,norm_pow,norm_pow,hz.norm'_eq_one hd.ne',one_pow,one_pow,div_one]
  exact hN j hj

end
end ReflectedPatterns
end
