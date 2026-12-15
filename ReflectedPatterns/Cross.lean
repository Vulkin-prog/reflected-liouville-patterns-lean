module

public import ReflectedPatterns.Parity

/-! # One-point errors uniformly over all finite panels -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {N n m p q d a r X Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

theorem mirror_period (N : ℕ) : Cyclic 2 (mirrorKeep N) := by
  intro n m he
  simp only [mirrorKeep,show n%2=m%2 from he]

theorem coupled_swap (P : Finset ℕ) (h₂ : 2∈P) (f : ℕ → ℤ) (N : ℕ) :
    coupled N (panel P f 0) mob =
    ∑ n ∈ range N,(mirrorKeep N n * panel P f N n)*mob n := by
  apply flip_range
  · simp [panel,prod_eq_zero (f:=fun p => atom p (f p) 0 0) h₂ (show atom 2 (f 2) 0 0=0 by simp [atom])]
  · simp [mob_zero]
  intro n hn
  rw [keep_flip hn.le,panel_mirror (Nat.sub_le N n),Nat.sub_sub_self hn.le]

theorem coupled_straight (P : Finset ℕ) (f : ℕ → ℤ) (N : ℕ) :
    coupled N mob (panel P f 0) =
    ∑ n ∈ range N,(keep N n * panel P f N n)*mob n := by
  apply sum_congr rfl
  intro n hn
  rw [panel_mirror (mem_range.mp hn).le]
  ring

theorem finite_cross (hm : MobAP) (hy : 2≤Y) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℤ, Signs f →
      |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N := by
  have hp : ∀p∈Y.primesLE,p.Prime := fun _ h => (Nat.mem_primesLE.mp h).2
  have h₂ : 2∈Y.primesLE := Nat.mem_primesLE.mpr ⟨hy,Nat.prime_two⟩
  have hd : 2 ∣ spanP Y.primesLE := dvd_trans (by decide : 2 ∣ 2^2)
    (dvd_prod_of_mem (fun p : ℕ => p^2) h₂)
  filter_upwards [periodic_mob hm (span_pos hp) he] with N hN
  intro f hf
  rw [coupled_swap _ h₂,coupled_straight]
  constructor
  · exact hN _ (fun n m e => congrArg₂ (· * ·) (mirror_period N n m (e.of_dvd hd))
      (panel_period _ _ _ n m e)) fun n => mul_abs (mirror_abs _ _) (panel_abs hf hp _ _)
  · exact hN _ (fun n m e => congrArg₂ (· * ·) (keep_period N n m (e.of_dvd hd))
      (panel_period _ _ _ n m e)) fun n => mul_abs (keep_abs _ _) (panel_abs hf hp _ _)

theorem mixed_cost (hf : Signs f) (hy : 2≤Y)
    (h : |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N) :
    |coupled N (weight f) mob| ≤ ε*N+2*(#(omitted N Y f):ℝ) ∧
    |coupled N mob (weight f)| ≤ ε*N+2*(#(omitted N Y f):ℝ) := by
  obtain ⟨h₁,h₂⟩ := h
  have e₁ := replace_left hf hy mob_abs N
  have e₂ := replace_right hf hy mob_abs N
  rw [abs_le] at h₁ h₂ e₁ e₂
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end
end ReflectedPatterns
end
