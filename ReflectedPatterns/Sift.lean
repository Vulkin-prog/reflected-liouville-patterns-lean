module

public import ReflectedPatterns.Expansion

/-! # Sifting the cofactor using only divisibility tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace ReflectedPatterns
@[expose] public section

variable {x m n p q d a r X Y D : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {P : Finset ℕ}
variable {F : Set (ℕ → ℤ)} {M ε δ ρ : ℝ}

/-- Local density on the cofactor, independent of the common multiplier. -/
def survival (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

theorem sites_sieve (hd : 0 < d) (hp : p.Prime) (hu : p∉P) (hP : ∀ q∈P,q.Prime)
    (X : ℕ) : sites X (d*p) P = (sites X d P).filter (fun n => d*p ∣ n) := by
  ext n
  rw [mem_sites,mem_filter,mem_sites]
  constructor
  · rintro ⟨hn,h,h'⟩
    refine ⟨⟨hn,dvd_trans (dvd_mul_right _ _) h,?_⟩,h⟩
    intro q hq hqd
    obtain ⟨m,rfl⟩ := h
    have co : q.Coprime p := (Nat.coprime_primes (hP q hq) hp).mpr
      (fun he => hu (he ▸ hq))
    rw [mul_assoc] at hqd
    exact h' q hq (Nat.mul_dvd_mul_left _ (co.dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hd hqd)))
  · rintro ⟨⟨hn,_,h'⟩,h⟩
    refine ⟨hn,h,fun q hq hdq => h' q hq ?_⟩
    apply dvd_trans _ hdq
    exact Nat.mul_dvd_mul_right (dvd_mul_right _ _) _

theorem match_split (hd : 0 < d) (hp : p.Prime) (hu : p∉P) (hP : ∀ q∈P,q.Prime)
    (X : ℕ) (s t : ℤ) :
    (#(matchAt X d (insert p P) s t) : ℝ) =
      #(matchAt X d P s t) - (#(matchAt X (d*p) P s t):ℝ) := by
  have he : matchAt X d (insert p P) s t =
      matchAt X d P s t \ matchAt X (d*p) P s t := by
    unfold matchAt
    rw [sites_sieve hd hp hu hP]
    ext n
    rw [Finset.mem_sdiff]
    simp only [mem_inter,mem_filter,mem_sites,forall_mem_insert]
    tauto
  have hs : matchAt X (d*p) P s t ⊆ matchAt X d P s t := by
    unfold matchAt
    rw [sites_sieve hd hp hu hP]
    exact inter_subset_inter (filter_subset _ _) (Subset.refl _)
  rw [he,eq_sub_iff_add_eq,←Nat.cast_add,card_sdiff_add_card_eq_card hs]

/-- Any fixed finite cofactor sieve, including primes already dividing d. -/
theorem sift_limit (hm : Marginals) (hr : Reflections) (hd : 0 < d)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hP : ∀ p∈P,p.Prime) :
    Tendsto (fun X : ℕ => (#(matchAt X d P s t) : ℝ)/X) atTop (𝓝 (survival P/(4*d))) := by
  induction P using Finset.induction_on generalizing d with
  | empty => simpa [survival] using unsifted_limit hm hr hd hs ht
  | @insert p P hu ih =>
    have hp := hP p (mem_insert_self p P)
    have hP' := fun q hq => hP q (mem_insert_of_mem hq)
    have h := (ih hd hP').sub (ih (Nat.mul_pos hd hp.pos) hP')
    have hlim : survival (insert p P) / (4*d) =
        survival P / (4*d) - survival P / (4*(↑(d*p:ℕ):ℝ)) := by
      unfold survival
      rw [prod_insert hu, Nat.cast_mul]
      have := hp.pos
      field_simp
    rw [hlim]
    apply h.congr'
    filter_upwards with X
    rw [match_split hd hp hu hP',sub_div]

end
end ReflectedPatterns
end
