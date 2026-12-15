module

public import ReflectedPatterns

/-! # Proofs of the advertised statements -/

open Finset Real Filter
open scoped Classical Topology symmDiff
noncomputable section
namespace ReflectedPatterns
@[expose] public section

/-- The missing interval works at all multipliers. -/
theorem Results.missing {x b N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (hx : x ∈ errors N f b) : N ≤ b*x :=
  ReflectedPatterns.missing hf hx

/-- Every nonzero multiplier has at most that many preimages per residue. -/
theorem Results.pull_bound {a : ℕ} (ha : 0 < a) (N : ℕ) (A : Finset ℕ) :
    #(pull N a A) ≤ a * #A :=
  ReflectedPatterns.pull_bound ha N A

/-- Unit pullback does not increase cardinality. -/
theorem Results.unit_pull {a N : ℕ} (hu : a.Coprime N) (A : Finset ℕ) : #(pull N a A) ≤ #A :=
  ReflectedPatterns.unit_pull hu A

/-- General cocycle, without deleting singular residues. -/
theorem Results.product_cost {a : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (b N : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + a * #(errors N f b) :=
  ReflectedPatterns.product_cost hf ha b N

/-- Improved subadditivity for an invertible first factor. -/
theorem Results.unit_product {a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (hu : a.Coprime N) (b : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + #(errors N f b) :=
  ReflectedPatterns.unit_product hf hu b

/-- Pointwise transport at every multiplier, including when a is not a unit. -/
theorem Results.transport {x b a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (hx : x < N)
    (h : x ∉ errors N f a) (h' : res N b x ∉ errors N f a) :
    x ∈ errors N f b ↔ res N a x ∈ errors N f b :=
  ReflectedPatterns.transport hf ha hx h h'

/-- Symmetric difference under multiplication by a possibly noninvertible residue. -/
theorem Results.unchanged_cost {b a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (hu : b.Coprime N) :
    #((errors N f b) ∆ (pull N a (errors N f b))) ≤ 2 * #(errors N f a) :=
  ReflectedPatterns.unchanged_cost hf ha hu

/-- Dirichlet's pigeonhole principle with denominator at most b−1. -/
theorem Results.landmark {b N : ℕ} (x : ℕ) (hN : 0 < N) (hb : 2 ≤ b) :
    ∃ a ∈ Ico 1 b, b * res N a x ≤ N ∨ b*(N-res N a x) ≤ N :=
  ReflectedPatterns.landmark x hN hb

/-- Two reflections control the upper edge of the dilation problem. -/
theorem Results.edge_estimate {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(edge N f b) ≤ 2 * #(failures N f κ) :=
  ReflectedPatterns.edge_estimate hf hk hb N

/-- A singular input contributes at most once per positive quotient. -/
theorem Results.singular_count {b : ℕ} (hb : 0 < b) (N : ℕ) :
    #((Ioo 0 N).filter fun x => res N b x = 0) ≤ b-1 :=
  ReflectedPatterns.singular_count hb N

/-- A polynomial-cost recurrence for arbitrary multipliers. -/
theorem Results.short_descent {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 2 ≤ b) (N : ℕ) :
    #(errors N f b) ≤ (b-1) + ((b+1)*(∑ a ∈ Ico 1 b, #(errors N f a)) +
      b*(b-1) * #(failures N f κ)) :=
  ReflectedPatterns.short_descent hf hk hb N

/-- The square of the primorial suffices. Composite multipliers do not
need another application of the pigeonhole step. -/
theorem Results.primorial_bound {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ b^2 * (primorial b ^ 2 * (#(failures N f κ)+1)) :=
  ReflectedPatterns.primorial_bound hf hk hb N

/-- Uniform exponential cost at every total, with no coprimality condition. -/
theorem Results.exponential_descent {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ 64^b * (#(failures N f κ)+1) :=
  ReflectedPatterns.exponential_descent hf hk hb N

/-- No exceptional prime divisor means exact agreement. -/
theorem Results.clean_value {n : ℕ} {f : ℕ → ℤ} (hf : Signs f) (h : ∀ p : ℕ, p.Prime → p ∣ n → f p ≠ 1) :
    f n = L n :=
  ReflectedPatterns.clean_value hf h

/-- Two different signs and a divisibility condition in the indicator expansion. -/
theorem Results.signed_count  {s t : ℤ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (X d : ℕ) :
    4*(#(sites X d ∅ ∩ patterns (X+1) f g s t) : ℝ) =
      ((X/d:ℕ):ℝ) + s*(∑ n ∈ Ioc 0 X with d ∣ n, (f n : ℝ)) +
      t*(∑ n ∈ Ioc 0 X with d ∣ n, (g (X+1-n) : ℝ)) +
      (s:ℝ)*t*(∑ n ∈ Ioc 0 X with d ∣ n, (f n:ℝ)*g (X+1-n)) :=
  ReflectedPatterns.signed_count hf hg hs ht X d

/-- Only finitely many residues occur for a fixed step. -/
theorem Results.reflected_mean {d : ℕ} (h : Marginals) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L (X+1-n) : ℝ))/X)
      atTop (𝓝 0) :=
  ReflectedPatterns.reflected_mean h hd

/-- Any fixed finite cofactor sieve, including primes already dividing d. -/
theorem Results.sift_limit {d : ℕ} {s t : ℤ} {P : Finset ℕ} (hm : Marginals) (hr : Reflections) (hd : 0 < d)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hP : ∀ p∈P,p.Prime) :
    Tendsto (fun X : ℕ => (#(matchAt X d P s t) : ℝ)/X) atTop (𝓝 (survival P/(4*d))) :=
  ReflectedPatterns.sift_limit hm hr hd hs ht hP

/-- A bound involving only the reciprocal mass of the excluded primes. -/
theorem Results.survival_bound  {P : Finset ℕ} {M : ℝ} (hP : ∀ p∈P,p.Prime) (hM : ∑ p ∈ P, 1/(p:ℝ) ≤ M) :
    exp (-2*M) ≤ survival P :=
  ReflectedPatterns.survival_bound hP hM

/-- Once the cofactor is sifted, the reflected argument contains no
marked prime, for every valuation pattern of X+1. -/
theorem Results.separated {n p d X : ℕ} {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) (hd : d=selector (X+1) P)
    (hn : n ∈ sites X d P) (hp : p∈P) : ¬p ∣ X+1-n :=
  ReflectedPatterns.separated hP hd hn hp

/-- A prime above the cutoff is automatically coprime to the selector. -/
theorem Results.large_coprime {p Y : ℕ} (hp : p.Prime) (hy : Y<p) (f g : ℕ → ℤ) (N : ℕ) :
    p.Coprime (selector N (jointMarks f g Y)) :=
  ReflectedPatterns.large_coprime hp hy f g N

/-- Each prime costs at most a reciprocal fraction plus one rounding site. -/
theorem Results.lost_bound {d X Y : ℕ} {f : ℕ → ℤ} (h : ∀ p∈tail f X Y,p.Coprime d) (r : ℕ) :
    (#(lost f X Y d r):ℝ) ≤ X/(d:ℝ)*(∑ p∈tail f X Y,1/(p:ℝ)) + #(tail f X Y) :=
  ReflectedPatterns.lost_bound h r

/-- Tightness also forces a uniform little-o count of *all* positive primes. -/
theorem Results.negligible_count   {F : Set (ℕ → ℤ)} {ε : ℝ} (ht : Tight F) (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f∈F, (#(marks f X):ℝ) ≤ ε*X :=
  ReflectedPatterns.negligible_count ht he

/-- Finite inclusion, before any density estimates. -/
theorem Results.surgery_cover {d X Y : ℕ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g)
    (hd : d=selector (X+1) (jointMarks f g Y)) (s t : ℤ) :
    matchAt X d (jointMarks f g Y) (adjusted f d s) t ⊆ patterns (X+1) f g s t ∪
      (lost f X Y d 0 ∪ lost g X Y d (X+1)) :=
  ReflectedPatterns.surgery_cover hf hg hd s t

/-- After the cutoff is fixed the multiplier ranges over a finite set. -/
theorem Results.mask_transfer  {F : Set (ℕ → ℤ)} (hm : Marginals) (hr : Reflections) (hf : ∀ f∈F,Signs f)
    (ht : Tight F) : UniformDensity F :=
  ReflectedPatterns.mask_transfer hm hr hf ht

/-- The same extension using instead the fixed-mask inputs. -/
theorem Results.budget_density_masks {θ : ℝ} (hm : Marginals) (hp : Reflections) (hθ : θ<1) (M : ℝ) :
    UniformDensity (budget θ M) :=
  ReflectedPatterns.budget_density_masks hm hp hθ M

/-- Any finite prime panel is exact unless a missing prime contributes a
square or is an exceptional divisor. -/
theorem Results.panel_agrees {n : ℕ} {f : ℕ → ℤ} {P : Finset ℕ} (hf : Signs f) (hp : ∀p∈P,p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p∉P → ¬ p^2 ∣ n ∧ f p ≠ 1) :
    weight f n = panel P f 0 n :=
  ReflectedPatterns.panel_agrees hf hp h

/-- The error is uniform over every bounded test sharing the period. -/
theorem Results.cycles_error {m : ℕ} {u : ℕ → ℝ} (hm : 0<m) (hu : Cyclic m u) (hb : ∀ x,|u x|≤1)
    (N : ℕ) : |(∑ x∈range N,u x)-N*cyclicMean m u| ≤ 2*m :=
  ReflectedPatterns.cycles_error hm hu hb N

/-- Complete-period average by the Chinese remainder theorem. -/
theorem Results.blocks_mean  {P : Finset ℕ} (hp : ∀p∈P,p.Prime) (N : ℕ) (f g : ℕ → ℤ) :
    cyclicMean (spanP P) (fun n => ∏ p ∈ P,both N p (f p) (g p) n) =
      ∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)) :=
  ReflectedPatterns.blocks_mean hp N f g

/-- Endpoint error for the finite product including the parity rule. -/
theorem Results.blocks_error  {f g : ℕ → ℤ} {P : Finset ℕ} (hf : Signs f) (hg : Signs g) (hp : ∀p∈P,p.Prime) (h₂ : 2∈P)
    (N : ℕ) :
    |(∑ n∈range N,keep N n * panel P f 0 n * panel P g N n) -
      N*(∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)))| ≤ 2*spanP P :=
  ReflectedPatterns.blocks_error hf hg hp h₂ N

/-- Integer nonvanishing for both small primes and every orientation. -/
theorem Results.small_exact {p : ℕ} {s t : ℤ} (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1 ≤ |totalZ N p s t| :=
  ReflectedPatterns.small_exact hp hs ht N

/-- Quantitative average for each of the two exceptional small primes. -/
theorem Results.small_factor {p : ℕ} {s t : ℤ} (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1/(p:ℝ)^2 ≤ |cyclicMean (p^2) (both N p s t)| :=
  ReflectedPatterns.small_factor hp hs ht N

/-- No local hypothesis beyond primality. Small-prime signs enter independently. -/
theorem Results.absolute_local {p : ℕ} {s t : ℤ} (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-64*(charge p s + charge p t)) ≤ |cyclicMean (p^2) (both N p s t)| :=
  ReflectedPatterns.absolute_local hp hs ht N

/-- The correction to the two first-order prime costs is absolutely summable. -/
theorem Results.refined_local {p : ℕ} {s t : ℤ} (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-(charge p s + charge p t + 40/(p:ℝ)^2)) ≤ |cyclicMean (p^2) (both N p s t)| :=
  ReflectedPatterns.refined_local hp hs ht N

/-- A uniform positive lower bound on the modulus of every partial product. -/
theorem Results.product_lower {Y : ℕ} {f g : ℕ → ℤ} {M : ℝ} (hf : Signs f) (hg : Signs g)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M ≤ |∏ p∈Y.primesLE,cyclicMean (p^2) (both N p (f p) (g p))| :=
  ReflectedPatterns.product_lower hf hg h₁ h₂ N

/-- One cutoff for the whole class, valid for all prefix lengths. -/
theorem Results.omitted_small   {F : Set (ℕ → ℤ)} {ε : ℝ} (ht : Tight F) (he : 0<ε) :
    ∃ Y : ℕ, 2≤Y ∧ ∀ N, ∀ f∈F,(#(omitted N Y f):ℝ) ≤ ε*N :=
  ReflectedPatterns.omitted_small ht he

/-- Main term lower bound after removing large squares and large prime changes. -/
theorem Results.main_component {Y : ℕ} {f g : ℕ → ℤ} {M : ℝ} (hf : Signs f) (hg : Signs g) (hy : 2≤Y)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M*N ≤ |coupled N (weight f) (weight g)| +
      2*(#(omitted N Y f):ℝ) + 2*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE :=
  ReflectedPatterns.main_component hf hg hy h₁ h₂ N

/-- The unweighted reflected sum is either exactly the retained part or twice that part. -/
theorem Results.mob_half  (N : ℕ) :
    (if N%2=1 then (2:ℝ) else 1)*coupled N mob mob =
      ∑ n∈range N,mob n*mob (N-n) :=
  ReflectedPatterns.mob_half N

/-- No cancellation assumption on progressions is needed for the retained pair. -/
theorem Results.mob_kept  {ε : ℝ} (h : MobPairs) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, |coupled N mob mob| ≤ ε*N :=
  ReflectedPatterns.mob_kept h he

/-- Periodic weights paired with the Möbius function on one side. -/
theorem Results.periodic_mob {d : ℕ} {ε : ℝ} (hm : MobAP) (hd : 0<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℝ, Cyclic d u → (∀ n,|u n|≤1) →
    |∑ n∈range N,u n * mob n|≤ε*N :=
  ReflectedPatterns.periodic_mob hm hd he

/-- Both mixed terms are controlled by their periodic approximations. -/
theorem Results.mixed_cost {N Y : ℕ} {f : ℕ → ℤ} {ε : ℝ} (hf : Signs f) (hy : 2≤Y)
    (h : |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N) :
    |coupled N (weight f) mob| ≤ ε*N+2*(#(omitted N Y f):ℝ) ∧
    |coupled N mob (weight f)| ≤ ε*N+2*(#(omitted N Y f):ℝ) :=
  ReflectedPatterns.mixed_cost hf hy h

/-- A lower bound for any prescribed pattern from four coupled sums. -/
theorem Results.witness_inequality {s t : ℤ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (N : ℕ) :
    |coupled N (weight f) (weight g)| ≤ 4*(#(patterns N f g s t):ℝ) +
      |coupled N mob (weight g)| + |coupled N (weight f) mob| + |coupled N mob mob| :=
  ReflectedPatterns.witness_inequality hf hg hs ht N

/-- Finite form with all three types of error displayed separately. -/
theorem Results.density_step {N Y : ℕ} {s t : ℤ} {f g : ℕ → ℤ} {M ε : ℝ} (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (hy : 2≤Y)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M)
    (h₃ : |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N)
    (h₄ : |coupled N (panel Y.primesLE g 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE g 0)| ≤ ε*N)
    (h₅ : |coupled N mob mob| ≤ ε*N) :
    margin M*N ≤ 4*(#(patterns N f g s t):ℝ) +
      4*(#(omitted N Y f):ℝ) + 4*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE + 3*ε*N :=
  ReflectedPatterns.density_step hf hg hs ht hy h₁ h₂ h₃ h₄ h₅

/-- Quantitative transfer. The constant uses only an upper bound for
the total reciprocal mass. The threshold also uses its modulus of tightness. -/
theorem Results.explicit_transfer    {F : Set (ℕ → ℤ)} {M : ℝ} (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F)
    (hM : ∀ f∈F, ∀ Y, ∑ p∈marks f Y,1/(p:ℝ) ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈F, ∀ g∈F, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) :=
  ReflectedPatterns.explicit_transfer hm hp hf ht hM

/-- Uniform positive linear density, with functions chosen separately and
allowed to vary with the total. The analytic inputs concern only Möbius. -/
theorem Results.moebius_transfer  {F : Set (ℕ → ℤ)} (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F) : UniformDensity F :=
  ReflectedPatterns.moebius_transfer hm hp hf ht

/-- Reciprocal mass needs no change of constant. -/
theorem Results.budget_mass  {f : ℕ → ℤ} {M : ℝ} {θ : ℝ} (hθ : θ≤1) (hf : f∈budget θ M) (Y : ℕ) :
    ∑ p∈marks f Y,1/(p:ℝ) ≤ M :=
  ReflectedPatterns.budget_mass hθ hf Y

/-- Uniform tail control for the power budget. -/
theorem Results.budget_tight {θ : ℝ} (hθ : θ<1) (M : ℝ) : Tight (budget θ M) :=
  ReflectedPatterns.budget_tight hθ M

/-- The two-function extension of Theorem 1.2 with a linear lower bound. -/
theorem Results.budget_density    {θ : ℝ} (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) :=
  ReflectedPatterns.budget_density hm hp hθ M

/-- A finite-prefix power budget from the counting estimate for every θ
strictly between β and one. The geometric constant replaces partial summation. -/
theorem Results.counting_budget {θ β C : ℝ} (hb : β<θ) (ht : 0<θ) (hc : 0≤C) :
    counting β C ⊆ budget θ (C*2^β*(1-((2:ℝ)^β/2^θ))⁻¹) :=
  ReflectedPatterns.counting_budget hb ht hc

/-- Linear density under the counting formulation of Corollary 1.3. -/
theorem Results.counting_density {β C : ℝ} (hm : MobAP) (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) :=
  ReflectedPatterns.counting_density hm hp hb hb' hc

/-- Theorem 1.2 at its stated exponent, with independent perturbations. -/
theorem Results.robust    {ε : ℝ} {θ : ℝ} (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → c*(N:ℝ)^(1-ε) ≤ (#(patterns N f g s t):ℝ) :=
  ReflectedPatterns.robust hm hp hθ M he

/-- Theorem 1.1, with a linear rate simultaneously for all four target pairs. -/
theorem Results.liouville_density   (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      margin 0/8*N ≤ (#(patterns N L L s t):ℝ) :=
  ReflectedPatterns.liouville_density hm hp

/-- Theorem 1.4 with no exceptional totals after an unspecified initial segment.
In particular the exceptional set at the source threshold is eventually empty. -/
theorem Results.no_exceptions   (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) :=
  ReflectedPatterns.no_exceptions hm hp

/-- The square of the Abel sum generates the full additive self-convolution. -/
theorem Results.generating_square  {q : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1) :
    generating a q * generating a q = ∑' n : ℕ, selfSum a n*(q:ℂ)^n :=
  ReflectedPatterns.generating_square hb h h'

/-- Quantitative Abelian estimate. -/
theorem Results.abel_bound  {ε q C : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1)
    (hc : ∀ n : ℕ, ‖selfSum a n‖ ≤ C+ε*n) :
    ‖generating a q‖^2 ≤ C*(1-q)⁻¹ + ε*(q/(1-q)^2) :=
  ReflectedPatterns.abel_bound hb h h' hc

/-- Control on all powers of the exponential radius. -/
theorem Results.radial_saving  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ radius N →
      ‖generating a q‖ ≤ ε*N :=
  ReflectedPatterns.radial_saving hb ha he

/-- Cancellation after weighting by a polynomial with zero constant term. -/
theorem Results.polynomial_saving  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (P : Polynomial ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Summable (polyTerm a P N) ∧
      ‖∑' n : ℕ,polyTerm a P N n‖ ≤ ε*N :=
  ReflectedPatterns.polynomial_saving hb ha P he

/-- Cost of the transition layer for the exponential grid. -/
theorem Results.ramp_width  {δ : ℝ} (h : 0<δ) (N : ℕ) :
    (#((range N).filter fun n : ℕ => (N:ℝ)-n<δ*N):ℝ) ≤ δ*N :=
  ReflectedPatterns.ramp_width h N

/-- For any bounded complex sequence, o(n) cancellation of the additive
self-convolution implies o(N) cancellation of the ordinary prefixes. -/
theorem Results.ordinary_from_pairs  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n‖ ≤ ε*N :=
  ReflectedPatterns.ordinary_from_pairs hb ha he

/-- The same conclusion applies to every unit-modulus geometric twist. -/
theorem Results.twist_ordinary  {z : ℂ} {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hz : ‖z‖=1) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n*z^n‖ ≤ ε*N :=
  ReflectedPatterns.twist_ordinary hb ha hz he

/-- General Tauberian corollary. The single sequence need not be multiplicative. -/
theorem Results.residue_from_pairs {d r : ℕ} {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hd : 0<d) (hr : r<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N with n%d=r,a n‖ ≤ ε*N :=
  ReflectedPatterns.residue_from_pairs hb ha hd hr he

/-- Möbius marginal cancellation in every fixed residue class follows from the unrestricted pair estimate. -/
theorem Results.mob_AP_of_pairs  (h : MobPairs) : MobAP :=
  ReflectedPatterns.mob_AP_of_pairs h

/-- A single, unrestricted asymptotic statement about Möbius suffices for
uniform linear lower bounds on independent tight perturbations. -/
theorem Results.single_input  {F : Set (ℕ → ℤ)} (hp : MobPairs) (hf : ∀ f∈F,Signs f) (ht : Tight F) :
    UniformDensity F :=
  ReflectedPatterns.single_input hp hf ht

/-- Source Theorems 1.1 and 1.2 and a simultaneous extension with a linear rate. -/
theorem Results.single_budget    {θ : ℝ} (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) :=
  ReflectedPatterns.single_budget hp hθ M

/-- The single-input form of Corollary 1.3. -/
theorem Results.single_counting {β C : ℝ} (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) :=
  ReflectedPatterns.single_counting hp hb hb' hc

/-- The single-input form of the strengthened Theorem 1.4. -/
theorem Results.single_prime   (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) :=
  ReflectedPatterns.single_prime hp

/-- Extension of any finite prescription to completely multiplicative signs. -/
theorem Results.switch_signs  (S : Finset ℕ) : Signs (switch S) :=
  ReflectedPatterns.switch_signs S

/-- Evaluation at primes. -/
theorem Results.switch_prime {q : ℕ} (S : Finset ℕ) (hq : q.Prime) :
    switch S q = if q∈S then 1 else -1 :=
  ReflectedPatterns.switch_prime S hq

/-- The prescription extends the quadratic character on the entire open interval. -/
theorem Results.switch_lt {p n : ℕ} [Fact p.Prime] (hn : 0<n) (h : n<p) :
    switch (residues p) n = legendreSym p n :=
  ReflectedPatterns.switch_lt hn h

/-- One of two patterns with left sign plus is absent, already at the modulus. -/
theorem Results.switch_misses  (p : ℕ) [Fact p.Prime] :
    ∃ t : ℤ, (t=1 ∨ t= -1) ∧ patterns p (switch (residues p)) (switch (residues p)) 1 t = ∅ :=
  ReflectedPatterns.switch_misses p

/-- Proposition 11.1, including the exact threshold implication. -/
theorem Results.necessary  (he : Endpoint) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [Fact N.Prime], M < ∑ q∈residues N,1/(q:ℝ) :=
  ReflectedPatterns.necessary he M

end
end ReflectedPatterns
end
