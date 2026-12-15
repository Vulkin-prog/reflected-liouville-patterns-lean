module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Reflected signs from an unrestricted Möbius convolution

The independent statement file uses Mathlib only.
-/

open Finset Real Filter
open scoped Classical Topology symmDiff
noncomputable section
namespace ReflectedPatterns
@[expose] public section

/-- Only the extension to zero is a convention. -/
def Signs (f : ℕ → ℤ) : Prop :=
  f 0 = 0 ∧ (∀ x, 0 < x → f x = 1 ∨ f x = -1) ∧ ∀ a b, f (a*b) = f a * f b

/-- Least nonnegative residue, with the multiplier unreduced. -/
def res (N a x : ℕ) : ℕ := a*x % N

/-- Singular residues count as errors for every positive input. -/
def errors (N : ℕ) (f : ℕ → ℤ) (a : ℕ) : Finset ℕ :=
  (range N).filter fun x => f (res N a x) ≠ f a * f x

/-- Reflection errors against a prescribed orientation. -/
def failures (N : ℕ) (f : ℕ → ℤ) (κ : ℤ) : Finset ℕ :=
  (Ioo 0 N).filter fun x => f (N-x) ≠ κ * f x

/-- Pullback between full residue intervals. -/
def pull (N a : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (range N).filter fun x => res N a x ∈ A

/-- The end intervals with singular images removed. -/
def edge (N : ℕ) (f : ℕ → ℤ) (b : ℕ) :=
  (errors N f b).filter fun y => res N b y ≠ 0 ∧ (b*y ≤ N ∨ b*(N-y) ≤ N)

/-- The price of using the multiplier a as a witness. -/
def toll (N : ℕ) (f : ℕ → ℤ) (b a : ℕ) :=
  (errors N f a ∪ pull N b (errors N f a)) ∪ pull N a (edge N f b)

/-- Mathlib's zero-extended Liouville function. -/
def L (n : ℕ) : ℤ := ArithmeticFunction.liouville n

/-- Sites n = d m with m avoiding every prime in P. The total is X+1. -/
def sites (X d : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Ioc 0 X).filter fun n => d ∣ n ∧ ∀ p ∈ P, ¬ d*p ∣ n

/-- Ordered sign patterns, indexed by the total. -/
def patterns (N : ℕ) (f g : ℕ → ℤ) (s t : ℤ) : Finset ℕ :=
  (Ioo 0 N).filter fun n => f n = s ∧ g (N-n) = t

/-- Sifted Liouville counts. -/
def matchAt (X d : ℕ) (P : Finset ℕ) (s t : ℤ) :=
  sites X d P ∩ patterns (X+1) L L s t

/-- Fixed-progression marginal means. -/
def Marginals : Prop := ∀ d : ℕ, 0 < d → ∀ r : ℕ, r < d →
  Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with n%d=r, (L n : ℝ))/X) atTop (𝓝 0)

/-- Fixed divisibility masks only. No uniformity in d. -/
def Reflections : Prop := ∀ d : ℕ, 0 < d →
  Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L n : ℝ)*L (X+1-n))/X) atTop (𝓝 0)

/-- Uniform tightness of the reciprocal prime mass. -/
def Tight (F : Set (ℕ → ℤ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Y : ℕ, ∀ f ∈ F, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ f p = 1 ∧ Y < p) → ∑ p ∈ P, 1/(p:ℝ) ≤ ε

/-- Linear lower bound simultaneous in the two sign functions and the two targets. -/
def UniformDensity (F : Set (ℕ → ℤ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ f ∈ F, ∀ g ∈ F, ∀ s t : ℤ,
    (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → c*N ≤ (#(patterns N f g s t) : ℝ)

/-- Local density on the cofactor, independent of the common multiplier. -/
def survival (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-1/(p:ℝ))

/-- The multiplier uses exactly the marked primes not dividing the total. -/
def selector (N : ℕ) (P : Finset ℕ) := ∏ p ∈ P with ¬p ∣ N, p

/-- A bound independent of the total and both functions. -/
def ceilingD (Y : ℕ) := ∏ p ∈ Ioc 0 Y, p

/-- Marked primes of one function through Y. -/
def marks (f : ℕ → ℤ) (Y : ℕ) := (Ioc 0 Y).filter fun p => p.Prime ∧ f p=1

/-- The union of the two sets of small exceptional primes. -/
def jointMarks (f g : ℕ → ℤ) (Y : ℕ) := marks f Y ∪ marks g Y

/-- One residue obstruction along d-divisible sites. -/
def hit (X d r p : ℕ) := (Ioc 0 X).filter fun n => d ∣ n ∧ n%p = r%p

/-- Positive primes beyond the initial panel through the terminal argument. -/
def tail (f : ℕ → ℤ) (X Y : ℕ) := (marks f X).filter (fun p => Y<p)

/-- All tail obstructions at either endpoint, with r=0 or r=X+1. -/
def lost (f : ℕ → ℤ) (X Y d r : ℕ) := (tail f X Y).biUnion (hit X d r)

/-- Target in the unperturbed left coordinate. -/
def adjusted (f : ℕ → ℤ) (d : ℕ) (s : ℤ) := L d * (f d * s)

/-- Möbius sign, with its zero at zero. -/
def mob (n : ℕ) : ℝ := ArithmeticFunction.moebius n

/-- The two analytic inputs, separated for independent checking. -/
def MobAP : Prop := ∀ d : ℕ, 0<d → ∀ r : ℕ, r<d → ∀ ε : ℝ, 0<ε →
  ∀ᶠ N : ℕ in atTop, |∑ n ∈ range N with n%d=r,mob n| ≤ ε*N

/-- Unrestricted, unweighted binary reflection, no fixed progressions. -/
def MobPairs : Prop := ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop,
  |∑ n ∈ range N, mob n * mob (N-n)| ≤ ε*N

/-- Keep all even totals intact. At odd totals keep only the even first argument. -/
def keep (N n : ℕ) : ℝ := if N%2=1 ∧ n%2=1 then 0 else 1

/-- Periodic local factor at the difference between n and r. -/
def atom (p : ℕ) (s : ℤ) (r n : ℕ) : ℝ :=
  if n%(p^2)=r%(p^2) then 0 else if n%p=r%p then -(s:ℝ) else 1

/-- A finite product of local factors. -/
def panel (P : Finset ℕ) (f : ℕ → ℤ) (r n : ℕ) : ℝ :=
  ∏ p∈P, atom p (f p) r n

/-- Full signed squarefree weight. -/
def weight (f : ℕ → ℤ) (n : ℕ) := mob n * f n

/-- Joint local factor with parity selection only at 2. -/
def both (N p : ℕ) (s t : ℤ) (n : ℕ) : ℝ :=
  (if p=2 then keep N n else 1) * atom p s 0 n * atom p t N n

/-- Full square period of a finite prime panel. -/
def spanP (P : Finset ℕ) : ℕ := ∏ p∈P,p^2

/-- Congruence-invariance of a test. -/
def Cyclic (q : ℕ) (u : ℕ → ℝ) := ∀ n m : ℕ, n ≡ m [MOD q] → u n=u m

/-- Mean on a complete period. -/
def cyclicMean (q : ℕ) (u : ℕ → ℝ) := (∑ n ∈ range q,u n)/q

/-- Integer version of the local weight, for exact reductions. -/
def localZ (p : ℕ) (s : ℤ) (r n : ℕ) : ℤ :=
  if n%(p^2)=r%(p^2) then 0 else if n%p=r%p then -s else 1

/-- Local numerator over a full prime square period. -/
def totalZ (N p : ℕ) (s t : ℤ) : ℤ :=
  ∑ n ∈ range (p^2), (if p=2 ∧ N%2=1 ∧ n%2=1 then 0 else 1) *
    localZ p s 0 n * localZ p t N n

/-- Charge one square and two units per multiple of a marked prime. -/
def charge (p : ℕ) (s : ℤ) : ℝ := 1/(p:ℝ)^2 + (if s=1 then 2/(p:ℝ) else 0)

/-- A convenient finite constant independent of the functions. -/
def squareMass : ℝ := ∑' n : ℕ, if n.Prime then 1/(n:ℝ)^2 else 0

/-- A deliberately conservative positive lower bound. -/
def margin (M : ℝ) := exp (-(42*squareMass + 4*M))

/-- Positions at which a modulus occurs. -/
def multiples (N d : ℕ) := (Ioc 0 N).filter (fun n => d∣n)

/-- Union of large square and large exceptional prime multiples. -/
def omitted (N Y : ℕ) (f : ℕ → ℤ) :=
  ((N.primesLE.filter (fun p => Y<p)).biUnion (fun p => multiples N (p^2))) ∪
    (tail f N Y).biUnion (multiples N)

/-- Weighted reflected sum over n=0,…,N−1. -/
def coupled (N : ℕ) (u v : ℕ → ℝ) :=
  ∑ n∈range N, keep N n * u n * v (N-n)

/-- A coefficient bounded by four, supported on the prescribed pattern. -/
def detector (f : ℕ → ℤ) (s : ℤ) (n : ℕ) := weight f n + s*mob n

/-- The selector in the reflected coordinate. -/
def mirrorKeep (N n : ℕ) : ℝ := if N%2=1 ∧ n%2=0 then 0 else 1

/-- The power budget in nonnegative finite-prefix form. -/
def budget (θ M : ℝ) : Set (ℕ → ℤ) :=
  { f | Signs f ∧ ∀ Y : ℕ, ∑ p∈marks f Y, 1/(p:ℝ)^θ ≤ M }

/-- Exceptional-prime upper counts, with integer endpoints. -/
def counting (β C : ℝ) : Set (ℕ → ℤ) :=
  { f | Signs f ∧ ∀ X : ℕ, 2 ≤ X → (#(marks f X):ℝ) ≤ C*(X:ℝ)^β }

/-- The minority product population, expressed directly as the smaller of
the two populations. -/
def minority (N : ℕ) (f : ℕ → ℤ) :=
  min (#(failures N f 1)) (#(failures N f (-1)))

/-- Ordinary additive convolution, with both endpoints included. -/
def selfSum (a : ℕ → ℂ) (n : ℕ) := ∑ j∈range (n+1),a j*a (n-j)

/-- Uniformity is in the integer total, with no twisting assumption. -/
def SmallPairs (a : ℕ → ℂ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, ‖selfSum a n‖ ≤ ε*n

/-- A damped ordinary generating function. -/
def generating (a : ℕ → ℂ) (q : ℝ) := ∑' n : ℕ,a n*(q:ℂ)^n

/-- The cutoff N corresponds to the argument exp(−1). -/
def radius (N : ℕ) := exp (-(1/(N:ℝ)))

/-- The extra x makes the approximation error summable. -/
def polyTerm (a : ℕ → ℂ) (P : Polynomial ℝ) (N n : ℕ) : ℂ :=
  a n * ((radius N ^ n * P.eval (radius N ^ n) : ℝ) : ℂ)

/-- Ramp rising immediately above exp(−1). -/
def ramp (δ y : ℝ) := min 1 (max 0 ((exp 1*y-1)/δ))

/-- Divide the ramp by its input away from zero. -/
def profile (δ y : ℝ) := ramp δ y / max (exp (-1)) y

/-- Sequence after smoothing the sharp cutoff. -/
def rampTerm (a : ℕ → ℂ) (δ : ℝ) (N n : ℕ) := a n * (ramp δ (radius N^n) : ℂ)

/-- Residue primes strictly below the modulus. -/
def residues (p : ℕ) [Fact p.Prime] :=
  (Ioo 0 p).filter fun (q : ℕ) => q.Prime ∧ legendreSym p q = 1

/-- Prescribe the positive prime values by a finite set. -/
def switch (S : Finset ℕ) (n : ℕ) : ℤ :=
  if n=0 then 0 else (n.primeFactorsList.map (fun q => if q∈S then (1:ℤ) else -1)).prod

/-- Existence of all patterns in every fixed reciprocal budget. -/
def Endpoint : Prop := ∀ M : ℝ, 0<M → ∀ᶠ N : ℕ in atTop, ∀ f∈budget 1 M,
    ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → (patterns N f f s t).Nonempty

/-- The missing interval works at all multipliers. -/
theorem Results.missing {x b N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (hx : x ∈ errors N f b) : N ≤ b*x := by sorry

/-- Every nonzero multiplier has at most that many preimages per residue. -/
theorem Results.pull_bound {a : ℕ} (ha : 0 < a) (N : ℕ) (A : Finset ℕ) :
    #(pull N a A) ≤ a * #A := by sorry

/-- Unit pullback does not increase cardinality. -/
theorem Results.unit_pull {a N : ℕ} (hu : a.Coprime N) (A : Finset ℕ) : #(pull N a A) ≤ #A := by sorry

/-- General cocycle, without deleting singular residues. -/
theorem Results.product_cost {a : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (b N : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + a * #(errors N f b) := by sorry

/-- Improved subadditivity for an invertible first factor. -/
theorem Results.unit_product {a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (hu : a.Coprime N) (b : ℕ) :
    #(errors N f (a*b)) ≤ #(errors N f a) + #(errors N f b) := by sorry

/-- Pointwise transport at every multiplier, including when a is not a unit. -/
theorem Results.transport {x b a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (hx : x < N)
    (h : x ∉ errors N f a) (h' : res N b x ∉ errors N f a) :
    x ∈ errors N f b ↔ res N a x ∈ errors N f b := by sorry

/-- Symmetric difference under multiplication by a possibly noninvertible residue. -/
theorem Results.unchanged_cost {b a N : ℕ} {f : ℕ → ℤ} (hf : Signs f) (ha : 0 < a) (hu : b.Coprime N) :
    #((errors N f b) ∆ (pull N a (errors N f b))) ≤ 2 * #(errors N f a) := by sorry

/-- Dirichlet's pigeonhole principle with denominator at most b−1. -/
theorem Results.landmark {b N : ℕ} (x : ℕ) (hN : 0 < N) (hb : 2 ≤ b) :
    ∃ a ∈ Ico 1 b, b * res N a x ≤ N ∨ b*(N-res N a x) ≤ N := by sorry

/-- Two reflections control the upper edge of the dilation problem. -/
theorem Results.edge_estimate {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(edge N f b) ≤ 2 * #(failures N f κ) := by sorry

/-- A singular input contributes at most once per positive quotient. -/
theorem Results.singular_count {b : ℕ} (hb : 0 < b) (N : ℕ) :
    #((Ioo 0 N).filter fun x => res N b x = 0) ≤ b-1 := by sorry

/-- A polynomial-cost recurrence for arbitrary multipliers. -/
theorem Results.short_descent {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 2 ≤ b) (N : ℕ) :
    #(errors N f b) ≤ (b-1) + ((b+1)*(∑ a ∈ Ico 1 b, #(errors N f a)) +
      b*(b-1) * #(failures N f κ)) := by sorry

/-- The square of the primorial suffices. Composite multipliers do not
need another application of the pigeonhole step. -/
theorem Results.primorial_bound {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ b^2 * (primorial b ^ 2 * (#(failures N f κ)+1)) := by sorry

/-- Uniform exponential cost at every total, with no coprimality condition. -/
theorem Results.exponential_descent {b : ℕ} {κ : ℤ} {f : ℕ → ℤ} (hf : Signs f) (hk : κ=1 ∨ κ= -1) (hb : 0 < b) (N : ℕ) :
    #(errors N f b) ≤ 64^b * (#(failures N f κ)+1) := by sorry

/-- No exceptional prime divisor means exact agreement. -/
theorem Results.clean_value {n : ℕ} {f : ℕ → ℤ} (hf : Signs f) (h : ∀ p : ℕ, p.Prime → p ∣ n → f p ≠ 1) :
    f n = L n := by sorry

/-- Two different signs and a divisibility condition in the indicator expansion. -/
theorem Results.signed_count  {s t : ℤ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (X d : ℕ) :
    4*(#(sites X d ∅ ∩ patterns (X+1) f g s t) : ℝ) =
      ((X/d:ℕ):ℝ) + s*(∑ n ∈ Ioc 0 X with d ∣ n, (f n : ℝ)) +
      t*(∑ n ∈ Ioc 0 X with d ∣ n, (g (X+1-n) : ℝ)) +
      (s:ℝ)*t*(∑ n ∈ Ioc 0 X with d ∣ n, (f n:ℝ)*g (X+1-n)) := by sorry

/-- Only finitely many residues occur for a fixed step. -/
theorem Results.reflected_mean {d : ℕ} (h : Marginals) (hd : 0 < d) :
    Tendsto (fun X : ℕ => (∑ n ∈ Ioc 0 X with d ∣ n, (L (X+1-n) : ℝ))/X)
      atTop (𝓝 0) := by sorry

/-- Any fixed finite cofactor sieve, including primes already dividing d. -/
theorem Results.sift_limit {d : ℕ} {s t : ℤ} {P : Finset ℕ} (hm : Marginals) (hr : Reflections) (hd : 0 < d)
    (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (hP : ∀ p∈P,p.Prime) :
    Tendsto (fun X : ℕ => (#(matchAt X d P s t) : ℝ)/X) atTop (𝓝 (survival P/(4*d))) := by sorry

/-- A bound involving only the reciprocal mass of the excluded primes. -/
theorem Results.survival_bound  {P : Finset ℕ} {M : ℝ} (hP : ∀ p∈P,p.Prime) (hM : ∑ p ∈ P, 1/(p:ℝ) ≤ M) :
    exp (-2*M) ≤ survival P := by sorry

/-- Once the cofactor is sifted, the reflected argument contains no
marked prime, for every valuation pattern of X+1. -/
theorem Results.separated {n p d X : ℕ} {P : Finset ℕ} (hP : ∀ q∈P,q.Prime) (hd : d=selector (X+1) P)
    (hn : n ∈ sites X d P) (hp : p∈P) : ¬p ∣ X+1-n := by sorry

/-- A prime above the cutoff is automatically coprime to the selector. -/
theorem Results.large_coprime {p Y : ℕ} (hp : p.Prime) (hy : Y<p) (f g : ℕ → ℤ) (N : ℕ) :
    p.Coprime (selector N (jointMarks f g Y)) := by sorry

/-- Each prime costs at most a reciprocal fraction plus one rounding site. -/
theorem Results.lost_bound {d X Y : ℕ} {f : ℕ → ℤ} (h : ∀ p∈tail f X Y,p.Coprime d) (r : ℕ) :
    (#(lost f X Y d r):ℝ) ≤ X/(d:ℝ)*(∑ p∈tail f X Y,1/(p:ℝ)) + #(tail f X Y) := by sorry

/-- Tightness also forces a uniform little-o count of *all* positive primes. -/
theorem Results.negligible_count   {F : Set (ℕ → ℤ)} {ε : ℝ} (ht : Tight F) (he : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f∈F, (#(marks f X):ℝ) ≤ ε*X := by sorry

/-- Finite inclusion, before any density estimates. -/
theorem Results.surgery_cover {d X Y : ℕ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g)
    (hd : d=selector (X+1) (jointMarks f g Y)) (s t : ℤ) :
    matchAt X d (jointMarks f g Y) (adjusted f d s) t ⊆ patterns (X+1) f g s t ∪
      (lost f X Y d 0 ∪ lost g X Y d (X+1)) := by sorry

/-- After the cutoff is fixed the multiplier ranges over a finite set. -/
theorem Results.mask_transfer  {F : Set (ℕ → ℤ)} (hm : Marginals) (hr : Reflections) (hf : ∀ f∈F,Signs f)
    (ht : Tight F) : UniformDensity F := by sorry

/-- The same extension using instead the fixed-mask inputs. -/
theorem Results.budget_density_masks {θ : ℝ} (hm : Marginals) (hp : Reflections) (hθ : θ<1) (M : ℝ) :
    UniformDensity (budget θ M) := by sorry

/-- Any finite prime panel is exact unless a missing prime contributes a
square or is an exceptional divisor. -/
theorem Results.panel_agrees {n : ℕ} {f : ℕ → ℤ} {P : Finset ℕ} (hf : Signs f) (hp : ∀p∈P,p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p∉P → ¬ p^2 ∣ n ∧ f p ≠ 1) :
    weight f n = panel P f 0 n := by sorry

/-- The error is uniform over every bounded test sharing the period. -/
theorem Results.cycles_error {m : ℕ} {u : ℕ → ℝ} (hm : 0<m) (hu : Cyclic m u) (hb : ∀ x,|u x|≤1)
    (N : ℕ) : |(∑ x∈range N,u x)-N*cyclicMean m u| ≤ 2*m := by sorry

/-- Complete-period average by the Chinese remainder theorem. -/
theorem Results.blocks_mean  {P : Finset ℕ} (hp : ∀p∈P,p.Prime) (N : ℕ) (f g : ℕ → ℤ) :
    cyclicMean (spanP P) (fun n => ∏ p ∈ P,both N p (f p) (g p) n) =
      ∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)) := by sorry

/-- Endpoint error for the finite product including the parity rule. -/
theorem Results.blocks_error  {f g : ℕ → ℤ} {P : Finset ℕ} (hf : Signs f) (hg : Signs g) (hp : ∀p∈P,p.Prime) (h₂ : 2∈P)
    (N : ℕ) :
    |(∑ n∈range N,keep N n * panel P f 0 n * panel P g N n) -
      N*(∏ p∈P,cyclicMean (p^2) (both N p (f p) (g p)))| ≤ 2*spanP P := by sorry

/-- Integer nonvanishing for both small primes and every orientation. -/
theorem Results.small_exact {p : ℕ} {s t : ℤ} (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1 ≤ |totalZ N p s t| := by sorry

/-- Quantitative average for each of the two exceptional small primes. -/
theorem Results.small_factor {p : ℕ} {s t : ℤ} (hp : p=2 ∨ p=3) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    1/(p:ℝ)^2 ≤ |cyclicMean (p^2) (both N p s t)| := by sorry

/-- No local hypothesis beyond primality. Small-prime signs enter independently. -/
theorem Results.absolute_local {p : ℕ} {s t : ℤ} (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-64*(charge p s + charge p t)) ≤ |cyclicMean (p^2) (both N p s t)| := by sorry

/-- The correction to the two first-order prime costs is absolutely summable. -/
theorem Results.refined_local {p : ℕ} {s t : ℤ} (hp : p.Prime) (hs : s=1 ∨ s= -1) (ht : t=1 ∨ t= -1) (N : ℕ) :
    exp (-(charge p s + charge p t + 40/(p:ℝ)^2)) ≤ |cyclicMean (p^2) (both N p s t)| := by sorry

/-- A uniform positive lower bound on the modulus of every partial product. -/
theorem Results.product_lower {Y : ℕ} {f g : ℕ → ℤ} {M : ℝ} (hf : Signs f) (hg : Signs g)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M ≤ |∏ p∈Y.primesLE,cyclicMean (p^2) (both N p (f p) (g p))| := by sorry

/-- One cutoff for the whole class, valid for all prefix lengths. -/
theorem Results.omitted_small   {F : Set (ℕ → ℤ)} {ε : ℝ} (ht : Tight F) (he : 0<ε) :
    ∃ Y : ℕ, 2≤Y ∧ ∀ N, ∀ f∈F,(#(omitted N Y f):ℝ) ≤ ε*N := by sorry

/-- Main term lower bound after removing large squares and large prime changes. -/
theorem Results.main_component {Y : ℕ} {f g : ℕ → ℤ} {M : ℝ} (hf : Signs f) (hg : Signs g) (hy : 2≤Y)
    (h₁ : ∑ p∈marks f Y,1/(p:ℝ) ≤ M) (h₂ : ∑ p∈marks g Y,1/(p:ℝ) ≤ M) (N : ℕ) :
    margin M*N ≤ |coupled N (weight f) (weight g)| +
      2*(#(omitted N Y f):ℝ) + 2*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE := by sorry

/-- The unweighted reflected sum is either exactly the retained part or twice that part. -/
theorem Results.mob_half  (N : ℕ) :
    (if N%2=1 then (2:ℝ) else 1)*coupled N mob mob =
      ∑ n∈range N,mob n*mob (N-n) := by sorry

/-- No cancellation assumption on progressions is needed for the retained pair. -/
theorem Results.mob_kept  {ε : ℝ} (h : MobPairs) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, |coupled N mob mob| ≤ ε*N := by sorry

/-- Periodic weights paired with the Möbius function on one side. -/
theorem Results.periodic_mob {d : ℕ} {ε : ℝ} (hm : MobAP) (hd : 0<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u : ℕ → ℝ, Cyclic d u → (∀ n,|u n|≤1) →
    |∑ n∈range N,u n * mob n|≤ε*N := by sorry

/-- Both mixed terms are controlled by their periodic approximations. -/
theorem Results.mixed_cost {N Y : ℕ} {f : ℕ → ℤ} {ε : ℝ} (hf : Signs f) (hy : 2≤Y)
    (h : |coupled N (panel Y.primesLE f 0) mob| ≤ ε*N ∧
      |coupled N mob (panel Y.primesLE f 0)| ≤ ε*N) :
    |coupled N (weight f) mob| ≤ ε*N+2*(#(omitted N Y f):ℝ) ∧
    |coupled N mob (weight f)| ≤ ε*N+2*(#(omitted N Y f):ℝ) := by sorry

/-- A lower bound for any prescribed pattern from four coupled sums. -/
theorem Results.witness_inequality {s t : ℤ} {f g : ℕ → ℤ} (hf : Signs f) (hg : Signs g) (hs : s=1 ∨ s= -1)
    (ht : t=1 ∨ t= -1) (N : ℕ) :
    |coupled N (weight f) (weight g)| ≤ 4*(#(patterns N f g s t):ℝ) +
      |coupled N mob (weight g)| + |coupled N (weight f) mob| + |coupled N mob mob| := by sorry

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
      4*(#(omitted N Y f):ℝ) + 4*(#(omitted N Y g):ℝ) + 2*spanP Y.primesLE + 3*ε*N := by sorry

/-- Quantitative transfer. The constant uses only an upper bound for
the total reciprocal mass. The threshold also uses its modulus of tightness. -/
theorem Results.explicit_transfer    {F : Set (ℕ → ℤ)} {M : ℝ} (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F)
    (hM : ∀ f∈F, ∀ Y, ∑ p∈marks f Y,1/(p:ℝ) ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈F, ∀ g∈F, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) := by sorry

/-- Uniform positive linear density, with functions chosen separately and
allowed to vary with the total. The analytic inputs concern only Möbius. -/
theorem Results.moebius_transfer  {F : Set (ℕ → ℤ)} (hm : MobAP) (hp : MobPairs)
    (hf : ∀ f∈F,Signs f) (ht : Tight F) : UniformDensity F := by sorry

/-- Reciprocal mass needs no change of constant. -/
theorem Results.budget_mass  {f : ℕ → ℤ} {M : ℝ} {θ : ℝ} (hθ : θ≤1) (hf : f∈budget θ M) (Y : ℕ) :
    ∑ p∈marks f Y,1/(p:ℝ) ≤ M := by sorry

/-- Uniform tail control for the power budget. -/
theorem Results.budget_tight {θ : ℝ} (hθ : θ<1) (M : ℝ) : Tight (budget θ M) := by sorry

/-- The two-function extension of Theorem 1.2 with a linear lower bound. -/
theorem Results.budget_density    {θ : ℝ} (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) := by sorry

/-- A finite-prefix power budget from the counting estimate for every θ
strictly between β and one. The geometric constant replaces partial summation. -/
theorem Results.counting_budget {θ β C : ℝ} (hb : β<θ) (ht : 0<θ) (hc : 0≤C) :
    counting β C ⊆ budget θ (C*2^β*(1-((2:ℝ)^β/2^θ))⁻¹) := by sorry

/-- Linear density under the counting formulation of Corollary 1.3. -/
theorem Results.counting_density {β C : ℝ} (hm : MobAP) (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) := by sorry

/-- Theorem 1.2 at its stated exponent, with independent perturbations. -/
theorem Results.robust    {ε : ℝ} {θ : ℝ} (hm : MobAP) (hp : MobPairs) (hθ : θ<1) (M : ℝ) (he : 0<ε) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → c*(N:ℝ)^(1-ε) ≤ (#(patterns N f g s t):ℝ) := by sorry

/-- Theorem 1.1, with a linear rate simultaneously for all four target pairs. -/
theorem Results.liouville_density   (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
      margin 0/8*N ≤ (#(patterns N L L s t):ℝ) := by sorry

/-- Theorem 1.4 with no exceptional totals after an unspecified initial segment.
In particular the exceptional set at the source threshold is eventually empty. -/
theorem Results.no_exceptions   (hm : MobAP) (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) := by sorry

/-- The square of the Abel sum generates the full additive self-convolution. -/
theorem Results.generating_square  {q : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1) :
    generating a q * generating a q = ∑' n : ℕ, selfSum a n*(q:ℂ)^n := by sorry

/-- Quantitative Abelian estimate. -/
theorem Results.abel_bound  {ε q C : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (h : 0≤q) (h' : q<1)
    (hc : ∀ n : ℕ, ‖selfSum a n‖ ≤ C+ε*n) :
    ‖generating a q‖^2 ≤ C*(1-q)⁻¹ + ε*(q/(1-q)^2) := by sorry

/-- Control on all powers of the exponential radius. -/
theorem Results.radial_saving  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ radius N →
      ‖generating a q‖ ≤ ε*N := by sorry

/-- Cancellation after weighting by a polynomial with zero constant term. -/
theorem Results.polynomial_saving  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (P : Polynomial ℝ) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Summable (polyTerm a P N) ∧
      ‖∑' n : ℕ,polyTerm a P N n‖ ≤ ε*N := by sorry

/-- Cost of the transition layer for the exponential grid. -/
theorem Results.ramp_width  {δ : ℝ} (h : 0<δ) (N : ℕ) :
    (#((range N).filter fun n : ℕ => (N:ℝ)-n<δ*N):ℝ) ≤ δ*N := by sorry

/-- For any bounded complex sequence, o(n) cancellation of the additive
self-convolution implies o(N) cancellation of the ordinary prefixes. -/
theorem Results.ordinary_from_pairs  {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n‖ ≤ ε*N := by sorry

/-- The same conclusion applies to every unit-modulus geometric twist. -/
theorem Results.twist_ordinary  {z : ℂ} {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hz : ‖z‖=1) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N,a n*z^n‖ ≤ ε*N := by sorry

/-- General Tauberian corollary. The single sequence need not be multiplicative. -/
theorem Results.residue_from_pairs {d r : ℕ} {ε : ℝ} {a : ℕ → ℂ} (hb : ∀ n,‖a n‖≤1) (ha : SmallPairs a)
    (hd : 0<d) (hr : r<d) (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ n∈range N with n%d=r,a n‖ ≤ ε*N := by sorry

/-- Möbius marginal cancellation in every fixed residue class follows from the unrestricted pair estimate. -/
theorem Results.mob_AP_of_pairs  (h : MobPairs) : MobAP := by sorry

/-- A single, unrestricted asymptotic statement about Möbius suffices for
uniform linear lower bounds on independent tight perturbations. -/
theorem Results.single_input  {F : Set (ℕ → ℤ)} (hp : MobPairs) (hf : ∀ f∈F,Signs f) (ht : Tight F) :
    UniformDensity F := by sorry

/-- Source Theorems 1.1 and 1.2 and a simultaneous extension with a linear rate. -/
theorem Results.single_budget    {θ : ℝ} (hp : MobPairs) (hθ : θ<1) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ f∈budget θ M, ∀ g∈budget θ M, ∀ s t : ℤ,
      (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → margin M/8*N ≤ (#(patterns N f g s t):ℝ) := by sorry

/-- The single-input form of Corollary 1.3. -/
theorem Results.single_counting {β C : ℝ} (hp : MobPairs) (hb : 0≤β) (hb' : β<1)
    (hc : 0≤C) : UniformDensity (counting β C) := by sorry

/-- The single-input form of the strengthened Theorem 1.4. -/
theorem Results.single_prime   (hp : MobPairs) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/(log N)^96 ≤ (minority N L:ℝ) ∧
      ∀ s t : ℤ, (s=1 ∨ s= -1) → (t=1 ∨ t= -1) →
        (N:ℝ)/(4*(log N)^96) ≤ (#(patterns N L L s t):ℝ) := by sorry

/-- Extension of any finite prescription to completely multiplicative signs. -/
theorem Results.switch_signs  (S : Finset ℕ) : Signs (switch S) := by sorry

/-- Evaluation at primes. -/
theorem Results.switch_prime {q : ℕ} (S : Finset ℕ) (hq : q.Prime) :
    switch S q = if q∈S then 1 else -1 := by sorry

/-- The prescription extends the quadratic character on the entire open interval. -/
theorem Results.switch_lt {p n : ℕ} [Fact p.Prime] (hn : 0<n) (h : n<p) :
    switch (residues p) n = legendreSym p n := by sorry

/-- One of two patterns with left sign plus is absent, already at the modulus. -/
theorem Results.switch_misses  (p : ℕ) [Fact p.Prime] :
    ∃ t : ℤ, (t=1 ∨ t= -1) ∧ patterns p (switch (residues p)) (switch (residues p)) 1 t = ∅ := by sorry

/-- Proposition 11.1, including the exact threshold implication. -/
theorem Results.necessary  (he : Endpoint) (M : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ [Fact N.Prime], M < ∑ q∈residues N,1/(q:ℝ) := by sorry

end
end ReflectedPatterns
end
