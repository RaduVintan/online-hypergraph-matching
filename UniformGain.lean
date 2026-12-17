module

public import Matching.Exact

@[expose] public section


/-!
# Uniformity of the gain in Online Hypergraph Matching Beyond Greedy

This supplement imports the edge-arrival development. It gives explicit
witnesses for the two choices of scale and for the uniform gain. In particular,
the constants below take no stream, horizon, matching, probability or slack as
an argument. The auxiliary real functions are mathematical definitions. The
algorithm does not evaluate them.

The proof uses the estimates from Matching.Gap through Matching.Main. Some
arguments from those files are repeated with their witnesses specified.
-/

open Finset Real Gain
open scoped Classical
noncomputable section

namespace UniformGain

/-! ## Definitions from Sections 5 and 6 -/

/-- Minimum of the costs at x, next x, ..., next^[m] x (m+1 terms). -/
def minCost (nextStep cost : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, x => cost x
  | m + 1, x => min (cost x) (minCost nextStep cost m (nextStep x))

/-- The function ℓ p(ℓ) from (27). -/
def benefit (k : ℕ) (l : ℝ) := l * exp (-2 * (1 + 4 * (k : ℝ) / l))

/-- The ceiling of K (4k/a)^4, written as K divided by (a/(4k))^4. -/
def pairCount (k : ℕ) (K a : ℝ) : ℕ := ⌈K / (a/(4*k))^4⌉₊

def nextPair (k M : ℕ) (l : ℝ) : ℝ := benefit k l / (8*k*(M+1:ℝ))

/-- G(a) in (27). There are M+1 thresholds eligible for the minimum. -/
def pairMin (k : ℕ) (K a : ℝ) : ℝ :=
  let M := pairCount k K a
  minCost (nextPair k M) (benefit k) M (a^2/(64*k))

/-- d₀ in the score argument. There are k thresholds, starting at b. -/
def scoreMin (k : ℕ) (K b : ℝ) : ℝ :=
  minCost (fun a => pairMin k K a / (8*k)) (pairMin k K) (k-1) b

def localBound (k : ℕ) (K b : ℝ) : ℝ :=
  let t := scoreMin k K b / 8
  min t (t^2)

def creditBound (k : ℕ) : ℝ := 400*(k:ℝ)^2*(10000*(k:ℝ)^2+(k:ℝ)^2)
def firstScore (k : ℕ) : ℝ := 1/(100*(k:ℝ)^2)

/-- Denominator of (29). The term k²/d is written as (k/d) k. -/
def denominator (k : ℕ) : ℝ :=
  let d := localBound k (creditBound k) (firstScore k)
  1+100*(k:ℝ)*(3+(k/d)*k+6*k)

def delta (k : ℕ) : ℝ := 1 / denominator k

/-- m_* = ceil (12 k / δ_k). -/
def cutoff (k : ℕ) : ℕ := ⌈12*(k:ℝ)*denominator k⌉₊

/-- The minimum in (32), with 2^(-N) written as (1/2)^N. -/
def floorGain (k : ℕ) : ℝ :=
  let M := cutoff k
  min (1/(2*denominator k)) (((1/2:ℝ)^((M*k).choose k))/M)

/-- The gain for Algorithm 2, equation (32). -/
def epsilon (k : ℕ) : ℝ := floorGain k / (129*k)

/-- The gain for Algorithm 1, equation (8). -/
def exactEpsilon (k : ℕ) : ℝ := 1 / (129*denominator k*k)

/-! ## The two minima are uniform even when the selected scales vary -/

/-- The list S is arbitrary, and can depend on the instance. The lower bound
on cost is fixed by the recursion before S is supplied. -/
lemma explicitGap (m : ℕ) (f g : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x)
    (hg : ∀ x, 0 < x → 0 < g x) (b : ℝ) (hb : 0 < b) :
    0 < minCost f g m b ∧ ∀ S : Finset ℝ, S.card ≤ m →
    ∃ x : ℝ, 0 < x ∧ x ≤ b ∧ minCost f g m b ≤ g x ∧ ∀ z ∈ S, z < x → z ≤ f x := by
  induction m generalizing b with
  | zero =>
    refine ⟨hg _ hb,fun S hs => ⟨b,hb,le_rfl,le_rfl,?_⟩⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    simp
  | succ m ih =>
    obtain ⟨hp,h⟩ := ih (f b) (hf b hb)
    rw [minCost]
    refine ⟨lt_min (hg b hb) hp,fun S hs => ?_⟩
    by_cases hh : ∀ z ∈ S, z < b → z ≤ f b
    · exact ⟨b,hb,le_rfl,min_le_left _ _,hh⟩
    push Not at hh
    obtain ⟨z,hz,hzb,hbad⟩ := hh
    obtain ⟨x,hx,hle,hd,hf'⟩ := h (S.erase z) (by rw [card_erase_of_mem hz]; omega)
    refine ⟨x,hx,hle.trans (hbad.trans hzb).le,(min_le_right _ _).trans hd,fun u hu hu' => ?_⟩
    have hn : u ≠ z := ne_of_lt (hu'.trans_le (hle.trans hbad.le))
    exact hf' u (mem_erase.mpr ⟨hn,hu⟩) hu'

lemma explicitPairs (k : ℕ) (h3 : 3 ≤ k) (K a : ℝ) (ha : 0 < a) :
    0 < pairMin k K a ∧ ∀ A : Gain.Stream, A.k = k → ∀ (n : ℕ) (S : Finset ℕ) (y : ℕ → RV),
      (∀ v ∈ S, (A.law n).ip (y v) (y v) ≤ 1) →
      (∑ v ∈ S,A.credit n (y v)) ≤ K →
      ∃ l : ℝ, pairMin k K a ≤ l*A.pay l ∧ A.Separated n S y a l := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let M := pairCount k K a
  have hx : ∀ x, 0 < x → 0 < benefit k x :=
    fun _ h => mul_pos h (exp_pos _)
  obtain ⟨hp,h⟩ := explicitGap M (nextPair k M) (benefit k)
    (fun x hx' => div_pos (hx x hx') (by positivity)) hx
    (a^2/(64*k)) (by positivity)
  refine ⟨hp,fun A he n S y hy hc => ?_⟩
  subst k
  let τ := a/(4*A.k)
  have hk := A.kp
  have ht : 0 < τ := by unfold τ; positivity
  have hM : K / τ^4 ≤ (M:ℝ) := Nat.le_ceil _
  let T := fun v => A.partners n (y v) τ
  have hm : (∑ v ∈ S, (T v).card) ≤ M := by
    have hu := sum_le_sum fun v hv => A.short_list n (y v) (hy v hv) ht
    rw [←sum_mul] at hu
    have hl := (le_div_iff₀ (pow_pos ht 4)).mpr (hu.trans hc)
    have hx : ((∑ v ∈ S,(T v).card):ℕ) ≤ M := Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_sum]; exact hl.trans hM)
    exact hx
  have hcard : (A.Pairs n S y a).card ≤ M :=
    card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans hm)
  obtain ⟨l,hp,hl,hd',hs⟩ := h _ hcard
  refine ⟨l,hd',hp,hl,fun v hv => ?_⟩
  let W := (T v).filter (fun u => A.pair n v u < l)
  have hs' (u) (hu : u ∈ W) : A.pair n v u ≤ A.tiny M l :=
    hs _ (mem_biUnion.mpr ⟨v,hv,mem_image_of_mem _ (mem_filter.mp hu).1⟩) (mem_filter.mp hu).2
  have hu := sum_le_sum hs'
  rw [sum_const,nsmul_eq_mul] at hu
  have hw : W.card ≤ M := (card_filter_le ..).trans
    ((single_le_sum (f:=fun i => (T i).card) (fun _ _ => Nat.zero_le _) hv).trans hm)
  refine hu.trans ((mul_le_mul_of_nonneg_right
    (show (W.card:ℝ) ≤ M+1 by exact le_trans (Nat.cast_le.mpr hw) (by linarith))
    (A.tiny_pos M _ hp).le).trans ?_)
  unfold Gain.Stream.tiny
  rw [←div_div,mul_div_cancel₀ _ (by positivity)]


open Gain.Stream

/-- One score is already at least b, leaving at most k-1 scores to avoid.
This is the k-term minimum in the manuscript. -/
lemma explicitLocal (k : ℕ) (h3 : 3 ≤ k) (K b : ℝ) (hb : 0 < b) :
    0 < localBound k K b ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O y, A.Directions n O y →
    ∀ f ∈ O, (∑ v ∈ A.e f, A.credit n (y v)) ≤ K →
    (∃ v ∈ A.e f, b ≤ A.score n y v) → localBound k K b ≤ A.loss n f + A.noise n f := by
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let g := pairMin k K
  have hg : ∀ x, 0 < x → 0 < g x := fun x hx => (explicitPairs k h3 K x hx).1
  let d := scoreMin k K b
  obtain ⟨hd,hs⟩ := explicitGap (k-1) (fun x => g x / (8*k)) g
    (fun x hx => div_pos (hg x hx) (by positivity)) hg b hb
  change 0 < d at hd
  have ht : 0 < d/8 := by positivity
  refine ⟨lt_min ht (pow_pos ht 2),fun A he n O y hy f hf hc hm => ?_⟩
  change min (d/8) ((d/8)^2) ≤ _
  obtain ⟨v,hv,hv'⟩ := hm
  have hcard : ((A.e f).erase v).card ≤ k-1 := by
    rw [card_erase_of_mem hv, A.rank, he]
  obtain ⟨a,ha,hab,hd',hgap⟩ := hs (((A.e f).erase v).image (A.score n y))
    (card_image_le.trans hcard)
  change d ≤ g a at hd'
  let S := (A.e f).filter fun v => a ≤ A.score n y v
  have sub : S ⊆ A.e f := filter_subset _ _
  have hsize : S.card ≤ A.k := (card_le_card sub).trans (A.rank f).le
  have hS : S.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hab.trans hv'⟩⟩
  have hcredit : ∑ v ∈ S, A.credit n (y v) ≤ K :=
    (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => A.credit_pos _ _)).trans hc
  obtain ⟨l,hl,sep⟩ := (explicitPairs k h3 K a ha).2 A he n S y (fun u _ => hy.norm _) hcredit
  change g a ≤ l*A.pay l at hl
  by_cases hno : d/8 ≤ A.noise n f
  · exact (min_le_left _ _).trans (hno.trans (le_add_of_nonneg_left ((A.law n).nn _)))
  have hp : A.pay l ≤ 1 := exp_le_one_iff.mpr (by
    have := sep.lp;have := A.kp;exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hdl : d ≤ l := hd'.trans (hl.trans (mul_le_of_le_one_right sep.lp.le hp))
  have ht' (i) (hi : i<n) (v) (hv : v∈ S) (hi' : v ∈ A.e i) : A.err i ≤ l/8 := by
    have hm : A.err i ≤ A.noise n f := by
      have hi'' : ¬Disjoint (A.e f) (A.e i) := not_disjoint_iff.mpr ⟨v,sub hv,hi'⟩
      unfold noise
      apply le_trans _ (single_le_sum (fun j _ => ?_) (mem_range.mpr hi))
      · rw [ite_eq_left hi'']
      · split;exact A.ep j;exact le_rfl
    linarith only [hm,hno,hdl]
  obtain ⟨J,hJ,ht,small⟩ := A.interval hy ha sep hS hsize (fun v hv => (mem_filter.mp hv).2) ht'
  have test (u) (hu : u ∈ A.e f \ S) :
      (A.law n).ip (A.I n u) (A.signal J) ≤ g a/(8*k) := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hu
    have hlow : A.score n y u < a := lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨hu,h⟩))
    have hsub : J ⊆ A.localSet n O u := by
      intro i hi
      obtain ⟨v,hv,he⟩ := ht i hi
      exact mem_filter.mpr ⟨hJ hi,f,hf,hu,not_disjoint_iff.mpr ⟨v,sub hv,he⟩⟩
    have hu' : u ≠ v := by
      intro heq
      subst u
      exact (not_lt_of_ge (hab.trans hv')) hlow
    exact (hy.local_test u _ hsub).trans (hgap _ (mem_image_of_mem _ (mem_erase.mpr ⟨hu', hu⟩)) hlow)
  have hct : (((A.e f \ S).card):ℝ) ≤ k := by
    exact_mod_cast (card_le_card sdiff_subset).trans ((A.rank f).trans he).le
  have total := sum_le_sum test
  rw [sum_const,nsmul_eq_mul] at total
  have bound := total.trans (mul_le_mul_of_nonneg_right hct (div_pos (hg a ha) (by positivity)).le)
  rw [show (k:ℝ)*(g a/(8*k)) = g a/8 by field_simp] at bound
  have h1 := A.whole hJ f
  let z := fun v => (A.law n).ip (A.I n v) (A.signal J)
  have eq : ∑ v ∈ A.e f \ S, z v + ∑ v ∈ S, z v = ∑ v ∈ A.e f, z v :=
    sum_sdiff sub
  unfold z at eq
  have hs' : d/8 ≤ -(∑ v ∈ A.e f, (A.law n).ip (A.I n v) (A.signal J)) := by
    linarith only [bound,small,hd',hl,eq]
  refine (min_le_right _ _).trans (le_add_of_le_of_nonneg ?_ (A.noise_pos _ _))
  exact (pow_le_pow_left₀ (by positivity) hs' 2).trans (by rwa [neg_sq])


/-- The charge coefficient is now given explicitly. -/
lemma explicitCharge (k : ℕ) (h3 : 3 ≤ k) (K b : ℝ) (hK : 0 < K) (hb : 0 < b) :
    let W := (k:ℝ) / localBound k K b
    0 < W ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O y, A.Directions n O y →
      ∀ f ∈ O, ∑ v ∈ A.e f, A.score n y v ≤ k*b +
        (k/K)*(∑ v ∈ A.e f, A.credit n (y v)) + W*(A.loss n f + A.noise n f) := by
  let d := localBound k K b
  obtain ⟨hd,h⟩ := explicitLocal k h3 K b hb
  change 0 < d at hd
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨div_pos hk hd,fun A he n O y hy f hf => ?_⟩
  have hc : 0 ≤ (k/K)*(∑ v ∈ A.e f, A.credit n (y v)) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => A.credit_pos _ _)
  have hl : 0 ≤ k/d*(A.loss n f + A.noise n f) := mul_nonneg (by positivity)
    (add_nonneg ((A.law n).nn _) (A.noise_pos _ _))
  have hm : ∑ v ∈ A.e f, A.score n y v ≤ (k:ℝ) := by
    simpa [A.rank,he] using sum_le_sum (s:=A.e f) (fun v _ => A.score_bound hy v)
  by_cases big : (∑ v ∈ A.e f, A.credit n (y v)) ≤ K
  · by_cases hh : ∃ v ∈ A.e f, b ≤ A.score n y v
    · have hu := mul_le_mul_of_nonneg_left (h A he n O y hy f hf big hh)
        (show (0:ℝ) ≤ k/d by positivity)
      rw [div_mul_cancel₀ _ hd.ne'] at hu; nlinarith only [hu,hm,hc,mul_pos hk hb]
    · push Not at hh
      have hu := sum_le_sum fun v hv => (hh v hv).le
      rw [sum_const,nsmul_eq_mul,A.rank,he] at hu
      linarith only [hu,hc,hl]
  · have hu := mul_le_mul_of_nonneg_left (le_of_not_ge big) (show (0:ℝ) ≤ k/K by positivity)
    rw [div_mul_cancel₀ _ hK.ne'] at hu; linarith only [hu,hm,hl,mul_pos hk hb]


/-- The multiplier 1/δ_k works simultaneously for all input streams, schedules,
finite horizons and comparison matchings. -/
theorem structural (k : ℕ) (h3 : 3 ≤ k) :
    0 < denominator k ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O, A.Opt n O →
      (O.card:ℝ) ≤ denominator k * (A.deficit n O + A.Λ n) := by
  let C := 10000*(k:ℝ)^2+(k:ℝ)^2
  let K := 400*k^2*C
  let b := 1/(100*(k:ℝ)^2)
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : 0 < C := by unfold C; positivity
  have hp : 0 < K := by unfold K; positivity
  have hb : 0 < b := by unfold b; positivity
  let W := (k:ℝ) / localBound k K b
  obtain ⟨hw,h⟩ := explicitCharge k h3 K b hp hb
  change 0 < W at hw
  have heq : denominator k = 1+100*k*(3+W*k+6*k) := rfl
  rw [heq]
  refine ⟨by positivity,fun A he n O ho => ?_⟩
  obtain ⟨y,H⟩ := A.directions ho
  have hu := sum_le_sum (fun f hf => h A he n O y H f hf)
  rw [← sum_biUnion ho.2, sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,
    ←sum_biUnion ho.2,sum_const,nsmul_eq_mul] at hu
  have ht := A.total_credit H
  have hl := A.total_loss ho
  have h0 := (A.base ho).1.trans (A.base ho).2
  have hn := A.total_noise ho
  have hm := H.mass
  rw [he] at hm h0 hl hn
  rw [show A.C = C by unfold Stream.C D C; rw [he], he] at ht
  have ha := mul_le_mul_of_nonneg_left ht (show 0 ≤ k/K by positivity)
  have h1 := mul_le_mul_of_nonneg_right h0 (show 0 ≤ k*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add hl hn) hw.le
  have hs := hm.trans hu
  have hx : 0 ≤ A.X n := sum_nonneg (fun _ _ => A.xp _)
  rw [show (k:ℝ)/K * (4*C*(k*A.X n)) = A.X n/100 by unfold K;field_simp; ring] at ha
  rw [show (k:ℝ)*A.X n * (k*b) = A.X n/100 by unfold b;field_simp] at h1
  rw [←mul_sum,sum_add_distrib] at hs
  unfold U at ha
  have hd := A.def_pos ho
  have hp := A.Λp n
  have hu' : (k:ℝ)*b ≤ 1 := by
    unfold b
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have h3' : (3:ℝ) ≤ k := by exact_mod_cast h3
    nlinarith
  have h3' : (k:ℝ)*A.X n - O.card ≤ A.deficit n O := by
    unfold deficit;rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (sum_nonneg fun i _ => A.Wp n i))
  have h4 : A.X n/100 ≤ (3+W*k+6*k)*(A.deficit n O+A.Λ n) := by
    linarith only [hs,ha,h1,h2,hx,hd,hp,h3',mul_le_of_le_one_right hd hu',mul_nonneg hk.le hd]
  linarith only [mul_le_mul_of_nonneg_left h4 hk.le,h0,hp]


/-- Proposition 2.1 with the chosen constant δ_k. -/
theorem structuralDelta (k : ℕ) (h3 : 3 ≤ k) :
    0 < delta k ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O, A.Opt n O →
      delta k * O.card ≤ A.deficit n O + A.Λ n := by
  obtain ⟨hp,h⟩ := structural k h3
  refine ⟨one_div_pos.mpr hp,fun A hk n O ho => ?_⟩
  rw [delta,div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,mul_comm]
  exact h A hk n O ho

/-! ## The two regimes in Section 6.3 -/

/-- Large comparison matchings absorb the total simulation error.
For small ones the binomial count uses only the fixed threshold. -/
lemma plannedFloor (k : ℕ) (h3 : 3 ≤ k) :
    0 < floorGain k ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O,
    A.Opt n O → Set.InjOn A.e ↑(range n) →
    floorGain k*O.card ≤ A.plan n (fun B => B.deficit n O) := by
  let L := denominator k
  obtain ⟨hp,h⟩ := structural k h3
  change 0 < L at hp
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let M := ⌈12*(k:ℝ)*L⌉₊
  have hm : 12*(k:ℝ)*L ≤ M := Nat.le_ceil _
  have hm' : 0 < (M:ℝ) := lt_of_lt_of_le (by positivity) hm
  let z := (1/2:ℝ)^((M*k).choose k)
  have hz : 0 < z := by unfold z;positivity
  have heq : floorGain k = min (1/(2*L)) (z/M) := rfl
  rw [heq]
  refine ⟨lt_min (by positivity) (by positivity),fun A he n O ho hs => ?_⟩
  by_cases hO : O.Nonempty
  · by_cases hsize : O.card ≤ M
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (O.card:ℝ))).trans ?_
      have h1 : z/M * O.card ≤ z := by
        apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (by positivity : 0 ≤ z/M)).trans
        rw [div_mul_cancel₀ _ hm'.ne']
      refine h1.trans ((A.plan_const n z).ge.trans (A.plan_mono n ?_))
      intro s
      have hx := (A.schedule s).small (O:=O) (n:=n) ho hO hs hsize
      rw [show (A.schedule s).k = k from he] at hx
      exact hx
    · have h1 : (M:ℝ) ≤ O.card := Nat.cast_le.mpr (le_of_not_ge hsize)
      have h2 : A.plan n (fun _ => (O.card:ℝ)) ≤
          A.plan n (fun B => L*(B.deficit n O + B.Λ n)) :=
        A.plan_mono n (fun s => h (A.schedule s) he n O ho)
      rw [plan_const,plan_mul,plan_add] at h2
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity : 0 ≤ (O.card:ℝ))).trans ?_
      have he' := A.expected_error n
      rw [he] at he'
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [h2,h1,hm,mul_le_mul_of_nonneg_left he' hp.le]
  · rw [not_nonempty_iff_eq_empty.mp hO,card_empty,Nat.cast_zero,mul_zero]
    rw [not_nonempty_iff_eq_empty.mp hO] at ho
    exact (A.plan_const n 0).ge.trans (A.plan_mono n fun s => (A.schedule s).def_pos ho)


lemma sampledSimple (k : ℕ) (h3 : 3 ≤ k) :
    0 < epsilon k ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O,
      A.Opt n O → Set.InjOn A.e ↑(range n) →
      (1/(k:ℝ)+epsilon k)*O.card ≤ A.value n := by
  let d := floorGain k
  obtain ⟨hp,h⟩ := plannedFloor k h3
  change 0 < d at hp
  have hk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold epsilon
  refine ⟨by positivity,fun A he n O ho hs => ?_⟩
  have H := (h A he n O ho hs).trans (A.expected_deficit ho)
  rw [he] at H
  rw [value_eq]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 129*k)
  rw [←mul_assoc,show (129:ℝ)*k*(1/k+d/(129*k)) = 129+d by field_simp]
  linarith only [H]


/-- The same structural constant also gives the exact proposal guarantee. -/
lemma exactStream (k : ℕ) (hk : 3 ≤ k) :
    0 < exactEpsilon k ∧ ∀ A : Gain.Stream, A.k = k → ∀ n O, A.Opt n O →
    (1/(k:ℝ)+exactEpsilon k)*O.card ≤ A.exactLaw n (fun w => ((A.output n w).card:ℝ)) := by
  let L := denominator k
  obtain ⟨hp,h⟩ := structural k hk
  change 0 < L at hp
  have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold exactEpsilon
  refine ⟨by positivity,fun A he n O ho => ?_⟩
  let B := A.idealStream
  have hb : B.Opt n O := ho
  have h0 := h B he n O hb
  have h1 := B.def_ub hb
  have h2 (i) := B.zero_cost (A.obeys i)
  have h3 := sum_nonneg (s:=O) fun i _ => (h2 i).1
  have h4 : B.Λ n = 0 := sum_eq_zero (fun i _ => (h2 i).2)
  rw [h4,add_zero] at h0
  rw [show B.k = k from he] at h1
  have h5 : (fun w => ((A.output n w).card:ℝ)) = ∑ i ∈ range n,B.take i := by
    funext w
    rw [A.output_size,Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl (fun i _ => A.same_take B (fun _ _ => rfl) (fun _ _ => rfl))
  rw [h5,←exact_realized]
  change _ ≤ B.law n _
  rw [objective]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 129*L*k)
  rw [←mul_assoc,show 129*L*k*(1/(k:ℝ)+1/(129*L*k)) = 129*L+1 by field_simp]
  linarith only [h0,mul_le_mul_of_nonneg_left h1 hp.le,mul_nonneg hp.le h3]


/-! ## No restrictions on the original inputs beyond the rank bound -/

/-- Algorithm 1, for every finite horizon and comparison matching. -/
theorem exact (k : ℕ) (hk : 3 ≤ k) :
    0 < exactEpsilon k ∧ ∀ (e : Online.Input k) (n : ℕ) (O : Finset ℕ),
      Gain.Matching e.val n O →
      (1/(k:ℝ) + exactEpsilon k)*O.card ≤
        (Online.exactAlgorithm hk).ev e n Online.size := by
  obtain ⟨hp,h⟩ := exactStream k hk
  exact ⟨hp,fun e n O ho => h (Online.stream hk e) rfl n O
    ((Online.match_equiv hk e n O).mpr ho)⟩

/-- Algorithm 2. The original stream may contain short edges and repetitions.
No predicate for a restricted family of inputs occurs in this theorem. -/
theorem sampled (k : ℕ) (hk : 3 ≤ k) :
    0 < epsilon k ∧ ∀ (e : Online.Input k) (n : ℕ) (O : Finset ℕ),
      Gain.Matching e.val n O →
      (1/(k:ℝ) + epsilon k)*O.card ≤
        (Online.algorithm hk).ev e n Online.size := by
  obtain ⟨hp,h⟩ := sampledSimple k hk
  refine ⟨hp,fun e n O ho => ?_⟩
  let A := Online.stream hk e
  obtain ⟨U,hu,hcard⟩ := A.transfer ((Online.match_equiv hk e n O).mpr ho)
  have H := h A.uniqueStream rfl _ U hu (A.simple n)
  rw [hcard, ← A.run_size n] at H
  exact H

/-- A positive function selected before the rank, input, horizon or comparison.
This form also expands the rank and matching predicates. -/
theorem oneFunction :
    ∃ eps : ℕ → ℝ, ∀ (k : ℕ) (hk : 3 ≤ k), 0 < eps k ∧
      ∀ (e : ℕ → Finset ℕ) (he : ∀ i, (e i).card ≤ k) (n : ℕ) (O : Finset ℕ),
        O ⊆ range n → (↑O : Set ℕ).PairwiseDisjoint e →
        (1/(k:ℝ)+eps k)*O.card ≤
          (Online.algorithm hk).ev ⟨e,he⟩ n (fun S => (S.card:ℝ)) := by
  refine ⟨epsilon,fun k hk => ?_⟩
  obtain ⟨hp,h⟩ := sampled k hk
  exact ⟨hp,fun e he n O sub dis => h ⟨e,he⟩ n O ⟨sub,dis⟩⟩


/-! ## Agreement with the displayed constants -/

theorem countFormula (k : ℕ) (K a : ℝ) :
    pairCount k K a = ⌈K * (4*(k:ℝ)/a)^4⌉₊ := by
  unfold pairCount
  rw [div_eq_mul_inv K, ← inv_pow, inv_div]

theorem equation29 (k : ℕ) :
    let d := localBound k (creditBound k) (firstScore k)
    delta k = 1 / (1+100*(k:ℝ)*(3+6*k+(k:ℝ)^2/d)) := by
  unfold delta denominator
  dsimp only
  rw [div_mul_eq_mul_div, ← pow_two, add_right_comm 3]

theorem equation8 (k : ℕ) : exactEpsilon k = delta k / (129*k) := by
  unfold exactEpsilon delta
  ring

theorem equation32 (k : ℕ) :
    let M := ⌈12*(k:ℝ)/delta k⌉₊
    epsilon k = (1/(129*(k:ℝ))) *
      min (delta k/2) (((1/2:ℝ)^((k*M).choose k))/M) := by
  have hm : ⌈12*(k:ℝ)/delta k⌉₊ = cutoff k := by
    unfold cutoff delta
    rw [div_div_eq_mul_div, div_one]
  have h : delta k / 2 = 1/(2*denominator k) := by
    unfold delta
    ring
  unfold epsilon floorGain
  dsimp only
  rw [hm,h,Nat.mul_comm k (cutoff k)]
  ring

/-! ## Every policy is a consistent family of finite probability laws

The mass of an output is the expectation of its indicator. No auxiliary
assumptions on the number of vertices or on the policy are used. -/
variable {k : ℕ} (P : Online.Policy k) (e : Online.Input k)
def mass (n : ℕ) (S : Finset ℕ) : ℝ :=
  P.ev e n (fun T => if S = T then 1 else 0)

lemma massNonneg (n : ℕ) (S : Finset ℕ) : 0 ≤ mass P e n S := by
  unfold mass
  apply le_trans (P.const e n 0).ge
  apply P.mono
  intro T _
  split <;> norm_num

lemma supported (n : ℕ) (S : Finset ℕ) (bad : ¬ Gain.Matching e.val n S) :
    mass P e n S = 0 := by
  unfold mass
  refine Eq.trans (P.congr e n ?_) (P.const e n 0)
  intro T ht
  have hne : S ≠ T := by
    intro h
    subst T
    exact bad ht
  simp only [ite_eq_right hne]

theorem finiteExpectation (n : ℕ) (f : Online.Test) :
    P.ev e n f = ∑ S ∈ (range n).powerset, mass P e n S * f S := by
  let g : Finset ℕ → Online.Test := fun S T => f S * (if S = T then 1 else 0)
  have h : P.ev e n f = P.ev e n (fun T => ∑ S ∈ (range n).powerset, g S T) := by
    apply P.congr
    intro T ht
    have hm : T ∈ (range n).powerset := mem_powerset.mpr ht.1
    simp [g,hm]
  rw [h, P.sum e n _ g]
  apply sum_congr rfl
  intro S _
  exact (P.mul e n (f S) (fun T => if S = T then 1 else 0)).trans (mul_comm _ _)

theorem normalized (n : ℕ) : ∑ S ∈ (range n).powerset, mass P e n S = 1 := by
  simpa only [P.const,mul_one] using (finiteExpectation P e n (fun _ => 1)).symm

/-- Restriction of the output on any longer stream with this prefix gives
exactly the original probability of every whole prefix output S. -/
theorem consistent (d : Online.Input k) (n m : ℕ)
    (same : ∀ i < n, e.val i = d.val i) (hnm : n ≤ m) (S : Finset ℕ) :
    mass P d n S = ∑ T ∈ (range m).powerset,
      if S = T.filter (· < n) then mass P e m T else 0 := by
  have h := P.causal e d n m same hnm (fun U => if S = U then 1 else 0)
  rw [finiteExpectation P e] at h
  simpa [mass] using h.symm

/-- The ordinary expected size, explicitly summed over finite output sets. -/
theorem expectedSize (k : ℕ) (hk : 3 ≤ k) :
    0 < epsilon k ∧ ∀ (e : Online.Input k) (n : ℕ) (O : Finset ℕ),
      O ⊆ range n → (↑O : Set ℕ).PairwiseDisjoint e.val →
      (1/(k:ℝ)+epsilon k)*O.card ≤
        ∑ S ∈ (range n).powerset, mass (Online.algorithm hk) e n S * S.card := by
  obtain ⟨hp,h⟩ := sampled k hk
  refine ⟨hp,fun e n O hsub hd => ?_⟩
  exact (h e n O ⟨hsub,hd⟩).trans_eq (finiteExpectation _ _ _ Online.size)


/-! ## An arbitrary finite instance, with OPT defined by a maximum -/

/-- Append the empty set after the last arrival. Prefix consistency makes
the choice of this tail immaterial to the law at horizon n. -/
def finiteInput {n k : ℕ} (E : Fin n → Finset ℕ) (rank : ∀ i, (E i).card ≤ k) :
    Online.Input k :=
  ⟨fun i => if h : i < n then E ⟨i,h⟩ else ∅, by
    intro i
    dsimp only
    split
    · apply rank
    · simp⟩

def matchings {n : ℕ} (E : Fin n → Finset ℕ) : Finset (Finset (Fin n)) :=
  univ.powerset.filter (fun S => (↑S : Set (Fin n)).PairwiseDisjoint E)

def optimum {n : ℕ} (E : Fin n → Finset ℕ) : ℕ :=
  (matchings E).sup Finset.card

/-- The same function of k works for every finite sequence. Only the rank
bound is required. The comparison is against the actual maximum cardinality. -/
theorem finiteBound (k : ℕ) (hk : 3 ≤ k) :
    0 < epsilon k ∧ ∀ (n : ℕ) (E : Fin n → Finset ℕ) (rank : ∀ i, (E i).card ≤ k),
      (1/(k:ℝ)+epsilon k) * optimum E ≤
        ∑ S ∈ (range n).powerset, mass (Online.algorithm hk) (finiteInput E rank) n S * S.card := by
  obtain ⟨hp,h⟩ := expectedSize k hk
  refine ⟨hp,fun n E rank => ?_⟩
  have hne : (matchings E).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    intro i hi
    simp at hi
  obtain ⟨O,hO,hmax⟩ := exists_mem_eq_sup (matchings E) hne Finset.card
  have hd := (mem_filter.mp hO).2
  have hs : O.image Fin.val ⊆ range n := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr j.isLt
  have hdis : (↑(O.image Fin.val) : Set ℕ).PairwiseDisjoint (finiteInput E rank).val := by
    intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have hab : a ≠ b := fun he => hij (congrArg Fin.val he)
    simpa only [Function.onFun,finiteInput,dite_eq_left a.isLt,dite_eq_left b.isLt] using hd ha hb hab
  have hv := h _ n _ hs hdis
  rw [card_image_of_injective _ Fin.val_injective] at hv
  unfold optimum
  rw [hmax]
  exact hv

/-- Explicit bound on the supremum of competitive ratios in the full model. -/
theorem boundedRank (k : ℕ) (hk : 3 ≤ k) :
    0 < epsilon k ∧ 1/(k:ℝ) + epsilon k ≤ Online.rho (Online.rankModel k) := by
  obtain ⟨hp,h⟩ := sampled k hk
  exact ⟨hp, le_csSup (Online.ratios_bdd _) ⟨Online.algorithm hk,fun e n _ => h e n⟩⟩


end UniformGain

#check Gain.sampled_bound
#check Gain.sampled_online
#check UniformGain.structuralDelta
#check UniformGain.exact
#check UniformGain.sampled
#check UniformGain.oneFunction
#check UniformGain.expectedSize
#check UniformGain.finiteBound
#check UniformGain.boundedRank
#check UniformGain.consistent
#check UniformGain.equation29
#check UniformGain.equation32
#print UniformGain.epsilon
#print UniformGain.floorGain
#print UniformGain.cutoff
#print UniformGain.delta
#print UniformGain.denominator
#print UniformGain.matchings
#print UniformGain.optimum
#check UniformGain.massNonneg
#check UniformGain.supported
#check UniformGain.normalized
#check UniformGain.finiteExpectation
#print axioms UniformGain.structuralDelta
#print axioms UniformGain.exact
#print axioms UniformGain.sampled
#print axioms UniformGain.oneFunction

#print axioms UniformGain.countFormula
#print axioms UniformGain.equation29
#print axioms UniformGain.equation8
#print axioms UniformGain.equation32
#print axioms UniformGain.massNonneg
#print axioms UniformGain.supported
#print axioms UniformGain.finiteExpectation
#print axioms UniformGain.normalized
#print axioms UniformGain.consistent
#print axioms UniformGain.expectedSize
#print axioms UniformGain.finiteBound
#print axioms UniformGain.boundedRank
