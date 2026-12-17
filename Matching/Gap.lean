module

public import Matching.Pairs

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Gain

/-- A uniform gap lemma for bounded-size lists. The loss function can
    be arbitrarily small and need not be monotone or continuous. -/
lemma gap (m : ℕ) (f g : ℝ → ℝ) (hf : ∀ x, 0 < x → 0 < f x)
    (hg : ∀ x, 0 < x → 0 < g x) (b : ℝ) (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ S : Finset ℝ, S.card ≤ m →
    ∃ x : ℝ, 0 < x ∧ x ≤ b ∧ d ≤ g x ∧ ∀ z ∈ S, z < x → z ≤ f x := by
  induction m generalizing b with
  | zero =>
    refine ⟨g b,hg _ hb,fun S hs => ⟨b,hb,le_rfl,le_rfl,?_⟩⟩
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]; simp
  | succ m ih =>
    obtain ⟨d,hp,h⟩ := ih (min b (f b)) (lt_min hb (hf b hb))
    refine ⟨min d (g b),lt_min hp (hg b hb),fun S hs => ?_⟩
    by_cases hh : ∀ z ∈ S, z < b → z ≤ f b
    · exact ⟨b,hb,le_rfl,min_le_right _ _,hh⟩
    push Not at hh
    obtain ⟨z,hz,_,hbad⟩ := hh
    obtain ⟨x,hx,hle,hd,hf'⟩ := h (S.erase z) (by rw [card_erase_of_mem hz]; omega)
    refine ⟨x,hx,hle.trans (min_le_left _ _),(min_le_left _ _).trans hd,fun u hu hu' => ?_⟩
    have hn : u ≠ z := ne_of_lt (hu'.trans_le (hle.trans ((min_le_right _ _).trans hbad.le)))
    exact hf' u (mem_erase.mpr ⟨hn,hu⟩) hu'

namespace Stream
variable (A : Stream) {n f v j i : ℕ} {y : ℕ → RV} {O S : Finset ℕ} {a l : ℝ}

def pay (l : ℝ) := exp (-2*(1+4*A.k/l))
def tiny (M : ℕ) (l : ℝ) := l*A.pay l / (8*A.k*(M+1:ℝ))
lemma pay_pos (l : ℝ) : 0 < A.pay l := exp_pos _
lemma tiny_pos (M : ℕ) (l : ℝ) (hl : 0 < l) : 0 < A.tiny M l := by
  have := A.kp; have := A.pay_pos l; unfold tiny; positivity

def Pairs (n : ℕ) (S : Finset ℕ) (y : ℕ → RV) (a : ℝ) :=
  S.biUnion fun v => (A.partners n (y v) (a/(4*A.k))).image (A.pair n v)

structure Separated (A : Stream) (n : ℕ) (S : Finset ℕ) (y : ℕ → RV) (a l : ℝ) : Prop where
  lp : 0 < l
  small : l ≤ a^2/(64*A.k)
  fee : ∀ v ∈ S, (∑ u ∈ (A.partners n (y v) (a/(4*A.k))).filter
    (fun u => A.pair n v u < l), A.pair n v u) ≤ l*A.pay l/(8*A.k)

lemma separate (k : ℕ) (h3 : 3 ≤ k) (K : ℝ) (a : ℝ) (ha : 0 < a) :
    ∃ d : ℝ, 0 < d ∧ ∀ A : Stream, A.k = k → ∀ (n : ℕ) (S : Finset ℕ) (y : ℕ → RV),
      (∀ v ∈ S, (A.law n).ip (y v) (y v) ≤ 1) →
      (∑ v ∈ S,A.credit n (y v)) ≤ K →
      ∃ l : ℝ, d ≤ l*A.pay l ∧ A.Separated n S y a l := by
  let A : Stream := ⟨k,h3,fun _ => range k,fun _ => card_range _,fun _ => 0⟩
  have hk := A.kp
  let τ := a/(4*A.k)
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (K/τ^4)
  obtain ⟨d,hd,h⟩ := gap M (A.tiny M) (fun x => x*A.pay x) (A.tiny_pos M)
    (fun x hx => mul_pos hx (A.pay_pos _)) (a^2/(64*A.k)) (by positivity)
  refine ⟨d,hd,fun B hb n S y hy hc => ?_⟩
  have ht' : τ = a/(4*B.k) := by rw [hb]
  have hpay : A.pay = B.pay := by unfold pay; rw [hb]
  have htiny : A.tiny = B.tiny := by unfold tiny; rw [hpay,hb]
  have he : A.k = B.k := hb.symm
  rw [htiny,hpay,he] at h
  rw [ht'] at ht hM
  let A := B
  let τ := a/(4*A.k)
  have hk := A.kp
  let T := fun v => A.partners n (y v) τ
  have hm : (∑ v ∈ S, (T v).card) ≤ M := by
    have hu := sum_le_sum fun v hv => A.short_list n (y v) (hy v hv) ht
    rw [←sum_mul] at hu
    have hl := (le_div_iff₀ (pow_pos ht 4)).mpr (hu.trans hc)
    have hx : ((∑ v ∈ S,(T v).card):ℕ) ≤ M := Nat.cast_le (α:=ℝ) |>.mp (by rw [Nat.cast_sum]; exact hl.trans hM.le)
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
  unfold tiny
  rw [←div_div,mul_div_cancel₀ _ (by positivity)]

lemma cut (n : ℕ) (hl : 0 < l) (S : Finset ℕ) (hne : S.Nonempty)
    (hz : ∀ v ∈ S, l/2 ≤ A.Z n v) :
    ∃ j < n, (∃ v ∈ S, v ∈ A.e j) ∧ l/2 ≤ ∑ v ∈ S, A.left n j v ∧
      ∀ i > j, i ≤ n → ∀ v ∈ S, A.left n i v < l/2 := by
  let T := (range (n+1)).filter fun i => ∃ v ∈ S, l/2 ≤ A.left n i v
  obtain ⟨u,hu⟩ := hne
  have ht : T.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),u,hu,
    by simpa [left,Zt] using hz u hu⟩⟩
  let j := T.max' ht
  obtain ⟨hj,v,hv,h⟩ := mem_filter.mp (max'_mem T ht)
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  have hi : j < n := by
    by_contra! h'
    have eq : T.max' ht = n := le_antisymm hj' h'
    rw [eq,left,Z,Zt,sub_self] at h; linarith
  have he (i) (hij : i > j) (hin : i ≤ n) (v) (hv : v ∈ S) : A.left n i v < l/2 := by
    by_contra! hh
    exact (not_le_of_gt hij) (le_max' T i
      (mem_filter.mpr ⟨mem_range.mpr (by omega),v,hv,hh⟩))
  refine ⟨j,hi,⟨v,hv,?_⟩,h.trans (single_le_sum (fun u _ => A.left_pos hj' u) hv),he⟩
  by_contra hh
  have h' := he _ (lt_add_one j) hi v hv
  simp only [left,Zt,A.update,ite_eq_right hh,add_zero] at h'
  exact (not_lt.mpr h) h'
end Stream
end Gain
