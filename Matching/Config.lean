module

public import Matching.Rows

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Batch
def weight (n : ℕ) := Real.exp (n/2:ℝ)
lemma wtpos (n : ℕ) : 0 < weight n := exp_pos _
lemma wtone (n : ℕ) : 1 ≤ weight n := by unfold weight; exact one_le_exp_iff.mpr (by positivity)
lemma wtsucc (n : ℕ) : weight (n+1) ≤ weight n + weight n := by
  have h : exp (1/2) ≤ 2 := (exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).trans (by norm_num)
  simp only [weight,Nat.cast_add,Nat.cast_one,add_div,exp_add]
  nlinarith [exp_pos (n/2:ℝ)]

structure Config (N T s q : ℕ) where
  size : N = T+2*s
  sp : 0 < s
  qp : 0 < q
  a : ℕ → ℝ
  c : ℝ
  r : ℕ
  rp : 0 < r
  cp : 0 < c
  init : (N:ℝ) ≤ exp (a 0*s)
  bottom : ∀ t, c ≤ a t
  tiny : ∀ t ≤ T, a t ≤ 1/4
  low : ∀ t, (q:ℝ) ≤ a t*s
  cap : ∀ t ≤ T, 16*a t*((q+1:ℝ)*N) ≤ s
  high : ∀ t, (q+1:ℝ)*N ≤ r*(a t*s)
  jump : ∀ t, (1+17*a t)*exp (a t*s) ≤ exp (a (t+1)*s)
  large : ∀ D, s ≤ D → Round.Large r c D

lemma configs (C q : ℕ) (hq : 0 < q) :
    ∃ K : ℕ, ∀ s : ℕ, K ≤ s → Nonempty (Config ((C+2)*s) (C*s) s q) := by
  let R := (q+1:ℝ)*(C+2)
  have hR : 1 ≤ R := by
    unfold R
    nlinarith [Nat.cast_nonneg (α:=ℝ) q, Nat.cast_nonneg (α:=ℝ) C]
  let c := 1/(16*R*exp (20*C))
  have cp : 0 < c := by
    have hr : 0 < R := by linarith
    unfold c; positivity
  have he : 16*c*exp (20*C)*R = 1 := by
    have hr : 0 < R := by linarith
    unfold c; field_simp
  obtain ⟨r,hr⟩ := exists_nat_gt (R/c)
  have rb := (div_lt_iff₀ cp).mp hr
  have rp : 0 < r := Nat.cast_pos (α:=ℝ) |>.mp (by nlinarith [Nat.cast_nonneg (α:=ℝ) r])
  obtain ⟨m,hm⟩ := Round.eventually_large r cp
  obtain ⟨u,hu⟩ := exists_nat_gt ((q:ℝ)/c)
  obtain ⟨l,hl⟩ := exists_nat_gt (4*(C+2:ℝ)/c^2)
  refine ⟨m+u+l+1,fun s hs => ?_⟩
  have sp : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  let a := fun t : ℕ => c * exp (20*t/s)
  have bot (t : ℕ) : c ≤ a t :=
    le_mul_of_one_le_right cp.le (one_le_exp_iff.mpr (by positivity))
  have ap (t : ℕ) := cp.trans_le (bot t)
  have upper (t : ℕ) (ht : t ≤ C*s) : 16*a t*R ≤ 1 := by
    have ht' : (t:ℝ) ≤ C*(s:ℝ) := by exact_mod_cast ht
    have ee : exp (20*t/s) ≤ exp (20*C) := exp_le_exp.mpr ((div_le_iff₀ sp).mpr (by linarith))
    have hr : 0 < R := by linarith
    unfold a; rw [← he, mul_assoc 16 c]; gcongr
  refine ⟨⟨by ring, by omega, hq,a,c,r,rp,cp,?_,bot,?_,?_,?_,?_,?_,
    fun D hD => hm D (by omega)⟩⟩
  · have hlt : 4*(C+2:ℝ) ≤ s*c^2 := (div_le_iff₀ (by positivity)).mp
      (hl.le.trans (Nat.cast_le.mpr (by omega)))
    have ha : a 0 = c := by simp [a]
    rw [ha,show c*s = (c*s/2)+(c*s/2) by ring,exp_add]
    push_cast
    have h := add_one_le_exp (c*s/2)
    nlinarith [mul_le_mul_of_nonneg_right hlt sp.le, mul_self_le_mul_self
      (show (0:ℝ) ≤ c*s/2+1 by positivity) h, mul_pos cp sp]
  · intro t ht
    nlinarith [upper t ht,mul_le_mul_of_nonneg_left hR (ap t).le]
  · intro t
    have hh := (div_lt_iff₀ cp).mp hu
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (show u ≤ s by omega)) cp.le,
      mul_le_mul_of_nonneg_right (bot t) sp.le]
  · intro t ht
    push_cast
    have H := mul_le_mul_of_nonneg_right (upper t ht) sp.le
    unfold R at H
    linarith only [H]
  · intro t
    push_cast
    have H := mul_le_mul_of_nonneg_right (rb.le.trans
      (mul_le_mul_of_nonneg_left (bot t) (Nat.cast_nonneg r))) sp.le
    unfold R at H; linarith only [H]
  · intro t
    have eq : a (t+1) = a t * exp (20/s) := by
      unfold a; rw [mul_assoc,← exp_add]; push_cast; ring_nf
    have hs' : a t*s+17*a t ≤ a (t+1)*s := by
      rw [eq]
      have H := mul_le_mul_of_nonneg_right (add_one_le_exp (20/s)) (mul_pos (ap t) sp).le
      have e : 20/(s:ℝ)*(a t*s) = 20*a t := by field_simp
      linarith [ap t]
    refine le_trans ?_ (exp_le_exp.mpr hs')
    rw [exp_add, mul_comm (exp (a t*s))]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (17*a t)]) (exp_pos _).le

variable {N T s q : ℕ}
namespace Config
variable (K : Config N T s q)
lemma miss_limit {t : ℕ} (ht : t ≤ T) :
    2*K.a t*s ≤ (s:ℝ) := by
  nlinarith [mul_le_mul_of_nonneg_right (K.tiny t ht) (Nat.cast_nonneg (α:=ℝ) s),
    Nat.cast_nonneg (α:=ℝ) s]
include K in
lemma npos : 0 < N := by have := K.sp; have := K.size; omega

lemma available {V E : Type} [DecidableEq V] [DecidableEq E] {U : Finset V} {L : V → Finset E}
    {t h : ℕ} (ht : t ≤ T) (hh : s ≤ h)
    (size : (U.card:ℝ) ≤ ((q:ℝ)+1)*N)
    (lin : Rows.Linear U L)
    (lo : ∀ v ∈ U, h ≤ (L v).card)
    (hi : ∀ v ∈ U, ((L v).card:ℝ) ≤ h+2*K.a t*s) :
    Rows.Available U L q (K.a t) := by
  let D := max h (U.sup fun v => (L v).card)
  have hs : s ≤ D := hh.trans (le_max_left _ _)
  have hD : (D:ℝ) ≤ h+2*K.a t*s := by
    have h0 := K.cp.trans_le (K.bottom t)
    let y := (h:ℝ)+2*K.a t*s
    have hy : 0 ≤ y := by unfold y; positivity
    apply (Nat.le_floor_iff hy).mp
    refine max_le ((Nat.le_floor_iff hy).mpr (le_add_of_nonneg_right (by positivity)))
      (Finset.sup_le (fun v hv => (Nat.le_floor_iff hy).mpr (hi v hv)))
  refine ⟨lin,K.tiny t ht,K.cp.trans_le (K.bottom t),D,K.r,K.c,K.cp,K.bottom t,K.large D hs,
    fun v hv => (Finset.le_sup (f:=fun u => (L u).card) hv).trans (le_max_right _ _),?_⟩
  intro F hf v hv
  exact Rows.good_count (K.cp.le.trans (K.bottom t)) lin (size.trans (K.high t)) K.rp (K.low t)
    hs (fun u hu => hD.trans (add_le_add (Nat.cast_le.mpr (lo u hu)) le_rfl)) hf hv
end Config
end Batch
