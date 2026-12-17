module

public import Matching.Base

@[expose] public section


/-! A deterministic two-branch potential for weighted matchings in
    bounded rank linear hypergraphs. Probabilities only interpolate
    two possible continuations. -/
noncomputable section
open Finset
open scoped Classical
namespace Round

def sqp (x : ℝ) := (max x 0)^2
lemma sq_pos (x : ℝ) : 0 ≤ sqp x := sq_nonneg _
lemma sq_le {x y : ℝ} (h : x ≤ y) : sqp x ≤ sqp y := by
  unfold sqp; exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max h le_rfl) _
lemma sq_inc (x d : ℝ) : sqp (x+d) ≤ sqp x + 2*max x 0*d + d^2 := by
  unfold sqp
  by_cases h : 0 ≤ x
  · rw [max_eq_left h]
    rcases le_total 0 (x+d) with h|h
    · rw [max_eq_left h]; exact le_of_eq (by ring)
    · rw [max_eq_right h]; nlinarith [sq_nonneg (x+d)]
  · rw [max_eq_right (le_of_not_ge h)]
    rcases le_total 0 (x+d) with hu|hu
    · rw [max_eq_left hu]; nlinarith
    · rw [max_eq_right hu]; nlinarith

lemma sq_avg {t a b r n p x : ℝ} (ht : 0 ≤ t) (h1 : t ≤ r*b) (h2 : t ≤ n*b)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hpb : p ≤ b) :
    p*sqp (x-a*t) + (1-p)*sqp (x+a*t*p/(1-p)) ≤
      sqp x + 2*r*b^3*n := by
  have hd : 0 < 1-p := by linarith
  have aux : (a*t)^2 ≤ r*b*(n*b) := by
    have h : a*t ≤ t := mul_le_of_le_one_left ht ha'
    exact (sq (a*t) ▸ mul_le_mul (h.trans h1) (h.trans h2) (mul_nonneg ha ht) (ht.trans h1))
  have h3 : p/(1-p) ≤ 2*b := by
    apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg (hp.trans hpb) (show 0 ≤ 1/2-p by linarith)]
  calc
    _ ≤ p*(sqp x+2*max x 0*(-(a*t))+(-(a*t))^2) +
          (1-p)*(sqp x+2*max x 0*(a*t*p/(1-p))+(a*t*p/(1-p))^2) := by
      rw [sub_eq_add_neg x]
      exact add_le_add (mul_le_mul_of_nonneg_left (sq_inc _ _) hp)
        (mul_le_mul_of_nonneg_left (sq_inc _ _) hd.le)
    _ = sqp x + p/(1-p)*(a*t)^2 := by field_simp; ring
    _ ≤ _ := by
      have H := mul_le_mul h3 aux (sq_nonneg _) (by linarith)
      linarith

set_option linter.unusedSectionVars false
variable {E V : Type} [DecidableEq E] [DecidableEq V] {r : ℕ} {c b x : ℝ}
structure Data (E V : Type) where
  U : Finset V
  all : Finset E
  N : E → Finset V
  w : E → ℝ
  r : ℕ
  c : ℝ
  b : ℝ
  x : ℝ
  rank : ∀ e ∈ all, (N e).card ≤ r
  verts : ∀ e ∈ all, N e ⊆ U
  lin : ∀ i ∈ all, ∀ j ∈ all, i ≠ j → ∀ v ∈ N i, v ∈ N j → ∀ u ∈ N i, u ∈ N j → v = u
  pos : ∀ e ∈ all, 0 ≤ w e
  cp : 0 < c
  cu : c ≤ 1
  bp : 0 ≤ b
  bu : b ≤ 1/2
  xb : x ≤ b*c^r

namespace Data
variable (A : Data E V) (S : Finset E) (z : E → ℝ) (P : V → ℝ)

def near (i j : E) := ¬Disjoint (A.N i) (A.N j)
def row (v : V) := S.filter (fun i => v ∈ A.N i)
def fill (v : V) := ∑ j ∈ A.row S v, z j
def risk (v : V) := 3*A.c + P v * (A.fill S z v - 1)
def expense (v : V) := A.b * A.fill S A.w v
def pot (v : V) := A.expense S v * sqp (A.risk S z P v)
def impact (i : E) (v : V) := (A.row A.all v).filter fun j => A.near j i
def budget (i : E) (v : V) : ℝ :=
  A.expense A.all v * (2 * A.r * A.b^3 * (A.impact i v).card)
def due (i : E) : ℝ := ∑ v ∈ A.U, A.budget i v
def net : ℝ := A.c^2*(∑ i ∈ S, z i*A.w i) - (∑ v ∈ A.U, A.pot S z P v) - ∑ i ∈ S, A.due i

structure Safe : Prop where
  sub : S ⊆ A.all
  p : ∀ v, A.c ≤ P v
  u : ∀ v, P v ≤ 1
  pos : ∀ e ∈ S, 0 ≤ z e
  inv : ∀ e ∈ S, z e * (∏ v ∈ A.N e, P v) ≤ A.x

variable {A S z P}
lemma Safe.bound (hs : A.Safe S z P) {e : E} (he : e ∈ S) : z e ≤ A.b := by
  have hpos := A.cp
  apply le_of_mul_le_mul_right _ (pow_pos hpos A.r)
  apply le_trans _ ((hs.inv _ he).trans A.xb)
  apply mul_le_mul_of_nonneg_left _ (hs.pos _ he)
  refine (pow_le_pow_of_le_one hpos.le A.cu (A.rank e (hs.sub he))).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun _ _ => hpos.le) (fun v _ => hs.p v)

variable (A S z P)
def rate (i : E) := if ∀ v ∈ A.N i, 2*A.c ≤ P v then z i else 0
def upd (i : E) (p : ℝ) (v : V) := P v * (if v ∈ A.N i then 1-p else 1)
def step (i : E) (t : ℝ) (j : E) := z j * (if A.near j i then t else 1)

variable {A S z P} {i : E}
structure Trial (A : Data E V) (i : E) (S : Finset E) (z : E → ℝ) (P : V → ℝ) : Prop where
  out : i ∉ S
  safe : A.Safe (insert i S) z P

namespace Trial
variable (h : A.Trial i S z P)
include h
lemma hi : i ∈ A.all := h.safe.sub (mem_insert_self _ _)
lemma sub : S ⊆ A.all := (subset_insert i S).trans h.safe.sub
lemma rb : 0 ≤ A.rate z P i ∧ A.rate z P i ≤ z i := by
  have H := h.safe.pos i (mem_insert_self _ _)
  unfold rate; split <;> simp [H]
lemma rp : 0 ≤ A.rate z P i := h.rb.1
lemma bb : A.rate z P i ≤ A.b := h.rb.2.trans (h.safe.bound (mem_insert_self _ _))
lemma ru : A.rate z P i ≤ 1/2 := h.bb.trans A.bu
lemma dp : 0 < 1-A.rate z P i := by linarith [h.ru]

lemma next {t : ℝ} (ht : 0 ≤ t) (ht' : t*(1-A.rate z P i) ≤ 1) :
    A.Safe S (A.step z i t) (A.upd P i (A.rate z P i)) := by
  let p := A.rate z P i
  have hp := A.cp
  refine ⟨h.sub,?_,?_,?_,?_⟩
  · intro v
    unfold upd
    split
    next hv =>
      by_cases H : ∀ u ∈ A.N i, 2*A.c ≤ P u
      · nlinarith [mul_nonneg (show 0 ≤ P v by linarith [h.safe.p v])
          (show 0 ≤ 1/2-A.rate z P i by linarith [h.ru]), H v hv]
      · simpa [rate,H] using h.safe.p v
    · simpa using h.safe.p v
  · intro v
    apply (mul_le_of_le_one_right (hp.le.trans (h.safe.p v)) _).trans (h.safe.u v)
    split <;> linarith [h.rp]
  · intro j hj
    apply mul_nonneg (h.safe.pos j (mem_insert_of_mem hj))
    split <;> linarith
  · intro j hj
    have hji : j ≠ i := by rintro rfl; exact h.out hj
    unfold upd step
    rw [prod_mul_distrib, prod_ite_one _ _ (fun v hv u hu vi ui =>
      A.lin j (h.sub hj) i h.hi hji v hv vi u hu ui)]
    have he : A.near j i ↔ ∃ v ∈ A.N j, v ∈ A.N i := not_disjoint_iff
    simp only [← he]
    have H := h.safe.inv j (mem_insert_of_mem hj)
    split
    · have hz := h.safe.pos j (mem_insert_of_mem hj)
      have H0 : 0 ≤ z j * ∏ v ∈ A.N j, P v :=
        mul_nonneg hz (prod_nonneg (fun v _ => hp.le.trans (h.safe.p v)))
      exact le_trans (le_of_eq (by ring : z j * t * ((∏ v ∈ A.N j, P v)*(1-A.rate z P i)) =
        (z j * ∏ v ∈ A.N j, P v)*(t*(1-A.rate z P i)))) ((mul_le_of_le_one_right H0 ht').trans H)
    · simpa using H
end Trial


lemma expense_pos (h : S ⊆ A.all) (v : V) : 0 ≤ A.expense S v :=
  mul_nonneg A.bp (sum_nonneg fun j hj => A.pos j (h (mem_filter.mp hj).1))
lemma expense_le (h : S ⊆ A.all) (v : V) : A.expense S v ≤ A.expense A.all v :=
  mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ h) (fun j hj _ => A.pos j (mem_filter.mp hj).1)) A.bp

lemma row_ins (A : Data E V) (z : E → ℝ) (v : V) (hi : i ∉ S) :
    A.fill (insert i S) z v = A.fill S z v + if v ∈ A.N i then z i else 0 := by
  simp [fill,row,sum_filter,hi,add_comm]

lemma aff (A : Data E V) (S : Finset E) (z : E → ℝ) (i : E) (t : ℝ) (v : V) :
    A.fill S (A.step z i t) v =
      A.fill S z v + (t-1)*(∑ j ∈ (A.row S v).filter (fun j => A.near j i), z j) := by
  unfold fill step
  rw [sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split <;> ring

lemma small_impact (A : Data E V) (hi : i ∈ A.all) {v : V} (hv : v ∉ A.N i) :
    (A.impact i v).card ≤ A.r := by
  let F := fun u => (A.row A.all v).filter fun j => u ∈ A.N j
  have hsub : A.impact i v ⊆ (A.N i).biUnion F := by
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨u,hu,hu'⟩ := not_disjoint_iff.mp h
    exact mem_biUnion.mpr ⟨u,hu',mem_filter.mpr ⟨hj,hu⟩⟩
  have h1 (u) (hu : u ∈ A.N i) : (F u).card ≤ 1 := by
    apply card_le_one.mpr
    intro j hj k hk
    simp only [F,row,mem_filter] at hj hk
    by_contra ne
    exact hv ((A.lin j hj.1.1 k hk.1.1 ne v hj.1.2 hk.1.2 u hj.2 hk.2).symm ▸ hu)
  refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
  simpa using (sum_le_sum h1).trans (by simpa using A.rank i hi : ∑ _ ∈ A.N i, 1 ≤ A.r)

namespace Trial
variable (h : A.Trial i S z P)
include h
lemma evolve (v : V) :
    let p := A.rate z P i
    let a := A.upd P i p
    p*sqp (A.risk S (A.step z i 0) a v) +
    (1-p)*sqp (A.risk S (A.step z i (1/(1-p))) a v) ≤
    sqp (A.risk (insert i S) z P v) + 2*A.r*A.b^3*(A.impact i v).card := by
  let p := A.rate z P i
  have hp : 0 ≤ p := h.rp
  have hd : 0 < 1-p := h.dp
  have hv0 : 0 ≤ P v := A.cp.le.trans (h.safe.p v)
  have H (j) (hj : j ∈ A.row S v) : 0 ≤ z j ∧ z j ≤ A.b :=
    ⟨h.safe.pos j (mem_insert_of_mem (mem_filter.mp hj).1),
     h.safe.bound (mem_insert_of_mem (mem_filter.mp hj).1)⟩
  by_cases hvi : v ∈ A.N i
  · have hh (t : ℝ) : A.fill S (A.step z i t) v = A.fill S z v * t := by
      unfold fill step
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_left (show A.near j i from not_disjoint_iff.mpr ⟨v,(mem_filter.mp hj).2,hvi⟩)]
    have hb (t : ℝ) (ht : (1-p)*t ≤ 1) :
        A.risk S (A.step z i t) (A.upd P i p) v ≤ A.risk (insert i S) z P v := by
      unfold risk upd
      rw [ite_eq_left hvi,hh,row_ins A z v h.out,ite_eq_left hvi]
      have hf : 0 ≤ A.fill S z v := sum_nonneg (fun j hj => (H j hj).1)
      have hu : p ≤ z i := h.rb.2
      nlinarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hv0 hf),mul_le_mul_of_nonneg_left hu hv0]
    have ht : (1-p)*(1/(1-p)) ≤ 1 := by rw [mul_one_div,div_self hd.ne']
    have h1 := mul_le_mul_of_nonneg_left (sq_le (hb 0 (by simp))) hp
    have h2 := mul_le_mul_of_nonneg_left (sq_le (hb _ ht)) hd.le
    have hn : 0 ≤ 2*A.r*A.b^3*(A.impact i v).card := by have := A.bp; positivity
    dsimp only
    change p*_ + (1-p)*_ ≤ _
    linarith only [h1,h2,hn]
  · let J := (A.row S v).filter fun j => A.near j i
    let t := ∑ j ∈ J, z j
    have subJ : J ⊆ A.impact i v := filter_subset_filter _ (filter_subset_filter _ h.sub)
    have ht : 0 ≤ t := sum_nonneg fun j hj => (H j (mem_filter.mp hj).1).1
    have hn : t ≤ ((A.impact i v).card:ℝ)*A.b := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card subJ)) A.bp)
      simpa [nsmul_eq_mul] using sum_le_card_nsmul J z A.b
        (fun j hj => (H j (mem_filter.mp hj).1).2)
    have hr := hn.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (A.small_impact h.hi hvi)) A.bp)
    have H1 (u : ℝ) :
        A.risk S (A.step z i u) (A.upd P i p) v =
        A.risk (insert i S) z P v + P v*t*(u-1) := by
      unfold risk upd
      rw [ite_eq_right hvi,aff,row_ins A z v h.out,ite_eq_right hvi]
      unfold t J
      ring
    change p*sqp (A.risk S (A.step z i 0) (A.upd P i p) v) +
      (1-p)*sqp (A.risk S (A.step z i (1/(1-p))) (A.upd P i p) v) ≤ _
    rw [H1,H1,show P v*t*(0-1) = -(P v*t) by ring,← sub_eq_add_neg,
      show P v*t*(1/(1-p)-1) = P v*t*p/(1-p) by field_simp; ring]
    exact sq_avg ht hr hn hv0 (h.safe.u v) hp h.ru h.bb


lemma pay :
    let p := A.rate z P i
    let a := A.upd P i p
    A.c^2*((z i-p)*A.w i) +
      (p*(∑ v ∈ A.U, A.pot S (A.step z i 0) a v) +
       (1-p)*(∑ v ∈ A.U, A.pot S (A.step z i (1/(1-p))) a v)) ≤
      (∑ v ∈ A.U, A.pot (insert i S) z P v) + A.due i := by
  let p := A.rate z P i
  let a := A.upd P i p
  let R := fun v => A.risk (insert i S) z P v
  let saved := fun v => if v ∈ A.N i then A.b*A.w i*sqp (R v) else 0
  have bp := A.bp
  have wi := A.pos i h.hi
  have hsave (v : V) : 0 ≤ saved v := by
    unfold saved; split
    · exact mul_nonneg (mul_nonneg bp wi) (sq_pos _)
    · exact le_rfl
  have H : A.c^2*((z i-p)*A.w i) ≤ ∑ v ∈ A.U, saved v := by
    unfold p rate
    split
    · simpa using sum_nonneg (fun v (_: v ∈ A.U) => hsave v)
    next H =>
      push Not at H
      obtain ⟨v,hv,hh⟩ := H
      refine le_trans ?_ (single_le_sum (fun v _ => hsave v) (A.verts i h.hi hv))
      unfold saved
      rw [ite_eq_left hv,sub_zero,mul_comm (A.c^2)]
      have hpv := A.cp.le.trans (h.safe.p v)
      have hnon : 0 ≤ A.fill (insert i S) z v :=
        sum_nonneg (fun j hj => h.safe.pos j (mem_filter.mp hj).1)
      have hl : A.c ≤ R v := by
        unfold R risk; nlinarith [mul_nonneg hpv hnon]
      have hl' : A.c^2 ≤ sqp (R v) := by
        simpa [sqp, max_eq_left A.cp.le] using sq_le hl
      exact mul_le_mul (mul_le_mul_of_nonneg_right (h.safe.bound (mem_insert_self _ _)) wi)
        hl' (sq_nonneg _) (mul_nonneg bp wi)
  refine le_trans (add_le_add H le_rfl) ?_
  unfold due
  simp only [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have he := mul_le_mul_of_nonneg_left (h.evolve v) (expense_pos h.sub v)
  have hu := mul_le_mul_of_nonneg_right (expense_le h.sub v)
    (show (0:ℝ) ≤ 2 * A.r * A.b ^ 3 * (A.impact i v).card by positivity)
  have eqn : A.pot (insert i S) z P v = A.expense S v*sqp (R v) + saved v := by
    unfold pot expense saved R
    rw [row_ins A A.w v h.out]; split <;> ring
  rw [eqn]
  unfold pot budget R
  linarith only [he,hu]

lemma net_step :
    let p := A.rate z P i
    let a := A.upd P i p
    A.net (insert i S) z P ≤
    p*(A.c^2*A.w i + A.net S (A.step z i 0) a) +
      (1-p)*A.net S (A.step z i (1/(1-p))) a := by
  let p := A.rate z P i
  have hd := h.dp
  have e : p * (∑ j ∈ S, A.step z i 0 j*A.w j) +
      (1-p)*(∑ j ∈ S, A.step z i (1/(1-p)) j*A.w j) =
      ∑ j ∈ S, z j*A.w j := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold step
    have : 0 < 1-p := hd
    split
    · field_simp; ring
    · ring
  have he := congrArg (fun t => A.c^2*t) e
  have hu := h.pay
  dsimp only [net, p] at he hu ⊢
  rw [sum_insert h.out, sum_insert h.out]
  linarith only [he,hu]
end Trial

lemma extract (hs : A.Safe S z P) :
    ∃ M ⊆ S, (∀ j ∈ M, 0 < z j) ∧ (∀ j ∈ M, ∀ k ∈ M, j ≠ k → Disjoint (A.N j) (A.N k)) ∧
      A.net S z P ≤ A.c^2 * ∑ j ∈ M, A.w j := by
  induction S using Finset.induction_on generalizing z P with
  | empty => exact ⟨∅, by simp [net,pot,expense,fill,row]⟩
  | @insert i S hi ih =>
    have h : A.Trial i S z P := ⟨hi,hs⟩
    let p := A.rate z P i
    let a := A.upd P i p
    have hd : 0 < 1-p := h.dp
    obtain ⟨M,hM,hz,hl,hnet⟩ := ih (h.next (t:=1/(1-p)) (by positivity) (div_mul_cancel₀ 1 hd.ne').le)
    by_cases good : A.net (insert i S) z P ≤ A.c^2 * ∑ j ∈ M, A.w j
    · refine ⟨M,hM.trans (subset_insert _ _),?_,hl,good⟩
      intro j hj
      have H := hz j hj
      by_contra hh
      have H0 := le_antisymm (le_of_not_gt hh) (hs.pos _ (mem_insert_of_mem (hM hj)))
      simp [step,H0] at H
    obtain ⟨T,hT,hTz,hTl,ht⟩ := ih (h.next (t:=0) le_rfl (by simp))
    have h2 := mul_lt_mul_of_pos_left (hnet.trans_lt (not_le.mp good)) hd
    have hh := h.net_step
    change A.net _ _ _ ≤ p * (A.c^2*A.w i+A.net S (A.step z i 0) a) +
      (1-p)*A.net S (A.step z i (1/(1-p))) a at hh
    have h3 : p * A.net (insert i S) z P < p * (A.c^2*A.w i+A.net S (A.step z i 0) a) := by
      unfold a p at *
      linarith only [hh,h2]
    have pp : 0 < p := lt_of_le_of_ne h.rp (by intro e; rw [show p = 0 from e.symm] at h3; simp at h3)
    have hz' (j) (hj : j ∈ T) : Disjoint (A.N i) (A.N j) ∧ 0 < z j := by
      have H := hTz j hj
      by_cases hv : A.near j i
      · simp [step,hv] at H
      exact ⟨(not_not.mp hv).symm,by simpa [step,hv] using H⟩
    refine ⟨insert i T,insert_subset_insert i hT,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact pp.trans_le h.rb.2
      · exact (hz' j hj).2
    · intro j hj k hk hne
      rcases mem_insert.mp hj with ej|hjT <;> rcases mem_insert.mp hk with ek|hkT
      · exact (hne (ej.trans ek.symm)).elim
      · rw [ej]; exact (hz' _ hkT).1
      · rw [ek]; exact (hz' _ hjT).1.symm
      · exact hTl j hjT k hkT hne
    · rw [sum_insert (fun he => hi (hT he)), mul_add]
      exact (lt_of_mul_lt_mul_left h3 pp.le).le.trans (add_le_add le_rfl ht)
end Data
end Round

