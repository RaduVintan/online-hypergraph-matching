module

public import Matching.Board

@[expose] public section


/-! Arbitrary private randomness is represented by its law on the finite
    output space. Even previous winners can be disclosed to the algorithm. -/
noncomputable section
open Finset
open scoped Classical
namespace Batch
variable {B q : ℕ} {R P V : Type} [Fintype R]
abbrev Slot (B q : ℕ) (R : Type) := Fin B × Fin q × R
variable (G : Game B q R P V)
def edgeAt (w : Hist B q) (x : Slot B q R) := G.edge w x.1 x.2.1 x.2.2
def Matching (w : Hist B q) (S : Finset (Slot B q R)) :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Apart (edgeAt G w x) (edgeAt G w y)
def Optimal (w : Hist B q) (n : ℕ) :=
  (∃ S, Matching G w S ∧ S.card = n) ∧ ∀ S, Matching G w S → S.card ≤ n

lemma optimum (w : Hist B q) : Optimal G w (B * Fintype.card R) := by
  let f : Fin B × R → Slot B q R := fun x => (x.1, w x.1,x.2)
  have inj : Function.Injective f := by rintro ⟨i,r⟩ ⟨j,t⟩ h; simp [f] at h; simp [h]
  constructor
  · refine ⟨univ.image f, ?_, by rw [card_image_of_injective _ inj, card_univ]; simp⟩
    intro x hx y hy ne
    obtain ⟨⟨i,r⟩,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hy
    change Apart (G.edge w i (w i) r) (G.edge w j (w j) t)
    rcases lt_trichotomy i j with lt|eq|gt
    · exact (G.future w i j lt _ _ _ _).mpr rfl
    · subst j; exact G.within w i _ _ _ (fun e => ne (by rw [e]))
    · exact fun u h => (G.future w j i gt _ _ _ _).mpr rfl u h.symm
  · intro S hs
    rw [show B * Fintype.card R = (univ : Finset (Fin B × R)).card by simp]
    apply card_le_card_of_injOn (fun x => (x.1,x.2.2)) (fun x _ => mem_univ _)
    rintro ⟨i,c,r⟩ hx ⟨j,d,t⟩ hy he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    by_contra h
    exact G.marker w i c d r (hs _ hx _ hy h)

abbrev Law (B q : ℕ) (R : Type) := Hist B q → Finset (Slot B q R) → ℝ
def marg (μ : Law B q R) (w : Hist B q) (x : Slot B q R) : ℝ :=
  ∑ S, if x ∈ S then μ w S else 0
def payoff (μ : Law B q R) (w : Hist B q) : ℝ := ∑ S, μ w S * S.card

structure Legal (μ : Law B q R) : Prop where
  pos : ∀ w S, 0 ≤ μ w S
  prob : ∀ w, ∑ S, μ w S = 1
  support : ∀ w S, μ w S ≠ 0 → Matching G w S
  prefix_eq : ∀ w w' i, (∀ j < i, w j = w' j) → ∀ c r, marg μ w (i,c,r) = marg μ w' (i,c,r)

lemma paid (μ : Law B q R) (w : Hist B q) :
    ∑ x, marg μ w x = payoff μ w := by
  unfold marg payoff
  rw [sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← sum_filter, show (univ.filter fun x => x ∈ S) = S by ext; simp, sum_const,nsmul_eq_mul, mul_comm]

def losses (w : Hist B q) (r : R) : Finset (Slot B q R) :=
  univ.filter fun x => x.2.2 = r ∧ x.2.1 ≠ w x.1

lemma loss_clique (w : Hist B q) (r : R) (S : Finset (Slot B q R)) (hs : Matching G w S) :
    ((losses w r) ∩ S).card ≤ 1 := by
  apply card_le_one.mpr
  rintro ⟨i,c,t⟩ hx ⟨j,d,u⟩ hy
  simp only [losses,mem_inter,mem_filter,mem_univ,true_and] at hx hy
  obtain ⟨⟨rfl,hc⟩,hx⟩ := hx
  obtain ⟨⟨rfl,hd⟩,hy⟩ := hy
  by_contra ne
  rcases lt_trichotomy i j with lt|eq|gt
  · exact hc ((G.future w i j lt _ _ _ _).mp (hs _ hx _ hy ne))
  · subst j; exact G.marker w i c d _ (hs _ hx _ hy ne)
  · exact hd ((G.future w j i gt _ _ _ _).mp (hs _ hy _ hx (Ne.symm ne)))

lemma loss_one {μ : Law B q R} (h : Legal G μ) (w : Hist B q) (r : R) :
    ∑ x ∈ losses w r, marg μ w x ≤ 1 := by
  unfold marg
  rw [sum_comm, ← h.prob w]
  apply sum_le_sum
  intro S _
  rw [← sum_filter, show ((losses w r).filter fun x => x ∈ S) = losses w r ∩ S by ext; simp,
    sum_const,nsmul_eq_mul]
  by_cases he : μ w S = 0
  · rw [he,mul_zero]
  have h1 : (((losses w r) ∩ S).card : ℝ) ≤ 1 := by
    exact_mod_cast loss_clique G w r S (h.support w S he)
  exact mul_le_of_le_one_left (h.pos w S) h1

lemma loss_bound {μ : Law B q R} (h : Legal G μ) (w : Hist B q) :
    ∑ x : Slot B q R, (if x.2.1 = w x.1 then 0 else marg μ w x) ≤ (Fintype.card R : ℝ) := by
  have H := sum_le_sum (s := univ) (fun r _ => loss_one G h w r)
  simp only [losses,sum_filter] at H
  rw [sum_comm] at H
  simpa [ite_and] using H

lemma win_mean {μ : Law B q R} (h : Legal G μ) (x : Slot B q R) :
    q * (∑ w, if x.2.1 = w x.1 then marg μ w x else 0) =
      ∑ w, marg μ w x := by
  rcases x with ⟨i,c,r⟩
  let F := fun d : Fin q => ∑ w, if d = w i then marg μ w (i,c,r) else 0
  have he (d : Fin q) : F c = F d := by
    let t := fun j => if j = i then Equiv.swap c d else Equiv.refl (Fin q)
    let e : Hist B q ≃ Hist B q := Equiv.piCongrRight t
    apply Fintype.sum_equiv e
    intro w
    have ef (j : Fin B) : e w j = t j (w j) := rfl
    have eq : c = w i ↔ d = (e w) i := by
      rw [ef,show t i = Equiv.swap c d by simp [t]]
      simpa using ((Equiv.swap c d).injective.eq_iff (a := c) (b := w i)).symm
    have hw : ∀ j < i, w j = (e w) j := by
      intro j hj; rw [ef]; simp [t,hj.ne]
    simp only [h.prefix_eq w (e w) i hw c r, eq]
  calc
    _ = ∑ _ : Fin q, F c := by simp [F]
    _ = ∑ d, F d := Finset.sum_congr rfl (fun d _ => he d)
    _ = _ := by unfold F; rw [sum_comm]; simp

lemma expected {μ : Law B q R} (h : Legal G μ) :
    (q-1 : ℝ) * (∑ w, payoff μ w) ≤
      q * Fintype.card (Hist B q) * (Fintype.card R : ℝ) := by
  have H := sum_le_sum (s:=univ) (fun w _ => loss_bound G h w)
  rw [sum_const,card_univ,nsmul_eq_mul] at H
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg q))
  simp_rw [← paid μ]
  rw [sum_comm, sum_comm (f:= fun w (x : Slot B q R) => if x.2.1 = w x.1 then (0:ℝ) else marg μ w x),
    mul_sum,mul_sum]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  have hw := win_mean G h x
  have he : ∑ w, (if x.2.1 = w x.1 then (0 : ℝ) else marg μ w x) =
      (∑ w, marg μ w x) - (∑ w, if x.2.1 = w x.1 then marg μ w x else 0) := by
    rw [← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split <;> ring
  rw [he]; linear_combination hw
end Batch
