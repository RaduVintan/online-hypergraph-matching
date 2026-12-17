module

public import Matching.Gain

@[expose] public section


/-! The interface with the matching problem. Vertices are natural numbers.
    We number arrivals from 0. An input of length n is represented by
    the first n entries of any extension, and neither decision nor law
    uses the extension. -/
open Finset
open scoped Classical
noncomputable section
namespace Gain

theorem mean_ext {P Q : Mean} (h : ∀ x, P x = Q x) : P = Q := by
  cases P; cases Q; simp only [Mean.mk.injEq]; exact funext h

namespace Stream
variable (A B : Stream) {n i j : ℕ}
def output (n : ℕ) (w : Ω) := (range n).filter fun i => A.take i w = 1
lemma output_size (n) (w : Ω) :
    ((A.output n w).card:ℝ) = (∑ i ∈ range n, A.take i) w := by
  rw [output,card_filter,Nat.cast_sum,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rcases A.boolT i w with h|h <;> simp [h]
lemma output_disjoint (w : Ω) (h : i < j) (hi : A.take i w = 1) (hj : A.take j w = 1) :
    Disjoint (A.e i) (A.e j) := by
  apply disjoint_left.mpr
  intro v hv hu
  have hx := A.monoI h v w
  rw [A.update,ite_eq_left hv,Pi.add_apply,hi] at hx
  have he : A.N j w = 0 := by
    by_contra hn
    simp [take,F,vacant,hn] at hj
  linarith [A.empty j w he hu,A.posI i v w]

lemma feasible (n w) : A.Opt n (A.output n w) := by
  refine ⟨filter_subset _ _,?_⟩
  intro i hi j hj h
  rcases lt_or_gt_of_ne h with h|h
  · exact A.output_disjoint w h (mem_filter.mp hi).2 (mem_filter.mp hj).2
  · exact (A.output_disjoint w h (mem_filter.mp hj).2 (mem_filter.mp hi).2).symm

lemma same_I (he : ∀ j < n, A.e j = B.e j) : A.I n = B.I n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ih (fun j hj => he j (by omega))
    funext v; rw [I,I,h,he n (by omega)]

lemma same_N (he : ∀ j ≤ i, A.e j = B.e j) : A.N i = B.N i := by
  rw [N,N,he i le_rfl,A.same_I B (fun j hj => he j (le_of_lt hj))]
lemma same_take (he : ∀ j ≤ i, A.e j = B.e j) {w w' : Ω}
    (hw : ∀ j ≤ i, w j = w' j) : A.take i w = B.take i w' := by
  have hI : ∀ n ≤ i, ∀ v, A.I n v w = B.I n v w' := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn v
      rw [I,I,he n (by omega)]
      have hh : (∑ u ∈ B.e n, A.I n u) w = (∑ u ∈ B.e n, B.I n u) w' := by
        rw [Finset.sum_apply,Finset.sum_apply]
        exact sum_congr rfl fun u _ => ih (by omega) _
      split <;> simp [vacant,bit,hw n (by omega),hh,ih (by omega)]
  have hh : A.N i w = B.N i w' := by
    rw [N,N,Finset.sum_apply,Finset.sum_apply,he i le_rfl]; exact sum_congr rfl fun u _ => hI i le_rfl _
  simp [take,F,vacant,bit,hh,hw i le_rfl]

lemma same_law (hk : A.k = B.k) (he : ∀ j < n, A.raw j = B.raw j) : A.law n = B.law n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hb : A.b n = B.b n := by unfold b; rw [he n (by omega),hk]
    have h := ih (fun j hj => he _ (by omega))
    apply mean_ext
    intro f
    rw [law,law]
    dsimp only [Mean.push]
    rw [h,hb]

def put (i : ℕ) (p : ℝ) : Stream := {A with raw := Function.update A.raw i p}
def schedule (s : ℕ → ℝ) : Stream := {A with raw := s}
lemma old_law (hi : i ≤ n) (p : ℝ) : (A.put n p).law i = A.law i :=
  (A.put n p).same_law A rfl fun j hj => Function.update_of_ne (by omega : j ≠ n) _ _
lemma old_b (hi : i < n) (p : ℝ) : (A.put n p).b i = A.b i := by
  simp [b,put,Function.update_of_ne hi.ne]
lemma old_F (n i) (p : ℝ) : (A.put n p).F i = A.F i := by
  unfold F; rw [(A.put n p).same_N A (fun _ _ => rfl)]
lemma old_R (n i) (p : ℝ) : (A.put n p).R i = A.R i := by
  unfold R; rw [old_F,(A.put n p).same_N A (fun _ _ => rfl)]
lemma old_Q (hi : i ≤ n) (p : ℝ) : (A.put n p).Q i = A.Q i := by
  rw [Q,old_law _ hi,old_F];rfl
lemma old_slack (hi : i < n) (p : ℝ) : (A.put n p).slack i = A.slack i := by
  unfold slack x; rw [old_Q _ hi.le,old_b _ hi,old_R,old_law _ hi.le];rfl
lemma old_err (hi : i < n) (p : ℝ) : (A.put n p).err i = A.err i := by
  unfold err γ; rw [old_Q _ hi.le,old_b _ hi,old_R,old_law _ hi.le];rfl
end Stream

abbrev Edges := ℕ → Finset ℕ
def Matching (e : Edges) (n : ℕ) (M : Finset ℕ) :=
  M ⊆ range n ∧ (↑M : Set ℕ).PairwiseDisjoint e

def pad (k i : ℕ) (s : Finset ℕ) :=
  (s.image (fun v => 2*v)) ∪ ((range (k-s.card)).image (fun j => 2*Nat.pair i j+1))

lemma pad_size {k i : ℕ} {s : Finset ℕ} (hs : s.card ≤ k) : (pad k i s).card = k := by
  have hd : Disjoint (s.image (fun v => 2*v)) ((range (k-s.card)).image
      (fun j => 2*Nat.pair i j+1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,e⟩ := mem_image.mp hy
    omega
  have hi : Function.Injective (fun j => 2*Nat.pair i j+1) := by
    intro x y h
    simp only at h
    exact (Nat.pair_eq_pair.mp (show Nat.pair i x = Nat.pair i y by omega)).2
  rw [pad,card_union_of_disjoint hd,card_image_of_injective _ (by
    intro x y h; simp at h;omega),card_image_of_injective _ hi,card_range]; omega

lemma pad_disjoint {k i j : ℕ} {u v : Finset ℕ} (h : i ≠ j) :
    Disjoint (pad k i u) (pad k j v) ↔ Disjoint u v := by
  constructor
  · intro d
    exact disjoint_left.mpr fun a ha ha' => disjoint_left.mp d
      (mem_union_left _ (mem_image_of_mem (fun x => 2*x) ha))
      (mem_union_left _ (mem_image_of_mem (fun x => 2*x) ha'))
  · intro d
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy <;>
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx <;> obtain ⟨b,hb,e⟩ := mem_image.mp hy
    · have he : a = b := by omega
      exact disjoint_left.mp d ha (he.symm ▸ hb)
    · omega
    · omega
    · exact h (Nat.pair_eq_pair.mp (show Nat.pair i a = Nat.pair j b by omega)).1

def uniform {k} (h : 3 ≤ k) (e : Edges) (he : ∀ i, (e i).card ≤ k) : Stream :=
  ⟨k,h,fun i => pad k i (e i), fun i => pad_size (he i),fun _ => 0⟩

end Gain
