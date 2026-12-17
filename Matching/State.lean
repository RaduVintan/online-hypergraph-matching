module

public import Matching.Config
public import Matching.Board

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Batch

abbrev Name (N : ℕ) := Fin N ⊕ ℕ
abbrev Point (N : ℕ) := Fin N × Fin N
abbrev Spare (s : ℕ) := Fin (3*s)
def old {N : ℕ} (n : ℕ) : Name N → Prop
  | .inl _ => True
  | .inr j => j < n
def fresh {N q : ℕ} (n : ℕ) (c : Fin q) : Name N := .inr (n+c.val)
lemma fresh_inj {N q n : ℕ} : Function.Injective (fresh (N:=N) (q:=q) n) := by
  intro i j h; simp [fresh] at h; exact Fin.ext h

variable {N T s q t n : ℕ}
structure State (N s : ℕ) where
  U : Finset (Name N)
  L : Name N → Finset (Point N)
  supply : Name N → Finset (Spare s)
  m : Name N → ℕ

def State.W (X : State N s) (v : Name N) := weight (X.m v)
def State.phi (X : State N s) := ∑ v ∈ X.U, X.W v

structure Valid (K : Config N T s q) (t n : ℕ) (X : State N s) : Prop where
  bound : t ≤ T
  used : ∀ v ∈ X.U, old n v
  count : X.U.card ≤ N+q*t
  main : ∀ u, Sum.inl u ∈ X.U
  col : ∀ u, ∀ x ∈ X.L (.inl u), x.1 = u
  closed : ∀ v ∈ X.U, ∀ x ∈ X.L v, x ∈ X.L (.inl x.1)
  linear : Rows.Linear X.U X.L
  size : ∀ v ∈ X.U, (X.L v).card = T-t+s+X.m v
  reserve : ∀ v ∈ X.U, 2*s ≤ (X.supply v).card + X.m v
  budget : X.phi ≤ exp (K.a t*s)

variable {K : Config N T s q} {X : State N s}

def initial (K : Config N T s q) : State N s where
  U := univ.image Sum.inl
  L := Sum.elim (fun u => (univ : Finset (Fin (T+s))).image fun j =>
    (u,⟨j.val,by have := K.size; omega⟩)) (fun _ => ∅)
  supply := fun _ => univ
  m := fun _ => 0

lemma initial_ok (K : Config N T s q) : Valid K 0 0 (initial K) := by
  have hu : Function.Injective (Sum.inl : Fin N → Name N) := Sum.inl_injective
  have hc : (initial K).U.card = N := by simp [initial,card_image_of_injective _ hu]
  have hm (v) (hv : v ∈ (initial K).U) : ∃ u, v = .inl u := by
    obtain ⟨u,_,h⟩ := mem_image.mp hv; exact ⟨u,h.symm⟩
  have hl (u) (x) (hx : x ∈ (initial K).L (.inl u)) : x.1 = u := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx; rfl
  refine ⟨by omega,?_,by simp [hc],fun u => mem_image_of_mem _ (mem_univ _),hl,?_,?_,?_,?_,?_⟩
  · intro v hv; obtain ⟨u,rfl⟩ := hm v hv; trivial
  · intro v hv x hx
    obtain ⟨u,rfl⟩ := hm v hv; rw [hl u x hx]; exact hx
  · intro v hv w hw ne
    obtain ⟨u,rfl⟩ := hm v hv; obtain ⟨j,rfl⟩ := hm w hw
    apply card_le_one.mpr
    intro x hx _ _
    exact (ne (congrArg Sum.inl ((hl u x (mem_inter.mp hx).1).symm.trans
      (hl j x (mem_inter.mp hx).2)))).elim
  · intro v hv; obtain ⟨u,rfl⟩ := hm v hv
    simp only [initial,Sum.elim_inl,Nat.sub_zero,Nat.add_zero]
    rw [card_image_of_injective _ (by intro i j h; exact Fin.ext (congrArg (fun z => z.2.val) h)),
      card_univ,Fintype.card_fin]
  · intro v _
    simp [initial,Spare]; omega
  · unfold State.phi
    have he : (initial K).W = fun _ => 1 := by ext; simp [State.W,initial,weight]
    rw [he,sum_const,hc,nsmul_eq_mul,mul_one]; exact K.init

namespace Valid
variable (H : Valid K t n X)
include H
lemma card_lo : N ≤ X.U.card := by
  have h := card_le_card_of_injOn (s:=univ) (t:=X.U) Sum.inl
    (fun i _ => H.main i) Sum.inl_injective.injOn
  simpa using h
lemma card_hi : (X.U.card:ℝ) ≤ ((q:ℝ)+1)*N := by
  have h : X.U.card ≤ (q+1)*N := by
    have ht : t ≤ N := by have := H.bound; have := K.size; omega
    nlinarith [H.count]
  exact_mod_cast h
lemma control {v} (hv : v ∈ X.U) : (X.m v:ℝ) ≤ 2*K.a t*s := by
  have hu := single_le_sum (f:=X.W) (fun u _ => (wtpos (X.m u)).le) hv
  have he : exp (X.m v/2:ℝ) ≤ exp (K.a t*s) := hu.trans H.budget
  linarith [exp_le_exp.mp he]
lemma free {v} (hv : v ∈ X.U) : s ≤ (X.supply v).card := by
  have h : X.m v ≤ s := by exact_mod_cast (H.control hv).trans (K.miss_limit H.bound)
  have := H.reserve v hv; omega
lemma no_new (c : Fin q) : fresh n c ∉ X.U := by
  intro hv
  have := H.used _ hv
  simp [old,fresh] at this
lemma ready : Rows.Available X.U X.L q (K.a t) := by
  refine K.available (h:=T-t+s) H.bound (by omega) H.card_hi H.linear ?_ ?_
  · intro v hv; rw [H.size v hv]; omega
  · intro v hv; rw [H.size v hv,Nat.cast_add]
    exact add_le_add le_rfl (H.control hv)
end Valid

/-- A reserve assignment uses at most s different parts. -/
structure Allocation (X : State N s) (M : Finset (Point N)) where
  atPart : Spare s → Option (Name N)
  use : ∀ b v, atPart b = some v →
    v ∈ Rows.miss X.U X.L M ∧ b ∈ X.supply v
  unique : ∀ b d v, atPart b = some v → atPart d = some v → b = d
  repair : ∀ v ∈ Rows.miss X.U X.L M, ∃ b, atPart b = some v
  freshCount : 2*s ≤ (univ.filter fun b => atPart b = none).card

lemma assign {F : Finset (Name N)} (hp : 0 < s) (h : F.card ≤ s) (hfree : ∀ v ∈ F, s ≤ (X.supply v).card) :
    ∃ f : Name N → Spare s, (∀ v ∈ F, f v ∈ X.supply v) ∧ Set.InjOn f ↑F := by
  have : NeZero (3*s) := ⟨by omega⟩
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert v F hv ih =>
    rw [card_insert_of_notMem hv] at h
    obtain ⟨f,hf,hi⟩ := ih (by omega) (fun u hu => hfree u (mem_insert_of_mem hu))
    have hsmall : (F.image f).card < (X.supply v).card :=
      lt_of_le_of_lt card_image_le (lt_of_lt_of_le h (hfree v (mem_insert_self _ _)))
    obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card hsmall
    have he (u) (hu : u ∈ F) : Function.update f v b u = f u :=
      Function.update_of_ne (ne_of_mem_of_not_mem hu hv) _ _
    refine ⟨Function.update f v b,?_,?_⟩
    · intro u hu
      rcases mem_insert.mp hu with e|e
      · rw [e,Function.update_self]; exact hb
      · rw [he u e]; exact hf u e
    · intro i hi' j hj eq
      rcases mem_insert.mp hi' with e|e <;> rcases mem_insert.mp hj with d|d
      · exact e.trans d.symm
      · rw [e,Function.update_self,he j d] at eq; exact (hb' (eq.symm ▸ mem_image_of_mem f d)).elim
      · rw [d,Function.update_self,he i e] at eq; exact (hb' (eq ▸ mem_image_of_mem f e)).elim
      · rw [he i e,he j d] at eq; exact hi e d eq


lemma allocate (H : Valid K t n X) (M : Finset (Point N)) (h : (Rows.miss X.U X.L M).card ≤ s) :
    Nonempty (Allocation X M) := by
  let F := Rows.miss X.U X.L M
  obtain ⟨f,hf,hi⟩ := assign (X:=X) K.sp h (fun v hv => H.free (mem_filter.mp hv).1)
  let A := fun b => if he : ∃ v ∈ F, f v = b then some he.choose else none
  have iff' (b) (v) : A b = some v ↔ v ∈ F ∧ f v = b := by
    unfold A
    split
    next he =>
      rw [Option.some.injEq]
      exact ⟨fun e => e ▸ he.choose_spec,fun h' =>
        hi he.choose_spec.1 h'.1 (he.choose_spec.2.trans h'.2.symm)⟩
    next he => exact ⟨by simp,fun h => (he ⟨v,h⟩).elim⟩
  refine ⟨A,?_,?_,?_,?_⟩
  · intro b v hb
    obtain ⟨hv,rfl⟩ := (iff' b v).mp hb; exact ⟨hv,hf v hv⟩
  · intro b d v hb hd
    exact ((iff' b v).mp hb).2.symm.trans ((iff' d v).mp hd).2
  · exact fun v hv => ⟨f v,(iff' _ _).mpr ⟨hv,rfl⟩⟩
  · have hsub : univ \ F.image f ⊆ univ.filter fun b => A b = none := by
      intro b hb
      have hn := (mem_sdiff.mp hb).2
      exact mem_filter.mpr ⟨mem_univ _,dite_eq_right (fun he => hn (mem_image.mpr he))⟩
    refine le_trans ?_ (card_le_card hsub)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,show Fintype.card (Spare s) = 3*s by simp [Spare]]
    have hu := card_image_le (f:=f) (s:=F) |>.trans h
    omega

structure Options (K : Config N T s q) (t : ℕ) (X : State N s) where
  M : Fin q → Finset (Point N)
  fits : ∀ i, Rows.Fits X.U X.L (M i)
  dis : ∀ i j, i ≠ j → Disjoint (M i) (M j)
  cost : ∀ i, ∑ v ∈ Rows.miss X.U X.L (M i), X.W v ≤ 16*K.a t*X.phi
  A : ∀ i, Allocation X (M i)
  L : Fin q → Finset (Point N)
  sub : ∀ i, L i ⊆ M i
  len : ∀ i, (L i).card = T-(t+1)+s

lemma options (H : Valid K t n X) : Nonempty (Options K t X) := by
  obtain ⟨M,fit,dis,cost,hcard⟩ := Rows.balanced H.ready (K.npos.trans_le H.card_lo)
    X.W (fun _ _ => wtpos _)
  have small (i) : (Rows.miss X.U X.L (M i)).card ≤ s := by
    have ha := K.cp.trans_le (K.bottom t)
    exact_mod_cast (hcard i).trans ((mul_le_mul_of_nonneg_left H.card_hi (by positivity :
      0 ≤ 16*K.a t)).trans (K.cap t H.bound))
  have large (i) : T-(t+1)+s ≤ (M i).card := by
    let F := Rows.miss X.U X.L (M i)
    have sub : (univ : Finset (Fin N)).image (Sum.inl : Fin N → Name N) ⊆
        F ∪ (M i).image (fun x => Sum.inl x.1) := by
      intro v hv
      obtain ⟨u,_,rfl⟩ := mem_image.mp hv
      by_cases d : Disjoint (X.L (.inl u)) (M i)
      · exact mem_union_left _ (mem_filter.mpr ⟨H.main u,d⟩)
      obtain ⟨x,hx,hm⟩ := not_disjoint_iff.mp d
      exact mem_union_right _ (mem_image.mpr ⟨x,hm,congrArg Sum.inl (H.col _ _ hx)⟩)
    have hu := ((card_le_card sub).trans (card_union_le _ _)).trans
      (Nat.add_le_add (small i) card_image_le)
    rw [card_image_of_injective _ Sum.inl_injective,card_univ,Fintype.card_fin] at hu
    have := K.size; omega
  choose L sub size using fun i => exists_subset_card_eq (large i)
  exact ⟨M,fit,dis,cost,fun i => (allocate H (M i) (small i)).some,L,sub,size⟩
end Batch
