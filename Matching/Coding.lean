module

public import Matching.Policy
public import Matching.Upper

@[expose] public section


/-! Translate the adversary's tuples to natural-number vertices and its
    round and choice positions to a single sequence of edge arrivals. -/
open Finset
open scoped Classical
noncomputable section
namespace Online
open Batch
variable {T q k : ℕ} {P V : Type} [Fintype P] [Fintype V]

abbrev Pos (T q : ℕ) := Slot T q Unit
def idx (x : Pos T q) : ℕ := x.1.val * q + x.2.1.val
lemma idx_end (x : Pos T q) : idx x < (x.1.val+1)*q := by
  rw [idx,Nat.succ_mul]
  exact Nat.add_lt_add_left x.2.1.isLt _
lemma idx_lt (x : Pos T q) : idx x < T*q :=
  (idx_end x).trans_le (Nat.mul_le_mul_right q x.1.isLt)
lemma idx_mono {x y : Pos T q} (h : x.1 < y.1) : idx x < idx y :=
  (idx_end x).trans_le ((Nat.mul_le_mul_right q (show x.1.val + 1 ≤ y.1.val from h)).trans
    (Nat.le_add_right _ _))

lemma idx_inj : Function.Injective (idx (T:=T) (q:=q)) := by
  intro x y h
  have h1 : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hx|hx|hx
    · exact ((idx_mono (x:=x) (y:=y) hx).ne h).elim
    · exact hx
    · exact ((idx_mono (x:=y) (y:=x) hx).ne h.symm).elim
  unfold idx at h
  rw [h1] at h
  exact Prod.ext h1 (Prod.ext (Fin.ext (Nat.add_left_cancel h)) (Subsingleton.elim _ _))

lemma idx_all : (univ : Finset (Pos T q)).image idx = range (T*q) := by
  apply eq_of_subset_of_card_le
  · rintro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (idx_lt x)
  · rw [card_range,card_image_of_injective _ idx_inj,card_univ]
    simp [Pos,Slot]

def code (v : P × V) := (Fintype.equivFin (P × V) v).val
lemma code_inj : Function.Injective (code (P:=P) (V:=V)) :=
  fun _ _ e => (Fintype.equivFin _).injective (Fin.ext e)
def pack (f : P → V) : Finset ℕ := univ.image (fun u => code (u,f u))
lemma pack_card (f : P → V) : (pack f).card = Fintype.card P := by
  rw [pack,card_image_of_injective _ (by
    intro x y h; exact congrArg Prod.fst (code_inj h)),card_univ]
lemma pack_inj : Function.Injective (pack (P:=P) (V:=V)) := by
  intro f g h
  funext u
  have hu : code (u,f u) ∈ pack g := by rw [← h];exact mem_image_of_mem _ (mem_univ u)
  obtain ⟨v,_,hv⟩ := mem_image.mp hu
  obtain ⟨rfl,hg⟩ := Prod.mk.inj (code_inj hv)
  exact hg.symm

lemma pack_disjoint {f g : P → V} : Disjoint (pack f) (pack g) ↔ Apart f g := by
  constructor
  · intro h u hu
    have hf : code (u,f u) ∈ pack f := mem_image_of_mem _ (mem_univ u)
    exact disjoint_left.mp h hf (by rw [hu];exact mem_image_of_mem _ (mem_univ u))
  · intro h
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    obtain ⟨z,_,hz⟩ := mem_image.mp hv'
    obtain ⟨rfl,he⟩ := Prod.mk.inj (code_inj hz)
    exact h _ he.symm

variable (G : Game T q Unit P V) (hk : Fintype.card P = k)

def arrival (w : Hist T q) (i : ℕ) : Finset ℕ :=
  if h : ∃ x : Pos T q, idx x = i then pack (edgeAt G w h.choose) else ∅

lemma at_idx (w : Hist T q) (x : Pos T q) :
    arrival G w (idx x) = pack (edgeAt G w x) := by
  have h : ∃ y : Pos T q, idx y = idx x := ⟨x,rfl⟩
  rw [arrival,dite_eq_left h,idx_inj h.choose_spec]

include hk in
lemma arity (w) (i) : (arrival G w i).card ≤ k := by
  unfold arrival
  split
  · rw [pack_card,hk]
  · simp

def input (hk : Fintype.card P = k) (w : Hist T q) : Input k := ⟨arrival G w,arity G hk w⟩

lemma simple (w) : Simple (input G hk w) (T*q) := by
  constructor
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp (show i ∈ (univ : Finset (Pos T q)).image idx by
      rw [idx_all];exact mem_range.mpr hi)
    change (arrival G w _).card = _
    rw [at_idx,pack_card,hk]
  · intro i hi j hj he
    obtain ⟨x,_,rfl⟩ := mem_image.mp (show i ∈ (univ : Finset (Pos T q)).image idx by rw [idx_all];exact hi)
    obtain ⟨y,_,rfl⟩ := mem_image.mp (show j ∈ (univ : Finset (Pos T q)).image idx by rw [idx_all];exact hj)
    change arrival G w _ = arrival G w _ at he
    rw [at_idx,at_idx] at he
    obtain ⟨h1,h2,h3⟩ := G.simple w _ _ _ _ _ _ (pack_inj he)
    exact congrArg idx (Prod.ext h1 (Prod.ext h2 h3))

lemma same_arrivals (w w' : Hist T q) (i : Fin T) (h : ∀ j < i,w j = w' j) :
    ∀ j < (i.val+1)*q, arrival G w j = arrival G w' j := by
  intro j hj
  have hj' : j < T*q := hj.trans_le (Nat.mul_le_mul_right q i.isLt)
  obtain ⟨x,_,rfl⟩ := mem_image.mp (show j ∈ (univ : Finset (Pos T q)).image idx by
    rw [idx_all];exact mem_range.mpr hj')
  have hx : x.1 ≤ i := by
    by_contra! hn
    have hle := Nat.mul_le_mul_right q (show i.val+1 ≤ x.1.val from hn)
    exact (not_le_of_gt hj) (hle.trans (Nat.le_add_right _ _))
  rw [at_idx,at_idx,edgeAt,edgeAt,G.online w w' x.1 (fun y hy => h _ (lt_of_lt_of_le hy hx))]
end Online
