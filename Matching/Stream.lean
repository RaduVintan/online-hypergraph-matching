module

public import Matching.Advance

@[expose] public section


open Finset
open scoped Classical
noncomputable section
namespace Batch
abbrev Part (N s z : ℕ) := Fin N ⊕ Spare s ⊕ Bool ⊕ Fin z
abbrev Edge (N s z : ℕ) := Part N s z → Name N
variable {N T s q t n z : ℕ} {K : Config N T s q} {X : State N s}
def Col (u : Fin N) : Part N s z := .inl u
def Rep (b : Spare s) : Part N s z := .inr (.inl b)
def Extra (u : Bool ⊕ Fin z) : Part N s z := .inr (.inr u)

structure Possible (X : State N s) (n : ℕ) (e : Edge N s z) : Prop where
  main : ∀ u j, e (Col u) = .inl j → (u,j) ∈ X.L (.inl u)
  filler : ∀ u j, e (Col u) = .inr j → n ≤ j
  spare : ∀ b, (e (Rep b) ∈ X.U ∧ b ∈ X.supply (e (Rep b))) ∨ ¬old n (e (Rep b))
  aux : ∀ u, ¬old n (e (Extra u))
  hit : ∀ v ∈ X.U, (∃ x ∈ X.L v, e (Col x.1) = .inl x.2) ∨
    ∃ b ∈ X.supply v, e (Rep b) = v

namespace Options
variable (O : Options K t X)
def draw (n z : ℕ) (i : Fin q) : Edge N s z
  | .inl u => if he : ∃ j, (u,j) ∈ O.M i then .inl he.choose else fresh n i
  | .inr (.inl b) => ((O.A i).atPart b).getD (fresh n i)
  | .inr (.inr (.inl true)) => .inr n
  | .inr (.inr _) => fresh n i

lemma lookup (H : Valid K t n X) (z : ℕ) {i x} (hx : x ∈ O.M i) :
    O.draw n z i (Col x.1) = .inl x.2 := by
  rcases x with ⟨u,j⟩
  have he : ∃ d, (u,d) ∈ O.M i := ⟨j,hx⟩
  have h := O.same H he.choose_spec hx rfl
  simp only [Col,draw,dite_eq_left he,Sum.inl.injEq]
  exact congrArg Prod.snd h

lemma possible (H : Valid K t n X) (i : Fin q) (z : ℕ) : Possible X n (O.draw n z i) := by
  constructor
  · intro u j h
    simp only [Col,draw] at h
    split at h
    next he => cases h; exact O.main_mem H he.choose_spec
    · cases h
  · intro u j h
    simp only [Col,draw,fresh] at h
    split at h <;> cases h; omega
  · intro b
    simp only [Rep,draw]
    cases he : (O.A i).atPart b with
    | none => right; simp [fresh,old]
    | some v =>
      have hh := (O.A i).use b v he
      exact Or.inl ⟨(mem_filter.mp hh.1).1,hh.2⟩
  · rintro (b|u)
    · cases b <;> simp [Extra,draw,old,fresh]
    · simp [Extra,draw,old,fresh]
  · intro v hv
    by_cases he : Disjoint (X.L v) (O.M i)
    · obtain ⟨b,hb⟩ := (O.A i).repair v (mem_filter.mpr ⟨hv,he⟩)
      exact Or.inr ⟨b,((O.A i).use b v hb).2,by simp [Rep,draw,hb]⟩
    · obtain ⟨x,hx,hm⟩ := not_disjoint_iff.mp he
      exact Or.inl ⟨x,hx,O.lookup H z hm⟩

lemma promote (H : Valid K t n X) {i : Fin q} {e : Edge N s z}
    (h : Possible (O.child n i) (n+q) e) : Possible X n e := by
  have hm (v : Name N) (hn : ¬old (n+q) v) : ¬old n v := by
    cases v <;> simp [old] at *; omega
  constructor
  · intro u j he
    have hx := h.main u j he
    rw [O.oldL H i (H.main _)] at hx
    exact (mem_sdiff.mp hx).1
  · exact fun u j he => le_trans (Nat.le_add_right _ _) (h.filler u j he)
  · intro b
    rcases h.spare b with ⟨hu,hb⟩|hn
    · rcases O.mem_child.mp hu with hv|⟨j,_,he⟩
      · rw [O.oldA H i hv] at hb
        exact Or.inl ⟨hv,(mem_filter.mp hb).1⟩
      · right; rw [← he]; simp [old,fresh]
    · exact Or.inr (hm _ hn)
  · exact fun u => hm _ (h.aux u)
  · intro v hv
    have hh := h.hit v (O.mem_child.mpr (.inl hv))
    rw [O.oldL H i hv,O.oldA H i hv] at hh
    rcases hh with ⟨x,hx,he⟩|⟨b,hb,he⟩
    · exact Or.inl ⟨x,(mem_sdiff.mp hx).1,he⟩
    · exact Or.inr ⟨b,(mem_filter.mp hb).1,he⟩

lemma separates (H : Valid K t n X) {i : Fin q} {e : Edge N s z}
    (h : Possible (O.child n i) (n+q) e) (j : Fin q) :
    Apart (O.draw n z j) e ↔ j = i := by
  constructor
  · intro hd
    by_contra hn
    have hh := h.hit (fresh n j) (O.mem_child.mpr (.inr ⟨j,hn,rfl⟩))
    rw [O.newL n hn,O.newA n hn] at hh
    rcases hh with ⟨x,hx,he⟩|⟨b,hb,he⟩
    · exact hd _ ((O.lookup H z (O.sub j hx)).trans he.symm)
    · apply hd (Rep b)
      rw [he]; simp [Rep,draw,(mem_filter.mp hb).2]
  · rintro rfl (u|b|y) he
    · change O.draw n z j (Col u) = e (Col u) at he
      simp only [Col,draw] at he
      split at he
      next hu =>
        have hm := h.main u _ he.symm
        rw [O.oldL H j (H.main u)] at hm
        exact (mem_sdiff.mp hm).2 hu.choose_spec
      · have := h.filler u _ he.symm
        omega
    · change ((O.A j).atPart b).getD (fresh n j) = e (Rep b) at he
      have Hs := h.spare b
      rw [← he] at Hs
      cases ht : (O.A j).atPart b with
      | some v =>
        have hv := (mem_filter.mp ((O.A j).use b v ht).1).1
        simp only [ht,Option.getD_some] at Hs
        rcases Hs with ⟨_,hb⟩|hn
        · rw [O.oldA H j hv] at hb; exact (mem_filter.mp hb).2 ht
        · apply hn
          have := H.used _ hv; cases v <;> simp [old] at *; omega
      | none =>
        simp only [ht,Option.getD_none] at Hs
        rcases Hs with ⟨hv,_⟩|hn
        · rcases O.mem_child.mp hv with hu|⟨l,hl,eq⟩
          · exact H.no_new j hu
          · exact hl (fresh_inj eq)
        · exact hn (show n+j.val < n+q by omega)
    · apply h.aux y
      change O.draw n z j (Extra y) = e (Extra y) at he
      rw [← he]
      rcases y with b|x
      · cases b <;> simp [Extra,draw,old,fresh]; exact K.qp
      · simp [Extra,draw,old,fresh]
end Options

structure Plan (q z l n : ℕ) (X : State N s) where
  G : Game l q Unit (Part N s z) (Name N)
  ok : ∀ w i c r, Possible X n (G.edge w i c r)

variable {l : ℕ} (O : Options K t X)
def rest (w : Hist (l+1) q) : Hist l q := fun i => w i.succ
variable (ch : ∀ i, Plan q z l (n+q) (O.child n i))
def cons (w : Hist (l+1) q) (i : Fin (l+1)) (c : Fin q) (r : Unit) : Edge N s z :=
  Fin.cases (O.draw n z c) (fun j => (ch (w 0)).G.edge (rest w) j c r) i
@[simp] lemma cons_zero (w : Hist (l+1) q) (c : Fin q) (r : Unit) :
    cons O ch w 0 c r = O.draw n z c := rfl
@[simp] lemma cons_succ (w : Hist (l+1) q) (j : Fin l) (c : Fin q) (r : Unit) :
    cons O ch w j.succ c r = (ch (w 0)).G.edge (rest w) j c r := by simp [cons]

def build (H : Valid K t n X) : Plan q z (l+1) n X where
  G := {
    edge := cons O ch
    online := by
      intro w w' i he c r
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        rw [cons_succ,cons_succ,he 0 (Fin.succ_pos j)]
        exact (ch (w' 0)).G.online _ _ j
          (fun u hu => he u.succ (Fin.succ_lt_succ_iff.mpr hu)) _ _
    simple := by
      intro w i j c d r r' he
      have diff (a b : Fin q) (u : Fin l) (x : Unit) :
          O.draw n z a ≠ (ch (w 0)).G.edge (rest w) u b x := by
        intro h
        have ha := (ch (w 0)).ok (rest w) u b x |>.aux (.inl true)
        rw [← h] at ha; exact ha (show n < n+q by have := K.qp; omega)
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [cons_succ,cons_zero] at he
      · have hh : fresh (N:=N) n c = fresh n d := congrFun he (Extra (.inl false))
        exact ⟨rfl,fresh_inj hh,Subsingleton.elim ..⟩
      · exact (diff _ _ _ _ he).elim
      · exact (diff _ _ _ _ he.symm).elim
      · obtain ⟨e,f,g⟩ := (ch (w 0)).G.simple _ _ _ _ _ _ _ he
        exact ⟨congrArg Fin.succ e,f,g⟩
    marker := by
      intro w i c d r
      cases i using Fin.cases with
      | zero => exact fun h => h (Extra (.inl true)) rfl
      | succ i => rw [cons_succ,cons_succ]; exact (ch (w 0)).G.marker _ _ _ _ _
    within := fun _ _ _ _ _ h => (h (Subsingleton.elim ..)).elim
    future := by
      intro w i j h c d r r'
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ h).elim
      | succ j =>
        rw [cons_succ]
        cases i using Fin.cases with
        | zero => exact O.separates H ((ch (w 0)).ok _ _ _ _) c
        | succ i =>
          rw [cons_succ]
          exact (ch (w 0)).G.future _ i j (Fin.succ_lt_succ_iff.mp h) _ _ _ _
  }
  ok := by
    intro w i c r
    change Possible X n (cons O ch w i c r)
    cases i using Fin.cases with
    | zero => exact O.possible H c z
    | succ j =>
      rw [cons_succ]
      exact O.promote H ((ch (w 0)).ok _ _ _ _)

theorem plan (H : Valid K t n X) (hl : l+t = T) (z : ℕ) : Nonempty (Plan q z l n X) := by
  induction l generalizing t n X with
  | zero =>
    exact ⟨⟨⟨fun _ i => Fin.elim0 i,fun _ _ i => Fin.elim0 i,fun _ i => Fin.elim0 i,
      fun _ i => Fin.elim0 i, fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩, fun _ i => Fin.elim0 i⟩⟩
  | succ l ih =>
    let A := (options H).some
    exact ⟨build A (fun i => (ih (A.advance H (by omega) i) (by omega)).some) H⟩

def instanceGame (K : Config N T s q) (z : ℕ) : Game T q Unit (Part N s z) (Name N) :=
  (plan (initial_ok K) (Nat.add_zero T) z).some.G
end Batch
#print axioms Batch.instanceGame
