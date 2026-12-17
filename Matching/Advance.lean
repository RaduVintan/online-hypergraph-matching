module

public import Matching.State

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace Batch
variable {N T s q t n : ℕ} {K : Config N T s q} {X : State N s}

namespace Options
variable (O : Options K t X)
lemma main_mem (H : Valid K t n X) {c} {x} (hx : x ∈ O.M c) : x ∈ X.L (.inl x.1) := by
  obtain ⟨v,hv,h⟩ := mem_biUnion.mp ((O.fits c).1 hx)
  exact H.closed v hv x h
lemma same (H : Valid K t n X) {c x y} (hx : x ∈ O.M c) (hy : y ∈ O.M c)
    (he : x.1 = y.1) : x = y := by
  have h := O.main_mem H hy
  rw [← he] at h
  exact card_le_one.mp ((O.fits c).2 _ (H.main _)) x (mem_inter.mpr ⟨O.main_mem H hx,hx⟩)
    y (mem_inter.mpr ⟨h,hy⟩)

def born (N n : ℕ) (i : Fin q) : Finset (Name N) := (univ.erase i).image (fresh n)
lemma born_count (N n : ℕ) (i : Fin q) : (born N n i).card ≤ q :=
  card_image_le.trans (by simp)

def addRow {Z : Type} (n : ℕ) (i : Fin q) (f : Name N → Z) (g : Fin q → Z) (v : Name N) :=
  if he : ∃ j, v = fresh n j ∧ j ≠ i then g he.choose else f v
lemma was {Z : Type} (H : Valid K t n X) {v} (hv : v ∈ X.U)
    (i : Fin q) (f : Name N → Z) (g : Fin q → Z) : addRow n i f g v = f v := by
  exact dite_eq_right (by rintro ⟨j,e,_⟩; exact H.no_new j (e ▸ hv))
lemma now {Z : Type} {i j : Fin q} (hn : j ≠ i) (n : ℕ) (f : Name N → Z) (g : Fin q → Z) :
    addRow n i f g (fresh n j) = g j := by
  have he : ∃ d, (fresh n j : Name N) = fresh n d ∧ d ≠ i := ⟨j,rfl,hn⟩
  unfold addRow
  rw [dite_eq_left he,← fresh_inj he.choose_spec.1]

def child (n : ℕ) (i : Fin q) : State N s where
  U := X.U ∪ born N n i
  L := addRow n i (fun v => X.L v \ O.M i) O.L
  supply := addRow n i (fun v => (X.supply v).filter fun b => (O.A i).atPart b ≠ some v)
    (fun j => univ.filter fun b => (O.A j).atPart b = none)
  m := addRow n i (fun v => X.m v + if Disjoint (X.L v) (O.M i) then 1 else 0) (fun _ => 0)

lemma oldL (H : Valid K t n X) (i : Fin q) {v} (hv : v ∈ X.U) :
    (O.child n i).L v = X.L v \ O.M i := by simp only [child, was H hv]
lemma newL (n : ℕ) {i j : Fin q} (hn : j ≠ i) :
    (O.child n i).L (fresh n j) = O.L j := by simp only [child,now hn]
lemma oldA (H : Valid K t n X) (i : Fin q) {v} (hv : v ∈ X.U) :
    (O.child n i).supply v = (X.supply v).filter fun b => (O.A i).atPart b ≠ some v :=
  by simp only [child, was H hv]
lemma newA (n : ℕ) {i j : Fin q} (hn : j ≠ i) :
    (O.child n i).supply (fresh n j) = univ.filter fun b => (O.A j).atPart b = none :=
  by simp only [child,now hn]
lemma oldM (H : Valid K t n X) (i : Fin q) {v} (hv : v ∈ X.U) :
    (O.child n i).m v = X.m v + if Disjoint (X.L v) (O.M i) then 1 else 0 := by simp only [child, was H hv]
lemma newM (n : ℕ) {i j : Fin q} (hn : j ≠ i) :
    (O.child n i).m (fresh n j) = 0 := by simp only [child,now hn]

lemma mem_child {n : ℕ} {i : Fin q} {v} :
    v ∈ (O.child n i).U ↔ v ∈ X.U ∨ ∃ j, j ≠ i ∧ fresh n j = v := by
  simp [child,born]

lemma next_budget (H : Valid K t n X) (i : Fin q) :
    (O.child n i).phi ≤ exp (K.a (t+1)*s) := by
  let Y := O.child n i
  have hb (v) (hv : v ∈ born N n i) : Y.W v = 1 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    unfold Y State.W
    rw [O.newM n (mem_erase.mp hj).1]
    simp [weight]
  have he (v) (hv : v ∈ X.U) : Y.W v ≤ X.W v +
      if Disjoint (X.L v) (O.M i) then X.W v else 0 := by
    unfold Y State.W
    rw [O.oldM H i hv]
    split
    · exact wtsucc _
    · simp
  have hdis : Disjoint X.U (born N n i) := by
    apply disjoint_left.mpr
    intro v hv h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h; exact H.no_new j hv
  have hp : (s:ℝ) ≤ X.phi := by
    have h : s ≤ X.U.card := by have := H.card_lo; have := K.size; omega
    exact (Nat.cast_le.mpr h).trans
      (by simpa [State.phi, State.W] using (sum_le_sum (s:=X.U) fun v _ => wtone (X.m v)))
  have hq : (q:ℝ) ≤ K.a t * X.phi :=
    (K.low t).trans (mul_le_mul_of_nonneg_left hp (K.cp.le.trans (K.bottom _)))
  have hnew : ∑ v ∈ born N n i, Y.W v ≤ (q:ℝ) := by
    rw [sum_congr rfl hb, sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (born_count _ _ _)
  have hcur := sum_le_sum he
  rw [sum_add_distrib,← sum_filter] at hcur
  have hc := hcur.trans (add_le_add le_rfl (O.cost i))
  refine le_trans ?_ (K.jump t)
  have ht := mul_le_mul_of_nonneg_left H.budget (by
    have := K.cp.trans_le (K.bottom t); positivity : 0 ≤ 1+17*K.a t)
  change ∑ v ∈ X.U ∪ born N n i, Y.W v ≤ _
  rw [sum_union hdis]
  change ∑ v ∈ X.U, Y.W v ≤ X.phi + 16*K.a t*X.phi at hc
  linarith only [ht,hq,hnew,hc]

lemma next_lin (H : Valid K t n X) (i : Fin q) :
    Rows.Linear (O.child n i).U (O.child n i).L := by
  have cross (v) (hv : v ∈ X.U) (j : Fin q) (hn : j ≠ i) :
      ((O.child n i).L v ∩ (O.child n i).L (fresh n j)).card ≤ 1 := by
    rw [O.oldL H i hv,O.newL n hn]
    exact (card_le_card (inter_subset_inter sdiff_subset (O.sub j))).trans ((O.fits j).2 v hv)
  intro v hv u hu ne
  rcases (O.mem_child.mp hv) with hv|⟨j,hj,rfl⟩ <;>
    rcases (O.mem_child.mp hu) with hu|⟨k,hk,rfl⟩
  · rw [O.oldL H i hv,O.oldL H i hu]
    exact (card_le_card (inter_subset_inter sdiff_subset sdiff_subset)).trans (H.linear _ hv _ hu ne)
  · exact cross _ hv k hk
  · rw [inter_comm]; exact cross _ hu j hj
  · rw [O.newL n hj,O.newL n hk]
    have hdis := (O.dis j k (fun h => ne (by rw [h]))).mono (O.sub j) (O.sub k)
    simp [disjoint_iff_inter_eq_empty.mp hdis]

lemma next_res (H : Valid K t n X) (i : Fin q) {v} (hv : v ∈ X.U) :
    2*s ≤ ((O.child n i).supply v).card + (O.child n i).m v := by
  rw [O.oldA H i hv,O.oldM H i hv]
  let F := (X.supply v).filter fun b => (O.A i).atPart b = some v
  have he : ((X.supply v).filter fun b => (O.A i).atPart b ≠ some v) = X.supply v \ F := by
    ext b; simp [F]; tauto
  rw [he,card_sdiff_of_subset (filter_subset _ _)]
  have hu := H.reserve v hv
  have hk : F.card ≤ if Disjoint (X.L v) (O.M i) then 1 else 0 := by
    split
    · exact card_le_one.mpr fun b hb d hd =>
        (O.A i).unique b d v (mem_filter.mp hb).2 (mem_filter.mp hd).2
    next h =>
      apply le_of_eq; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact h (mem_filter.mp ((O.A i).use b v (mem_filter.mp hb).2).1).2
  unfold F at hk
  omega


lemma advance (H : Valid K t n X) (ht : t < T) (i : Fin q) :
    Valid K (t+1) (n+q) (O.child n i) := by
  have main (u) : Sum.inl u ∈ (O.child n i).U := O.mem_child.mpr (.inl (H.main _))
  refine ⟨ht,?_,?_,main,?_,?_,O.next_lin H i,?_,?_,O.next_budget H i⟩
  · intro v hv
    rcases O.mem_child.mp hv with h|⟨j,_,rfl⟩
    · have := H.used _ h
      cases v <;> simp [old] at *; omega
    · simp [old,fresh]
  · refine (card_union_le _ _).trans ((Nat.add_le_add H.count (born_count _ _ i)).trans ?_)
    exact le_of_eq (by ring)
  · intro u x hx
    rw [O.oldL H _ (H.main u)] at hx
    exact H.col u x (mem_sdiff.mp hx).1
  · intro v hv x hx
    rw [O.oldL H _ (H.main _)]
    rcases O.mem_child.mp hv with h|⟨j,hj,rfl⟩
    · rw [O.oldL H _ h] at hx
      exact mem_sdiff.mpr ⟨H.closed _ h x (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    · rw [O.newL n hj] at hx
      exact mem_sdiff.mpr ⟨O.main_mem H (O.sub j hx),disjoint_left.mp (O.dis j i hj) (O.sub j hx)⟩
  · intro v hv
    rcases O.mem_child.mp hv with h|⟨j,hj,rfl⟩
    · rw [O.oldL H _ h,O.oldM H _ h]
      have he : X.L v \ O.M i = X.L v \ (X.L v ∩ O.M i) := by ext; simp
      rw [he,card_sdiff_of_subset inter_subset_left,H.size v h]
      split
      next hd => rw [disjoint_iff_inter_eq_empty.mp hd,card_empty]; omega
      next hd =>
        have hh := (O.fits i).2 v h
        have hh' := card_pos.mpr (show (X.L v ∩ O.M i).Nonempty by
          obtain ⟨x,hu,hx⟩ := not_disjoint_iff.mp hd
          exact ⟨x,mem_inter.mpr ⟨hu,hx⟩⟩)
        omega
    · rw [O.newL n hj,O.newM n hj,O.len,add_zero]
  · intro v hv
    rcases O.mem_child.mp hv with h|⟨j,hj,rfl⟩
    · exact O.next_res H i h
    · rw [O.newA n hj,O.newM n hj,add_zero]; exact (O.A j).freshCount
end Options
end Batch
