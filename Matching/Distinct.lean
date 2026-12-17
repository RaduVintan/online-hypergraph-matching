module

public import Matching.Prefix

@[expose] public section


/-! Discard duplicate uniform edges, keeping their first occurrences.
    Slot numbers are computed by counting earlier retained arrivals.
    The inverse map is used for analysis and recovering the original indices. -/
open Finset
open scoped Classical
noncomputable section
namespace Gain.Edges
variable (e d : Edges) {i j n x : ℕ}

def Fresh (i : ℕ) := ∀ j < i, e j ≠ e i
def pool (n : ℕ) := (range n).filter e.Fresh
def slot (i : ℕ) := (e.pool i).card
lemma mem_pool : i ∈ e.pool n ↔ i < n ∧ e.Fresh i := by simp [pool]
lemma slots_le (n) : e.slot n ≤ n := (card_le_card (filter_subset _ _)).trans_eq (card_range n)
lemma slots_mono (h : i ≤ j) : e.slot i ≤ e.slot j :=
  card_le_card fun _ hi => e.mem_pool.mpr ⟨lt_of_lt_of_le (e.mem_pool.mp hi).1 h,(e.mem_pool.mp hi).2⟩
lemma slots_lt (hi : e.Fresh i) (h : i < j) : e.slot i < e.slot j := by
  apply card_lt_card
  refine ⟨fun u hu => e.mem_pool.mpr ⟨lt_trans (e.mem_pool.mp hu).1 h,(e.mem_pool.mp hu).2⟩,?_⟩
  intro hh
  exact lt_irrefl i (e.mem_pool.mp (hh (e.mem_pool.mpr ⟨h,hi⟩))).1
lemma slots_inj (hi : e.Fresh i) (hj : e.Fresh j) (he : e.slot i = e.slot j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((e.slots_lt hi h).ne he)
  · exact h
  · exact False.elim ((e.slots_lt hj h).ne he.symm)
lemma slots_image (n : ℕ) : (e.pool n).image e.slot = range (e.slot n) := by
  have hinj : Set.InjOn e.slot ↑(e.pool n) :=
    fun _ hi _ hj => e.slots_inj (e.mem_pool.mp hi).2 (e.mem_pool.mp hj).2
  apply eq_of_subset_of_card_le
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (e.slots_lt (e.mem_pool.mp hi).2 (e.mem_pool.mp hi).1)
  · rw [card_range,card_image_of_injOn hinj];exact le_rfl

def rep (x : ℕ) := if h : ∃ i, e.Fresh i ∧ e.slot i = x then h.choose else 0
lemma rep_slot (hi : e.Fresh i) : e.rep (e.slot i) = i := by
  have h : ∃ j, e.Fresh j ∧ e.slot j = e.slot i := ⟨i,hi,rfl⟩
  rw [rep,dite_eq_left h]
  exact e.slots_inj h.choose_spec.1 hi h.choose_spec.2
lemma rep_mem (h : x < e.slot n) : e.rep x ∈ e.pool n ∧ e.slot (e.rep x) = x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ((e.slots_image n).symm ▸ mem_range.mpr h :
    x ∈ (e.pool n).image e.slot)
  rw [e.rep_slot (e.mem_pool.mp hi).2]
  exact ⟨hi,rfl⟩
lemma rep_lt (h : x < e.slot n) : e.rep x < n := (e.mem_pool.mp (e.rep_mem h).1).1
lemma rep_inj (n) : Set.InjOn e.rep ↑(range (e.slot n)) := by
  intro i hi j hj he
  exact (e.rep_mem (mem_range.mp hi)).2.symm.trans ((congrArg e.slot he).trans
    (e.rep_mem (mem_range.mp hj)).2)

lemma same_pool (h : ∀ i<n, e i = d i) : e.pool n = d.pool n := by
  apply filter_congr
  intro i hi
  have hi' := mem_range.mp hi
  exact forall_congr' fun j => forall_congr' fun hj => by rw [h j (lt_trans hj hi'),h i hi']
lemma same_slot (h : ∀ i<n, e i = d i) : e.slot n = d.slot n := congrArg card (e.same_pool d h)
lemma same_rep (h : ∀ i<n, e i = d i) (hx : x < e.slot n) : e.rep x = d.rep x := by
  have hp := (e.rep_mem hx).1
  rw [e.same_pool d h] at hp
  have hh : d.slot (e.rep x) = x := by
    rw [d.same_slot e (fun j hj => (h j (lt_trans hj (e.rep_lt hx))).symm)]
    exact (e.rep_mem hx).2
  exact (d.rep_slot (d.mem_pool.mp hp).2).symm.trans (congrArg d.rep hh)

lemma earlier (i) : ∃ j ≤ i, e.Fresh j ∧ e j = e i := by
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  refine ⟨Nat.find h,Nat.find_min' h (show e i = e i from rfl),?_,Nat.find_spec h⟩
  intro j hj he
  exact Nat.find_min h hj (he.trans (Nat.find_spec h))
end Gain.Edges
