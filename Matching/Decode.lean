module

public import Matching.Distinct

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Gain.Stream
variable (A B : Stream) {n i : ℕ} {O : Finset ℕ}

abbrev input (A : Stream) : Edges := A.e
def uniqueStream : Stream :=
  ⟨A.k,A.rank3,fun j => A.e (A.input.rep j),fun _ => A.rank _,fun _ => 0⟩
lemma unique_prefix (he : ∀ j < n, A.e j = B.e j) :
    ∀ j < A.input.slot n, A.uniqueStream.e j = B.uniqueStream.e j := by
  intro j hj
  exact (he _ (A.input.rep_lt hj)).trans (congrArg B.e (A.input.same_rep B.e he hj))
lemma simple (n) : Set.InjOn A.uniqueStream.e ↑(range (A.input.slot n)) := by
  intro i hi j hj h
  have hf := (A.input.mem_pool.mp (A.input.rep_mem (mem_range.mp hi)).1).2
  have hg := (A.input.mem_pool.mp (A.input.rep_mem (mem_range.mp hj)).1).2
  apply A.input.rep_inj n hi hj
  rcases lt_trichotomy (A.input.rep i) (A.input.rep j) with he|he|he
  · exact False.elim (hg _ he h)
  · exact he
  · exact False.elim (hf _ he h.symm)

lemma transfer (ho : A.Opt n O) :
    ∃ M, A.uniqueStream.Opt (A.input.slot n) M ∧ M.card = O.card := by
  choose g h1 h2 h3 using A.input.earlier
  let f := fun i => A.input.slot (g i)
  have he (i) : A.uniqueStream.e (f i) = A.e i := by
    change A.e (A.input.rep (A.input.slot (g i))) = _
    rw [A.input.rep_slot (h2 _)];exact h3 i
  have hf : Set.InjOn f ↑O := by
    intro i hi j hj h
    apply Classical.byContradiction;intro hn
    have hd : Disjoint (A.e i) (A.e j) := ho.2 hi hj hn
    have he' : A.e i = A.e j := (he i).symm.trans ((congrArg A.uniqueStream.e h).trans (he j))
    rw [he'] at hd
    have h0 : A.e j = ∅ := disjoint_self.mp hd
    have hc := A.rank j
    rw [h0,card_empty] at hc
    have := A.rank3;omega
  refine ⟨O.image f,⟨?_,?_⟩,card_image_of_injOn hf⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (A.input.slots_lt (h2 i) (lt_of_le_of_lt (h1 i) (mem_range.mp (ho.1 hi))))
  · intro i hi j hj hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    change Disjoint (A.uniqueStream.e (f u)) (A.uniqueStream.e (f v))
    rw [he,he];exact ho.2 hu hv (fun e => hn (congrArg f e))

def decoded (n : ℕ) (w : Ω) := (A.uniqueStream.output (A.input.slot n) w).image A.input.rep
lemma decoded_size (n w) :
    (A.decoded n w).card = (A.uniqueStream.output (A.input.slot n) w).card :=
  card_image_of_injOn ((A.input.rep_inj n).mono (show (↑(A.uniqueStream.output (A.input.slot n) w) : Set ℕ)
    ⊆ ↑(range (A.input.slot n)) from fun _ hi => (mem_filter.mp hi).1))
lemma decoded_feasible (n w) : A.Opt n (A.decoded n w) := by
  have h := A.uniqueStream.feasible (A.input.slot n) w
  constructor
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (A.input.rep_lt (mem_range.mp (h.1 hj)))
  · intro i hi j hj hn
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hj
    exact h.2 hu hv (fun e => hn (congrArg A.input.rep e))

lemma decoded_iff (hi : i < n) (w : Ω) :
    i ∈ A.decoded n w ↔ A.input.Fresh i ∧ A.uniqueStream.take (A.input.slot i) w = 1 := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have hr := A.input.rep_mem (mem_range.mp (mem_filter.mp hj).1)
    rw [hr.2]
    exact ⟨(A.input.mem_pool.mp hr.1).2,(mem_filter.mp hj).2⟩
  · rintro ⟨hf,ht⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (A.input.slots_lt hf hi),ht⟩,A.input.rep_slot hf⟩

def run (n) := A.uniqueStream.play (A.input.slot n)
lemma run_size (n) :
    A.run n (fun w => ((A.decoded n w).card:ℝ)) = A.uniqueStream.value (A.input.slot n) := by
  simp only [run,decoded_size,play_value]
lemma run_prefix (hk : A.k = B.k) (he : ∀ j < n, A.e j = B.e j) :
    A.run n = B.run n := by
  unfold run;rw [← A.input.same_slot B.e he]
  exact A.uniqueStream.same_play B.uniqueStream hk (A.unique_prefix B he)

lemma decoded_causal {m : ℕ} (hi : i<n) (hi' : i<m) (he : ∀ j ≤ i,A.e j = B.e j)
    {w w' : Ω} (hw : ∀ j ≤ i,w j = w' j) :
    i ∈ A.decoded n w ↔ i ∈ B.decoded m w' := by
  have he' : ∀ j < i+1,A.e j = B.e j := fun j hj => he j (by omega)
  have hp : A.input.Fresh i ↔ B.input.Fresh i := by
    simpa only [Edges.mem_pool,lt_add_one,le_refl,true_and] using
      (show i ∈ A.input.pool (i+1) ↔ i ∈ B.input.pool (i+1) by rw [A.input.same_pool B.e he'])
  rw [A.decoded_iff hi,B.decoded_iff hi',←hp,← A.input.same_slot B.e (fun j hj => he j hj.le)]
  apply and_congr_right
  intro hf
  have hlt := A.input.slots_lt hf (Nat.lt_succ_self i)
  rw [A.uniqueStream.same_take B.uniqueStream
    (i:=A.input.slot i) (fun j hj => A.unique_prefix B he' j (lt_of_le_of_lt hj hlt))
    (w:=w) (w':=w') (fun j hj => hw _ (hj.trans (A.input.slots_le _)))]
end Gain.Stream
