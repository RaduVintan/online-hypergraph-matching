module

public import Matching.Coding

@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Online
open Batch
variable {T q k : ℕ} {P V : Type} [Fintype P] [Fintype V]

def positions (T q : ℕ) (S : Finset ℕ) := (univ : Finset (Pos T q)).filter (fun x => idx x ∈ S)
lemma mem_positions {S : Finset ℕ} (x : Pos T q) : x ∈ positions T q S ↔ idx x ∈ S := by
  simp [positions]
lemma size_positions {S : Finset ℕ} (h : S ⊆ range (T*q)) :
    (positions T q S).card = S.card := by
  rw [← card_image_of_injective (positions T q S) idx_inj]
  congr 1
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_positions x).mp hx
  · intro hi
    have he := h hi
    rw [← idx_all] at he
    obtain ⟨x,_,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨x,(mem_positions _).mpr hi,rfl⟩

variable (G : Game T q Unit P V) (hk : Fintype.card P = k)
lemma forward_match (w : Hist T q) {S} (h : Gain.Matching (arrival G w) (T*q) S) :
    Batch.Matching G w (positions T q S) := by
  intro x hx y hy hn
  have hd : Disjoint (arrival G w (idx x)) (arrival G w (idx y)) :=
    h.2 ((mem_positions _).mp hx) ((mem_positions _).mp hy) (fun he => hn (idx_inj he))
  rw [at_idx,at_idx] at hd
  exact pack_disjoint.mp hd

lemma backward_match (w : Hist T q) {S} (h : Batch.Matching G w S) :
    Gain.Matching (arrival G w) (T*q) (S.image idx) := by
  constructor
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (idx_lt x)
  · intro i hi j hj hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    change Disjoint (arrival G w (idx x)) (arrival G w (idx y))
    rw [at_idx,at_idx]
    exact pack_disjoint.mpr (h x hx y hy (fun he => hn (congrArg idx he)))

variable (L : Policy k)
def induced (hk : Fintype.card P = k) (L : Policy k) : Law T q Unit :=
  fun w S => L.ev (input G hk w) (T*q) (fun O => if positions T q O = S then 1 else 0)

/-- Identity for the pushforward of any online output law to round slots. -/
lemma transform (w : Hist T q) (f : Finset (Pos T q) → ℝ) :
    ∑ S, induced G hk L w S * f S =
      L.ev (input G hk w) (T*q) (fun O => f (positions T q O)) := by
  let g := fun (S : Finset (Pos T q)) (O : Finset ℕ) =>
    f S * (if positions T q O = S then 1 else 0)
  have h : (fun O => f (positions T q O)) = (fun O => ∑ S, g S O) := by
    funext O
    simp [g,mul_ite]
  rw [h,L.sum]
  apply sum_congr rfl
  intro S _
  unfold g induced
  rw [L.mul,mul_comm]

lemma marginal (w : Hist T q) (x : Pos T q) :
    marg (induced G hk L) w x =
      L.ev (input G hk w) (T*q) (fun O => if idx x ∈ O then 1 else 0) := by
  have h := transform G hk L w (fun S => if x ∈ S then 1 else 0)
  simp only [mem_positions] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro S _
  by_cases hs : x ∈ S <;> simp [hs]

lemma value (w : Hist T q) :
    payoff (induced G hk L) w = L.ev (input G hk w) (T*q) size := by
  rw [payoff,transform]
  exact L.congr _ _ fun O ho => congrArg Nat.cast (size_positions ho.1)

lemma induced_legal : Legal G (induced G hk L) where
  pos w S := by
    unfold induced
    refine (L.const _ _ 0).ge.trans (L.mono _ _ ?_)
    intro O _;split <;> norm_num
  prob w := by simpa [L.const] using transform G hk L w (fun _ => 1)
  support w S h := by
    apply Classical.byContradiction
    intro hn
    apply h
    unfold induced; refine (L.congr _ _ ?_).trans (L.const _ _ 0)
    intro O ho
    by_cases eq : positions T q O = S
    · exact (hn (eq ▸ forward_match G w ho)).elim
    · simp [eq]
  prefix_eq w w' i h c r := by
    rw [marginal,marginal]
    let x : Pos T q := (i,c,r)
    let n := (i.val+1)*q
    have hn : n ≤ T*q := Nat.mul_le_mul_right q i.isLt
    let f : Test := fun O => if idx x ∈ O then 1 else 0
    have he : (fun O : Finset ℕ => f (O.filter (· < n))) = f := by
      funext O
      simp only [f,mem_filter,show idx x < n from idx_end x,and_true]
    have h1 := L.causal (input G hk w) (input G hk w') n (T*q)
      (same_arrivals G w w' i h) hn f
    have h2 := L.causal (input G hk w') (input G hk w') n (T*q) (fun _ _ => rfl) hn f
    rw [he] at h1 h2
    exact h1.trans h2.symm
end Online
