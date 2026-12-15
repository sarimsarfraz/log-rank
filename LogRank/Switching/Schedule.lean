module
public import LogRank.Switching.Square

/-!
# A schedule fixed by the number of columns

Even the *sequence* of axes may be fixed in advance for a given
number of first-coordinate writes. The active cylinder is prescribed
by the parity of the number of such writes so far.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {f : X → Y → Bool} {m n : ℕ} {L : List (Move X Y)}

def toggle : ℕ → Bool
  | 0 => false
  | i+1 => !(toggle i)

def schedule : ℕ → List Axis
  | 0 => []
  | i+1 => schedule i ++ List.replicate (2*i+1) (reg (!toggle i)) ++ [.p]

def Follows (L : List (Move X Y)) : Prop :=
  ∀ i ≤ L.length, Active (fun p => p^2) (L.take i) (toggle (writes (L.take i)))

def Scheduled (f : X → Y → Bool) (m : ℕ) : Prop :=
  ∃ L : List (Move X Y), L.length = m ∧ L.map Move.axis = schedule (writes L) ∧
    (∀ a ∈ L, if a.axis = .p then Original f a.term.test else ProductTest f a.term.test) ∧
    Follows L ∧ ∀ x y, point L x y .p = bit (f x y)

lemma schedule_length (n : ℕ) : (schedule n).length = n^2+n := by
  induction n with
  | zero => simp [schedule]
  | succ n ih =>
    rw [schedule,List.length_append,List.length_append,List.length_replicate,
      List.length_singleton,ih]
    ring

lemma Follows.last {a : Move X Y} (h : Follows L)
    (ha : Active (fun p => p^2) (L ++ [a]) (toggle (writes (L ++ [a])))) :
    Follows (L ++ [a]) := by
  intro i hi
  by_cases he : i ≤ L.length
  · rw [List.take_append_of_le_length he]
    exact h _ he
  have ht : i = (L ++ [a]).length := by
    simp only [List.length_append,List.length_singleton] at *
    omega
  rw [ht,List.take_length]
  exact ha

lemma Follows.prepare {b : Bool} (h : Follows L) (hb : b = toggle (writes L))
    (G : List (Atom X Y)) : Follows (L ++ prep b G) := by
  subst b
  intro i _
  by_cases he : i ≤ L.length
  · rw [List.take_append_of_le_length he]
    exact h _ he
  rw [List.take_append,List.take_of_length_le (le_of_not_ge he)]
  have ht (j : ℕ) : (prep (toggle (writes L)) G).take j =
      prep (toggle (writes L)) (G.take j) := by simp [prep]
  rw [ht,writes_append,prep_writes,Nat.add_zero]
  have ha := h L.length le_rfl
  rw [List.take_length] at ha
  intro x y
  simp [point_append,prep_point,reg_ne_other,(reg_ne _).symm]
  exact ha x y

lemma old_count (n : ℕ) : lag (fun m => m+1) n = n := by cases n <;> rfl

lemma scheduled_columns (f : X → Y → Bool) (G : List (Atom X Y))
    (ho : ∀ g ∈ G, Original f g.test) :
    ∃ L H, (square f).State G L (toggle G.length) H ∧
      L.map Move.axis = schedule G.length ∧ Follows L := by
  induction G using List.reverseRecOn with
  | nil =>
    refine ⟨[],[],Expansion.initial _,rfl,?_⟩
    intro i _ x y
    simp [point]
  | append_singleton G g ih =>
    have hg := ho g (by simp)
    have hG (q) (hq : q ∈ G) := ho q (List.mem_append_left _ hq)
    obtain ⟨L,H,hs,hm,hf⟩ := ih hG
    have hh : H.length = G.length := hs.old.trans (old_count _)
    have hv := hs.extend hG g hg
    let U := (square f).advance G L (toggle G.length) H g
    have ht : (square f).State (G ++ [g]) U (toggle (G ++ [g]).length)
        ((square f).terms G g) := by
      rw [List.length_append,List.length_singleton,toggle]
      exact hv
    refine ⟨U,_,ht,?_,?_⟩
    · simp only [U,Expansion.advance,List.map_append,hm,prep,List.map_map,
        Function.comp_def,List.map_const',List.length_append,List.length_singleton,
        hh,Expansion.len,List.map_cons,List.map_nil,schedule]
      rw [← List.replicate_add]
      change schedule G.length ++ List.replicate (G.length + (G.length + 1))
        (reg (!toggle G.length)) ++ [.p] = _
      rw [two_mul,Nat.add_assoc G.length]
    refine (hf.prepare (b := toggle G.length) (by rw [hs.count]) _).last ?_
    change Active (fun p => p^2) U (toggle (writes U))
    rw [ht.count]
    exact ht.active

theorem scheduled_path [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Scheduled f ((rank f)^2 + rank f) := by
  obtain ⟨G,hg,ho,he⟩ := columns f
  obtain ⟨L,H,hs,hm,hf⟩ := scheduled_columns f G ho
  refine ⟨L,?_,?_,hs.moves,hf,fun x y => (hs.current x y).trans (he x y)⟩
  · rw [← List.length_map (f := Move.axis),hm,schedule_length,hg]
  rwa [hs.count]

lemma Scheduled.restricted (h : Scheduled f m) : Restricted f m := by
  obtain ⟨L,rfl,hs,ha,hf,he⟩ := h
  have hn := congrArg List.length hs
  rw [List.length_map,schedule_length] at hn
  refine ⟨L,rfl,?_,by omega,fun i hi => ⟨_,hf i hi⟩,he⟩
  intro a h
  have hv := ha a h
  split at hv
  · exact .inr (.inl hv)
  exact .inr (.inr hv)

theorem scheduled_iff : Conjecture ↔ Polylog Scheduled := by
  constructor
  · exact fun h => polylog_of_imp (restricted_iff.mp h) (fun _ _ hp => hp.restricted)
  intro h
  apply conjecture_of_reduction h 2
  intro X Y _ _ f
  exact ⟨_,by nlinarith,scheduled_path f⟩

end LogRank.Switching
