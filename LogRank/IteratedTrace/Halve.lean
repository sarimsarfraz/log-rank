module
public import LogRank.IteratedTrace.Transfer

/-! A variable threshold for one halving of the subspace dimension. -/
@[expose] public section
noncomputable section
namespace LogRank.IteratedTrace
open Finset Ordered Module
open scoped Classical

variable {X Y Z I : Type} {S A U B R : Finset X} {T Q : Finset Y}
  {a b c d e h k l m n p q r t u : ℕ}

variable {V W : Space X} {f g : X → ℝ} {D : I → Finset X} {F : X → Y → ℝ}

open Trace

def Window (m t u r : ℕ) : Prop :=
  u * (m-1)^t < r * m^t

lemma Window.start (hm : 2 ≤ m) (hr : u < 2*r) : Window m m u r := by
  unfold Window
  calc
    _ < 2*r*(m-1)^m := Nat.mul_lt_mul_of_pos_right hr (pow_pos (by omega) _)
    _ = r*(2*(m-1)^m) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (double hm)

lemma Window.end_lt (hw : Window m 0 u r) : u < r := by
  simpa [Window] using hw

lemma Window.next (hw : Window m (t+1) u r) (hl : m*a+u ≤ m*u) :
    Window m t a r := by
  have hp : m*a ≤ (m-1)*u := by
    rw [Nat.sub_mul,one_mul]
    omega
  unfold Window at *
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le m)
  calc
    _ = (m*a)*(m-1)^t := by ring
    _ ≤ (m-1)*u*(m-1)^t := Nat.mul_le_mul_right _ hp
    _ = u*(m-1)^(t+1) := by ring
    _ < r*m^(t+1) := hw
    _ = _ := by ring

variable [NeZero k] [Fintype X] [Fintype I]

def Below (D : I → Finset X) (k : ℕ) [NeZero k] (F : X → Y → ℝ)
    (h r c : ℕ) :=
  ∀ {V S T}, Ready D k F h S T V → dim V S < r → BobOn F S T c

omit [Fintype X] [Fintype I] in
theorem Below.mono (hp : Below D k F h r c) (hc : c ≤ b) : Below D k F h r b :=
  fun hV hr => (hp hV hr).mono hc

lemma on_high (hp : Ready D k F (h+1) S T V) (ha : A ⊆ S)
    (hh : ∀ i, (A ∩ D i).Nonempty → ¬ Low V S (k*q) (A ∩ D i))
    (hr : dim V S < q*u) (more : Below D k F h u b) :
    BobOn F A T (b+1+logs (Fintype.card I ^ k)) := by
  by_cases hn : A.Nonempty
  swap
  · exact ⟨_,.leaf (fun _ => 0) _,fun x hx => (hn ⟨x,hx⟩).elim⟩
  apply (choose hp ha hn).bob
  rintro Q (hf|⟨J,hJ,hp'⟩)
  · exact hf.protocol _
  have he := cut_small (V := V) (q := q) ha (D ∘ J) (NeZero.pos k)
    (fun i => hh _ (hJ i))
  apply split (L := D ∘ J)
  intro a
  apply more (hp' a)
  exact (dim_le ..).trans_lt (lt_of_mul_lt_mul_left (he.trans_lt hr) (Nat.zero_le _))

/-- At every intermediate stage two alternatives must fit. A row
deletion uses one label. A column choice can happen as late as the
last deletion, so its whole continuation must fit the smaller budget. -/
theorem phase (hr : 2*r ≤ q*u)
    (base : Below D k F (h+1) r c) (more : Below D k F h u b)
    (hb : b+1+logs (Fintype.card I ^ k) ≤ c)
    (hp : Ready D k F (h+1) S T V) (hu : dim V S < 2*r)
    (hw : Window (k*q) t (dim V S) r) :
    BobOn F S T (c+t*logs (Fintype.card I)) := by
  induction t generalizing S with
  | zero => simpa using base hp hw.end_lt
  | succ t ih =>
    obtain ⟨A,ha,hh,U,hU,hR,he⟩ := prune D (Low V S (k*q)) univ S
    rw [card_univ] at hU
    have hall : Cover S (2^logs (Fintype.card I))
        (fun R => R ⊆ S ∧ (Low V S (k*q) R ∨ R = A)) :=
      ⟨U,hU.trans (lt_logs _),hR,he⟩
    rw [Nat.succ_mul,← add_assoc]
    apply hall.alice
    rintro R ⟨hR,hl|rfl⟩
    · exact ih (hp.restrict hR Subset.rfl) ((dim_mono _ hR).trans_lt hu) (hw.next hl)
    exact (on_high hp ha (fun i => hh i (mem_univ _)) (hu.trans_le hr) more).mono
      (hb.trans (Nat.le_add_right _ _))

theorem halve (hm : 2 ≤ k*q) (hr : 2*r ≤ q*u)
    (base : Below D k F (h+1) r c) (more : Below D k F h u b)
    (hb : b+1+logs (Fintype.card I ^ k) ≤ c) :
    Below D k F (h+1) (2*r) (c + k*q*logs (Fintype.card I)) := by
  intro V S T hp hu
  exact phase hr base more hb hp hu (Window.start hm hu)

end LogRank.IteratedTrace
