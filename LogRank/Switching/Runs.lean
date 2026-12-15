module
public import LogRank.Switching.Chords
public import LogRank.Switching.Spec

/-!
# Projection on a single cylinder and on a bounded number of runs

A public or Bob-local run decomposition is enough. Neither the input
to Alice nor the bits already transmitted need to determine the
boundaries. Clipping the time interval can be performed by Bob.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

open Ordered

variable [Fintype X] [Fintype Y] {m c N : ℕ}
  {s : ℕ → X → Y → Axis → ℝ}

def Parabola (a : ℝ × ℝ) : Prop := a.2 = a.1 ^ 2

lemma parabola_unique : UniqueChords Parabola := by
  intro a b d e ha hb hd he hne h
  have hu : b.1 - a.1 = e.1 - d.1 := congrArg Prod.fst h
  have hv : b.2 - a.2 = e.2 - d.2 := congrArg Prod.snd h
  have hp : b.1 - a.1 ≠ 0 := by
    intro hz
    have ht := sub_eq_zero.mp hz
    exact hne (Prod.ext ht (hb.trans ((congrArg (· ^ 2) ht).trans ha.symm)))
  unfold Parabola at *
  rw [ha,hb,hd,he] at hv
  have hw : (b.1 - a.1) * (b.1 + a.1) = (e.1 - d.1) * (e.1 + d.1) := by
    nlinarith
  rw [← hu] at hw
  have h₁ : a.1 = d.1 := by linarith [mul_left_cancel₀ hp hw]
  exact Prod.ext h₁ (by rw [ha,hd,h₁])

def clip (l r i : ℕ) : ℕ := min r (max l i)

def clipped (s : ℕ → X → Y → Axis → ℝ) (l r : Y → ℕ) (z : Y → Bool)
    (i : ℕ) (x : X) (y : Y) : ℝ × ℝ :=
  let a := s (clip (l y) (r y) i) x y
  (a .p,a (reg (z y)))

omit [Fintype X] [Fintype Y] in
lemma clipped_steps (hs : VectorSteps s m c) (l r : Y → ℕ) (z : Y → Bool) :
    VectorSteps (clipped s l r z) m c := by
  intro i hi
  let u (a : Axis → ℝ) (y : Y) : ℝ × ℝ :=
    if l y ≤ i ∧ i < r y then (a .p,a (reg (z y))) else 0
  have he (x : X) (y : Y) :
      clipped s l r z (i+1) x y - clipped s l r z i x y =
        u (s (i+1) x y - s i x y) y := by
    by_cases h : l y ≤ i ∧ i < r y
    · have ha : clip (l y) (r y) (i+1) = i+1 := by unfold clip; omega
      have hb : clip (l y) (r y) i = i := by unfold clip; omega
      simp [clipped,ha,hb,u,h]
    have ha : clip (l y) (r y) (i+1) = clip (l y) (r y) i := by unfold clip; omega
    simp [clipped,ha,u,h]
  simpa only [he] using (hs i hi).map u

def Phase (s : ℕ → X → Y → Axis → ℝ) (l r : Y → ℕ) (z : Y → Bool) : Prop :=
  ∀ x y i, l y ≤ i → i ≤ r y → s i x y (reg (z y)) = (s i x y .p)^2

theorem phase_protocol (hs : VectorSteps s m c)
    {l r : Y → ℕ} {z : Y → Bool} (hl : ∀ y, l y ≤ r y)
    (hr : ∀ y, r y ≤ m) (hz : Phase s l r z) :
    BobProtocol (fun x y => s (r y) x y .p - s (l y) x y .p)
      (8192 * (Nat.clog 2 (2+m) + c)^3) := by
  have ht : Translated (clipped s l r z) m := by
    intro y
    refine ⟨Parabola,parabola_unique,fun x => ⟨0,fun i _ => ?_⟩⟩
    rw [add_zero]
    apply hz x y (clip (l y) (r y) i)
    · exact le_min (hl y) (le_max_left _ _)
    exact min_le_left _ _
  have hu := unique_chord_protocol (clipped_steps hs l r z) ht (Nat.zero_le m) le_rfl
  have ha (y) : clip (l y) (r y) m = r y := by unfold clip; have := hr y; omega
  have hb (y) : clip (l y) (r y) 0 = l y := by unfold clip; have := hl y; omega
  simpa only [delta,clipped,ha,hb,Prod.fst_sub] using hu.map fun a _ => a.1

/-- Bob names a single crossing step. A zero-length crossing needs
no change and is allowed at any point. -/
lemma crossing (hs : VectorSteps s m c)
    {l r : Y → ℕ} (hl : ∀ y, l y ≤ r y) (hr : ∀ y, r y ≤ m) (hu : ∀ y, r y ≤ l y + 1) :
    BobProtocol (fun x y => s (r y) x y .p - s (l y) x y .p) (size m c) := by
  let a (y) : Fin (m+1) := ⟨l y,Nat.lt_succ_of_le ((hl y).trans (hr y))⟩
  have hcard : Fintype.card (Fin (m+1)) ≤ 2^(Nat.clog 2 (2+m)) := by
    rw [Fintype.card_fin]
    exact le_trans (by omega : m+1 ≤ 2+m) (Nat.le_pow_clog (by decide) _)
  rw [size,Nat.add_comm _ c]
  apply BobOn.univ
  apply Ordered.Rank.bob a hcard
  intro j
  by_cases hj : j.val < m
  · have hp := (hs j.val hj).map fun u y => if l y = r y then 0 else u .p
    refine ⟨_,hp,fun x _ y hy => ?_⟩
    have h : l y = j.val := congrArg Fin.val (mem_filter.mp hy).2
    by_cases he : l y = r y
    · simp [he]
    have ht : r y = j.val+1 := by have := hu y; have := hl y; omega
    simp [ht,h]
  refine ⟨_,BobProtocol.leaf (fun _ => 0) _,fun x _ y hy => ?_⟩
  have h : l y = j.val := congrArg Fin.val (mem_filter.mp hy).2
  have he : l y = r y := by have := hr y; have := hl y; omega
  simp [he]

/-- N runs with one active cylinder throughout each run. Consecutive
runs may share a boundary or be separated by one transition. The
boundaries and labels may all depend on Bob's input. -/
def Runs (s : ℕ → X → Y → Axis → ℝ) (m N : ℕ) : Prop :=
  ∃ a q : ℕ → Y → ℕ, ∃ z : ℕ → Y → Bool, a 0 = 0 ∧ (∀ y, a N y = m) ∧
    (∀ j ≤ N, ∀ y, a j y ≤ m) ∧
    ∀ j < N, (∀ y, a j y ≤ q j y ∧ q j y ≤ a (j+1) y ∧ a (j+1) y ≤ q j y + 1) ∧
      Phase s (a j) (q j) (z j)

theorem runs_protocol (hs : VectorSteps s m c) (h : Runs s m N) :
    BobProtocol (fun x y => s m x y .p - s 0 x y .p)
      (N * (8192 * (size m c)^3 + size m c)) := by
  obtain ⟨a,q,z,h₀,hN,ha,hp⟩ := h
  have hu (i : ℕ) (hi : i ≤ N) :
      BobProtocol (fun x y => s (a i y) x y .p - s 0 x y .p)
        (i * (8192 * (size m c)^3 + size m c)) := by
    induction i with
    | zero =>
      simpa [h₀] using (BobProtocol.leaf (X := X) (fun _ : Y => (0:ℝ)) 0)
    | succ i ih =>
      obtain ⟨ht,hz⟩ := hp i hi
      have hq := phase_protocol hs (fun y => (ht y).1)
        (fun y => (ht y).2.1.trans (ha _ hi y)) hz
      have hr := crossing hs (fun y => (ht y).2.1) (ha _ hi) (fun y => (ht y).2.2)
      have hw := (hr.pair hq).map (fun w _ => w.1 + w.2)
      rw [Nat.succ_mul]
      simpa only [sub_add_sub_cancel,size] using
        (hw.pair (ih (by omega))).map (fun w _ => w.1 + w.2)
  simpa only [hN] using hu N le_rfl

/-- If Bob knows one cylinder containing the whole path, the number of
changes to either register does not appear in the cost. -/
theorem single_cylinder (hs : VectorSteps s m c) (z : Y → Bool)
    (h : ∀ x y i, i ≤ m → s i x y (reg (z y)) = (s i x y .p)^2) :
    BobProtocol (fun x y => s m x y .p - s 0 x y .p)
      (8192 * (Nat.clog 2 (2+m) + c)^3) :=
  phase_protocol hs (l := fun _ => 0) (r := fun _ => m) (z := z)
    (fun _ => Nat.zero_le m) (fun _ => le_rfl) (fun x y i _ => h x y i)

theorem runs_endpoint {f : X → Y → Bool} (hs : VectorSteps s m c) (h : Runs s m N)
    (h₀ : ∀ x y, s 0 x y .p = 0) (he : ∀ x y, s m x y .p = bit (f x y)) :
    Protocol f (N * (8192 * (size m c)^3 + size m c) + 1) := by
  let test (a : ℝ) := decide (a = 1)
  have ht (b : Bool) : test (bit b) = b := by cases b <;> simp [test,bit]
  have hu := ((runs_protocol hs h).map (fun a _ => test a)).announce
  simpa only [h₀,sub_zero,he,ht] using hu

end LogRank.Switching
