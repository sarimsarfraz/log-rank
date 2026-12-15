module
public import LogRank.Switching.Cube
public import LogRank.Ordered.Basic

/-!
# Public selectors on polynomial graphs

The two registers are -w and -(v+w). Rendering them uses the same
linear part at both values of the public selector. Hence the next
graph increment can be decoded from the original one-bit increment
and the pair of public selector values.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

variable {f : X → Y → Bool} {m n : ℕ} {F : ℝ → ℝ}
  {V : (Fin (n+2) → ℝ) → Prop} {L : List (Move X Y)}

structure Display (F : ℝ → ℝ) {n : ℕ} (V : (Fin (n+2) → ℝ) → Prop) where
  render : Bool → (Axis → ℝ) → Fin (n+2) → ℝ
  zero : render false 0 = 0
  first : ∀ b a, render b a 0 = a .p
  selector : ∀ b a, render b a 1 = bit b
  fits : ∀ b a, a (reg b) = F (a .p) → V (render b a)
  difference : ∀ i j a b, render j b - render i a = render j (b-a) - render i 0

lemma Tracked.selector (h : Tracked F L) (h0 : F 0 = 0) :
    ∃ z : ℕ → Bool, z 0 = false ∧ ∀ i ≤ L.length, ∀ x y,
      path L i x y (reg (z i)) = F (path L i x y .p) := by
  have hh (i : ℕ) : ∃ b, (i = 0 → b = false) ∧ (i ≤ L.length →
      ∀ x y, path L i x y (reg b) = F (path L i x y .p)) := by
    by_cases hi : i = 0
    · subst i
      exact ⟨false,fun _ => rfl,fun _ x y => by simp [path_zero,h0]⟩
    by_cases he : i ≤ L.length
    · obtain ⟨b,hb⟩ := h i he
      exact ⟨b,fun e => (hi e).elim,fun _ => hb⟩
    exact ⟨false,fun _ => rfl,fun f => (he f).elim⟩
  choose z hz using hh
  exact ⟨z,(hz 0).1 rfl,fun i => (hz i).2⟩

theorem Display.onGraph (D : Display F V) (h0 : F 0 = 0) (h : Tracked F L)
    (he : ∀ x y, point L x y .p = bit (f x y)) : OnGraph V f L.length := by
  obtain ⟨z,hz,ha⟩ := h.selector h0
  let s (i : ℕ) (x : X) (y : Y) := D.render (z i) (path L i x y)
  refine ⟨s,fun x y => ?_,?_,?_,fun x y => ?_⟩
  · simp [s,hz,path_zero,D.zero]
  · intro i hi
    have hb := (path_steps L i hi).map fun w _ => D.render (z (i+1)) w - D.render (z i) 0
    simpa only [s,← D.difference] using hb
  · exact fun i hi => ⟨z i,fun x y => ⟨D.selector _ _,D.fits _ _ (ha i hi x y)⟩⟩
  simp only [s,D.first,path,List.take_length,he]

def cubicDisplay : Display (fun p => p^3) (n := 2) Cubic where
  render z a := ![a .p,bit z,a .u - a .v,-a .u]
  zero := by funext i; fin_cases i <;> simp [bit]
  first _ _ := rfl
  selector _ _ := rfl
  fits z a h := by
    cases z
    · change a .u = (a .p)^3 at h
      change (a .p)^3 + 0 * (a .u - a .v) + -a .u = 0
      rw [h]
      ring
    change a .v = (a .p)^3 at h
    change (a .p)^3 + 1 * (a .u - a .v) + -a .u = 0
    rw [h]
    ring
  difference i j a b := by
    funext t
    fin_cases t <;> simp <;> ring

def quadraticDisplay : Display (fun p => p^2) (n := 3) Quadrics where
  render z a := ![a .p,bit z,a .u - a .v,-a .u,(bit z)^2]
  zero := by funext i; fin_cases i <;> simp [bit]
  first _ _ := rfl
  selector _ _ := rfl
  fits z a h := by
    refine ⟨?_,rfl⟩
    cases z
    · change a .u = (a .p)^2 at h
      change (a .p)^2 + 0 * (a .u - a .v) + -a .u = 0
      rw [h]
      ring
    change a .v = (a .p)^2 at h
    change (a .p)^2 + 1 * (a .u - a .v) + -a .u = 0
    rw [h]
    ring
  difference i j a b := by
    funext t
    fin_cases t <;> simp <;> ring

theorem cubic_path [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    ∃ m ≤ (rank f)^3 + rank f, OnCubic f m := by
  obtain ⟨L,hl,_,_,ht,he⟩ := cubic_trace f
  exact ⟨L.length,hl,cubicDisplay.onGraph (by norm_num) ht he⟩

theorem quadratic_path [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    OnQuadrics f ((rank f)^2 + rank f) := by
  obtain ⟨L,hl,_,_,ht,he⟩ := exact_path f
  rw [← hl]
  exact quadraticDisplay.onGraph (by norm_num) ht he

theorem cubic_iff : Conjecture ↔ Polylog OnCubic := by
  constructor
  · exact fun h => polylog_of_rank h fun _ _ hp => OnGraph.rank_le hp
  intro h
  apply conjecture_of_reduction h 3
  intro X Y _ _ f
  obtain ⟨m,hm,hp⟩ := cubic_path f
  exact ⟨m,by nlinarith,hp⟩

theorem quadrics_iff : Conjecture ↔ Polylog OnQuadrics := by
  constructor
  · exact fun h => polylog_of_rank h fun _ _ hp => OnGraph.rank_le hp
  intro h
  apply conjecture_of_reduction h 2
  intro X Y _ _ f
  exact ⟨_,by nlinarith,quadratic_path f⟩

end LogRank.Switching
