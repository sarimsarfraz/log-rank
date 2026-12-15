module
public import LogRank.Switching.Spec
public import LogRank.Ordered.Factors
public import LogRank.Products.Protocol

/-!
# Endpoint rank and uniform conversion of polylogarithmic estimates

The geometric conditions are irrelevant to the rank upper bound.
Converting a polynomial increase in length changes only the leading
constant in a polylogarithmic protocol estimate.
-/
@[expose] public section
noncomputable section
namespace LogRank.Switching
open Finset
open scoped Classical

variable {X Y : Type}

open TwoThirds

variable {m c : ℕ} {f : X → Y → Bool}
  {P Q : ∀ {X Y : Type}, (X → Y → Bool) → ℕ → Prop}

lemma transfer {C k a b t : ℕ} (h : Protocol f (C * (Nat.clog 2 (2+a))^k))
    (hab : 2+a ≤ (2+b)^t) :
    Protocol f (C * t^k * (Nat.clog 2 (2+b))^k) := by
  have ht : Nat.clog 2 (2+a) ≤ t * Nat.clog 2 (2+b) := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm t,pow_mul]
    exact hab.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)
  rw [Nat.mul_assoc,← mul_pow]
  exact h.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

lemma polylog_of_imp (h : Polylog P)
    (hp : ∀ {X Y : Type} (f : X → Y → Bool) (m : ℕ), Q f m → P f m) :
    Polylog Q := by
  obtain ⟨C,k,h⟩ := h
  exact ⟨C,k,fun f m hq => h f m (hp f m hq)⟩

lemma conjecture_of_reduction (h : Polylog P) (t : ℕ)
    (hr : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool),
      ∃ m : ℕ, 2+m ≤ (2 + rank f)^t ∧ P f m) :
    Conjecture := by
  obtain ⟨C,k,h⟩ := h
  refine ⟨C*t^k,k,?_⟩
  intro X Y _ _ f
  obtain ⟨m,hm,hp⟩ := hr f
  exact transfer (h f m hp) hm

lemma polylog_of_rank (h : Conjecture)
    (hr : ∀ {X Y : Type} [Fintype X] [Fintype Y] (f : X → Y → Bool) (m : ℕ),
      P f m → rank f ≤ 2*m) :
    Polylog P := by
  obtain ⟨C,k,h⟩ := h
  refine ⟨C*2^k,k,?_⟩
  intro X Y _ _ f m hp
  exact transfer (t := 2) (h f) (by nlinarith [hr f m hp])

lemma endpoint_rank [Fintype Y] {I : Type} {s : ℕ → X → Y → I → ℝ}
    (h0 : ∀ x y, s 0 x y = 0) (hs : Ordered.VectorSteps s m c) (i : I)
    (he : ∀ x y, s m x y i = bit (f x y)) :
    rank f ≤ 2^c * m := by
  have h : Ordered.Steps (fun t x y => s t x y i) m c :=
    fun t ht => (hs t ht).map fun v _ => v i
  have H := (h.sum (l := 0) (n := m) (by omega)).rank_le
  have hm : Ordered.delta (fun t x y => s t x y i) 0 (0+m) =
      fun x y => bit (f x y) := by
    funext x y
    simp [Ordered.delta,h0,he]
  rwa [hm,Nat.mul_comm m] at H

lemma OnCylinders.rank_le [Fintype Y] (h : OnCylinders f m) : rank f ≤ 2*m := by
  obtain ⟨s,h0,hs,_,he⟩ := h
  exact endpoint_rank h0 hs Axis.p he

lemma OnGraph.rank_le [Fintype Y] {n : ℕ} {V : (Fin (n+2) → ℝ) → Prop}
    (h : OnGraph V f m) : rank f ≤ 2*m := by
  obtain ⟨s,h0,hs,_,he⟩ := h
  exact endpoint_rank h0 hs 0 he

theorem sign_iff : SignConjecture ↔ Conjecture := by
  constructor
  · rintro ⟨C,k,h⟩
    refine ⟨C*2^k,k,?_⟩
    intro X Y _ _ f
    have hr := (((Factors.full (fun x y => bit (f x y))).scale 2).add (Factors.const (-1))).rank_le
    rw [show (fun x y => 2 * bit (f x y) + -1) = (fun x y => sign (f x y)) by
      funext x y; cases hf : f x y <;> norm_num [hf,bit,sign]] at hr
    apply transfer (t := 2) (h f)
    unfold rank
    nlinarith
  · rintro ⟨C,k,h⟩
    refine ⟨C*2^k,k,?_⟩
    intro X Y _ _ f
    have hr := (((Factors.full (fun x y => sign (f x y))).scale (1/2)).add
      (Factors.const (1/2))).rank_le
    rw [show (fun x y => (1/2) * sign (f x y) + 1/2) = (fun x y => bit (f x y)) by
      funext x y; cases hf : f x y <;> norm_num [hf,bit,sign]] at hr
    apply transfer (t := 2) (h f)
    unfold rank
    nlinarith

end LogRank.Switching
