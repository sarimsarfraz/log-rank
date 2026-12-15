module

public import LogRank.MultiplicativeWalk.TraceProtocol

/-!
# Fixed trace dictionaries and locally chosen private masks
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

namespace Traces
open Fractional Real
variable {W Z : Submodule ℝ (X → ℝ)} {S A : Finset X} {T : Finset Y}
  {g : X → Bool} {f : X → Y → Bool} {k N d L n B : ℕ} {R : Fin k → Finset X}
  {δ : ℝ}
variable {D : Finset (Finset X)}

theorem Fixed.adaptive (h : Fixed f W D k) (δ : ℝ) :
    Adaptive f W (Trace.traceSpace D) D.card k δ := by
  intro A hn
  let E := D.image (A ∩ ·)
  have he (R) (hr : R ∈ D) : A ∩ R ∈ E := mem_image_of_mem _ hr
  refine ⟨E,card_image_le,?_,?_,?_⟩
  · intro U hU
    obtain ⟨R,_,rfl⟩ := mem_image.mp hU
    exact inter_subset_left
  · intro y
    rcases h A hn y with hf|⟨R,hr,hR⟩
    · exact Or.inl hf
    exact Or.inr ⟨_,fun i => he _ (hr i).1,hR⟩
  by_cases hl : ∀ R ∈ D, (A ∩ R).Nonempty → (1-δ)*dim W A < dim W (A ∩ R)
  · left
    intro y
    rcases h A hn y with hf|⟨R,hr,hR⟩
    · exact Or.inl hf
    exact Or.inr ⟨_,fun i => ⟨he _ (hr i).1,hl _ (hr i).1 (hr i).2⟩,hR⟩
  push Not at hl
  obtain ⟨R,hr,⟨x,hx⟩,hl⟩ := hl
  obtain ⟨ha,hx⟩ := mem_inter.mp hx
  refine Or.inr ⟨Trace.indicator R,Submodule.subset_span ⟨⟨R,hr⟩,rfl⟩,
    ⟨x,ha,by simp [Trace.indicator,hx]⟩,fun x ha hx => ?_⟩
  have hh : x ∈ R := by_contra fun h => hx (ite_eq_right h)
  exact ⟨_,he R hr,mem_inter.mpr ⟨ha,hh⟩,hl⟩

theorem fixed_bound : FixedBound := by
  intro X Y _ _ f W D d k B δ hd hδ hδ' hv hp ht
  exact adaptive_bound f W _ d _ _ k B δ hd hδ hδ' hv (Trace.traceSpace_dim D)
    (hp.adaptive δ) ht

/-- A private mask may depend on the column and the current rows. Each
of its two level sets only has to contain a nonempty dictionary trace. -/
def Masks (f : X → Y → Bool) (W : Submodule ℝ (X → ℝ)) (D : Finset (Finset X)) : Prop :=
  ∀ A : Finset X, A.Nonempty → ∀ y, Flat A (fun x => f x y) ∨
    (Fits A W (fun x => sign (f x y)) ∧ ∃ q : X → Bool,
      Fits A W (fun x => sign (f x y) * sign (q x)) ∧
      ∀ b, ∃ R ∈ D, (A ∩ R).Nonempty ∧ ∀ x ∈ A ∩ R, q x = b)

theorem Masks.fixed (h : Masks f W D) : Fixed f W D 2 := by
  intro A hn y
  rcases h A hn y with hf|⟨hf,q,hq,hR⟩
  · exact Or.inl hf
  choose R hr hh he using hR
  let b (i : Fin 2) : Bool := decide (i = 1)
  obtain ⟨u,hu,h⟩ := hf.split hq
  obtain ⟨v,hv,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨hv,hv'⟩ := vanish_out hv
  obtain ⟨hw,hw'⟩ := vanish_out hw
  let a (i : Fin 2) := if b i then w else v
  refine Or.inr ⟨fun i => R (b i),fun i => ⟨hr _,hh _⟩,a,?_,?_⟩
  · intro i
    have hc := he (b i)
    unfold a
    cases hi : b i with
    | false =>
      simp only [Bool.false_eq_true,↓reduceIte]
      exact ⟨hv,fun x hx => hv' x (mem_filter.mpr
        ⟨(mem_inter.mp hx).1,(hc x hx).trans hi⟩)⟩
    | true =>
      simp only [↓reduceIte]
      exact ⟨hw,fun x hx => hw' x (mem_filter.mpr
        ⟨(mem_inter.mp hx).1,(hc x hx).trans hi⟩)⟩
  intro x hx
  rw [Fin.sum_univ_two]
  simpa [a,b] using h x hx

#print axioms fixed_bound
#print axioms Masks.fixed

end Traces

end LogRank.MultiplicativeWalk
