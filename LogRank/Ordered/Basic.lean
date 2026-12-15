module
public import LogRank.OrderedSpec

/-! Elementary operations on protocols with a local decoder. -/
@[expose] public section
noncomputable section
namespace LogRank
open Finset
open scoped Classical

variable {X Y Z W : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n r t : ℕ} {s : ℕ → X → Y → ℝ}

namespace BobProtocol
variable {f : X → Y → Z}

lemma mono (h : BobProtocol f n) (hm : n ≤ m) : BobProtocol f m := by
  induction h generalizing m with
  | leaf v _ => exact .leaf v _
  | alice q F i _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .alice q F m fun b => ih b (by omega)
  | bob q F i _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .bob q F m fun b => ih b (by omega)

lemma map (h : BobProtocol f n) (g : Z → Y → W) :
    BobProtocol (fun x y => g (f x y) y) n := by
  induction h with
  | leaf v _ => exact .leaf (fun y => g (v y) y) _
  | alice q F i _ ih => exact .alice q (fun b x y => g (F b x y) y) i ih
  | bob q F i _ ih => exact .bob q (fun b x y => g (F b x y) y) i ih

lemma precomp {X' Y' : Type} (h : BobProtocol f n) (u : X' → X) (v : Y' → Y) :
    BobProtocol (fun x y => f (u x) (v y)) n := by
  induction h with
  | leaf w _ => exact .leaf (w ∘ v) _
  | alice q F i _ ih => exact .alice (q ∘ u) (fun b x y => F b (u x) (v y)) i ih
  | bob q F i _ ih => exact .bob (q ∘ v) (fun b x y => F b (u x) (v y)) i ih

lemma on (h : BobProtocol f n) (S : Finset X) (T : Finset Y) :
    Ordered.BobOn f S T n := ⟨_,h,fun _ _ _ _ => rfl⟩

lemma pair {g : X → Y → W} (h : BobProtocol f n) (hg : BobProtocol g m) :
    BobProtocol (fun x y => (f x y,g x y)) (m+n) := by
  induction h with
  | leaf v _ => exact (hg.map fun w y => (v y,w)).mono (by omega)
  | alice q F i _ ih =>
    rw [← Nat.add_assoc]
    exact .alice q (fun b x y => (F b x y,g x y)) (m+i) ih
  | bob q F i _ ih =>
    rw [← Nat.add_assoc]
    exact .bob q (fun b x y => (F b x y,g x y)) (m+i) ih

theorem announce {g : X → Y → Bool} (h : BobProtocol g n) : Protocol g (n+1) := by
  induction h with
  | leaf v n => exact .bob v (fun b _ _ => b) n fun b => .leaf b n
  | alice q F n _ ih => exact .alice q F (n+1) ih
  | bob q F n _ ih => exact .bob q F (n+1) ih

end BobProtocol

namespace Ordered
namespace BobOn
variable {f : X → Y → Z}

lemma mono (h : BobOn f S T n) (hm : n ≤ m) : BobOn f S T m := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨_,hg.mono hm,he⟩

lemma restrict (h : BobOn f S T n) (hu : U ⊆ S) (hv : V ⊆ T) :
    BobOn f U V n := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨_,hg,fun x hx y hy => he x (hu hx) y (hv hy)⟩

lemma congr {g : X → Y → Z} (h : BobOn f S T n)
    (he : ∀ x ∈ S, ∀ y ∈ T, f x y = g x y) : BobOn g S T n := by
  obtain ⟨u,hu,hf⟩ := h
  exact ⟨_,hu,fun x hx y hy => (hf x hx y hy).trans (he x hx y hy)⟩

lemma map (h : BobOn f S T n) (g : Z → Y → W) :
    BobOn (fun x y => g (f x y) y) S T n := by
  obtain ⟨u,hu,hf⟩ := h
  refine ⟨_,hu.map g,fun x hx y hy => ?_⟩
  rw [hf x hx y hy]

lemma pair {g : X → Y → W} (h : BobOn f S T n) (hg : BobOn g S T m) :
    BobOn (fun x y => (f x y,g x y)) S T (m+n) := by
  obtain ⟨u,hu,hf⟩ := h
  obtain ⟨v,hv,hg⟩ := hg
  refine ⟨_,hu.pair hv,fun x hx y hy => ?_⟩
  rw [hf x hx y hy,hg x hx y hy]

lemma univ [Fintype X] [Fintype Y] (h : BobOn f Finset.univ Finset.univ n) :
    BobProtocol f n := by
  obtain ⟨g,hg,he⟩ := h
  rwa [show f = g from funext fun x => funext fun y =>
    (he x (mem_univ _) y (mem_univ _)).symm]

end BobOn

lemma Large.mono (h : Large S T U V a) (hm : a ≤ b) : Large S T U V b :=
  le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hm))

lemma Large.trans (h : Large S T U V a) (h' : Large U V A B b) :
    Large S T A B (a+b) := by
  unfold Large
  rw [pow_add,Nat.mul_assoc]
  exact le_trans h (Nat.mul_le_mul_left _ h')

lemma Large.refl (S : Finset X) (T : Finset Y) : Large S T S T 0 := by simp [Large]

lemma Column.restrict {f : X → Y → Z} (h : Column f S T) (hu : U ⊆ S) (hv : V ⊆ T) :
    Column f U V := by
  obtain ⟨g,hg⟩ := h
  exact ⟨g,fun x hx y hy => hg x (hu hx) y (hv hy)⟩

lemma Column.protocol {f : X → Y → Z} (h : Column f S T) (n : ℕ) : BobOn f S T n := by
  obtain ⟨g,hg⟩ := h
  exact ⟨_,.leaf g n,fun x hx y hy => (hg x hx y hy).symm⟩

end Ordered
end LogRank
