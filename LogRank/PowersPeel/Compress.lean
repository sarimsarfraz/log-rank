module
public import LogRank.PowersPeel.Spec

/-!
# Removing duplicate rows and columns

A row is determined by its Boolean values on a column basis even if
one of the two numerical encodings is zero. We keep representatives
as actual row and column subsets, so the rank hypotheses on all
submatrices continue to apply.
-/
@[expose] public section
noncomputable section
namespace LogRank.PowersPeel
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {g : Bool → ℝ} {f : X → Y → Bool}
variable {S U : Finset X} {T W : Finset Y} {n : ℕ}

lemma rk_mono (hs : U ⊆ S) (ht : W ⊆ T) : rk g f U W ≤ rk g f S T :=
  rankOn_mono _ hs ht

lemma rk_flip (g : Bool → ℝ) (f : X → Y → Bool) (S : Finset X) (T : Finset Y) :
    rk g (fun y x => f x y) T S = rk g f S T :=
  rankOn_transpose (Matrix.of fun x y => g (f x y)) _ _

lemma codes (hg : Function.Injective g) (f : X → Y → Bool) (S : Finset X) (T : Finset Y) :
    ∃ q : X → Fin (2 ^ rk g f S T),
      ∀ x ∈ S, ∀ x' ∈ S, q x = q x' → ∀ y ∈ T, f x y = f x' y := by
  let M := Matrix.of fun x y => g (f x y)
  obtain ⟨J,_,hc,hs⟩ := basis_exists Mᵀ T S
  rw [rankOn_transpose] at hc
  have he : Fintype.card (J → Bool) = 2 ^ rk g f S T := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,hc]
    rfl
  let e := Fintype.equivFinOfCardEq he
  refine ⟨fun x => e (fun j => f x j.val),fun x hx x' hx' h y hy => ?_⟩
  have hq := e.injective h
  obtain ⟨c,hc'⟩ := hs y hy
  apply hg
  change Mᵀ y x = Mᵀ y x'
  rw [hc' x hx,hc' x' hx']
  exact sum_congr rfl fun j hj => congrArg (fun b => c j * g b) (congrFun hq ⟨j,hj⟩)

lemma direct_rows (hf : ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T, f x y = f x' y) :
    On f S T 1 := by
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    exact ⟨_,Protocol.bob (f x) (fun b _ _ => b) 0 (fun b => .leaf b 0),hf _ hx⟩
  exact ⟨_,Protocol.leaf false 1,fun x hx => (hn ⟨x,hx⟩).elim⟩

theorem direct : Direct := by
  intro X Y g hg f S T
  obtain ⟨q,hq⟩ := codes hg f S T
  have ht : 1 + Nat.clog 2 (Fintype.card (Fin (2^rk g f S T))) ≤ rk g f S T + 1 := by
    rw [Fintype.card_fin,add_comm]
    exact Nat.add_le_add_right (Nat.clog_le_of_le_pow le_rfl) _
  refine On.mono (On.alice q (fun i => direct_rows ?_)) ht
  intro x hx x' hx'
  obtain ⟨hx,hxq⟩ := mem_filter.mp hx
  obtain ⟨hx',hxq'⟩ := mem_filter.mp hx'
  exact hq _ hx _ hx' (hxq.trans hxq'.symm)

lemma compress_rows (hg : Function.Injective g) (f : X → Y → Bool) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, U.card ≤ 2 ^ rk g f S T ∧ ∃ u : X → X,
      (∀ x ∈ S, u x ∈ U) ∧ ∀ x ∈ S, ∀ y ∈ T, f (u x) y = f x y := by
  obtain ⟨q,hq⟩ := codes hg f S T
  let I := S.image q
  have hex (i : I) : ∃ x ∈ S, q x = i.val := mem_image.mp i.property
  choose p hp he using hex
  let U := univ.image p
  let u (x : X) := if h : x ∈ S then p ⟨q x,mem_image_of_mem q h⟩ else x
  have hv (x : X) (hx : x ∈ S) : u x = p ⟨q x,mem_image_of_mem q hx⟩ := by simp [u,hx]
  refine ⟨U,?_,?_,u,fun x hx => ?_,fun x hx => ?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hp i
  · refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_coe]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · rw [hv x hx]
    exact mem_image_of_mem p (mem_univ _)
  rw [hv x hx]
  exact hq _ (hp _) _ hx (he _)

lemma compress (hg : Function.Injective g) (f : X → Y → Bool) (S : Finset X) (T : Finset Y) :
    ∃ U ⊆ S, ∃ W ⊆ T, U.card ≤ 2 ^ rk g f S T ∧ W.card ≤ 2 ^ rk g f S T ∧
      ∀ n, On f U W n → On f S T n := by
  obtain ⟨U,hu,hc,u,hu',he⟩ := compress_rows hg f S T
  obtain ⟨W,hw,hd,v,hw',hf⟩ := compress_rows hg (fun y x => f x y) T S
  rw [rk_flip] at hd
  refine ⟨U,hu,W,hw,hc,hd,fun n h => ?_⟩
  obtain ⟨F,hp,hF⟩ := h
  exact ⟨_,hp.precomp u v,fun x hx y hy =>
    (hF _ (hu' x hx) _ (hw' y hy)).trans
      ((hf _ hy _ (hu (hu' _ hx))).trans (he _ hx _ hy))⟩

end LogRank.PowersPeel
