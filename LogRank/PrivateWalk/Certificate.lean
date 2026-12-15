module
public import LogRank.PrivateWalk.Marker
public import LogRank.Trace

/-! Certification by two witnesses chosen on successively smaller row sets. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered SpanWalk
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


variable [AddCommGroup E] {s : ℕ → X → Y → E} {w : Test E} {y : Y}
  {V' : Submodule ℝ (X → ℝ)}

/-- The second successful tuple is selected on the support of the first
one. This makes the product nonzero on some row. A public trace that
fixes the first relative tuple lies entirely in that support. -/
theorem certify (books : ∀ A : Finset X, Book A n)
    (hb : ∀ A, Offers (books A) w s m k)
    (hp : CoversPairs w s m k V')
    (hshift : ∀ z a, w k (fun i => z i - a) ↔ w k z)
    (halign : Alignment w s m b) (hk : 2 ≤ k) (hkb : k ≤ b)
    (hA : A.Nonempty) (hl : l ≤ r) (hr : r ≤ m)
    (hq : Quiet w s (k+1) l r A {y}) :
    ∃ v ∈ V', (∃ x ∈ A, v x ≠ 0) ∧
      ∀ x ∈ A, v x ≠ 0 → ∃ U ∈ ((books A).chain books).sets, x ∈ U ∧
        ∀ z ∈ U, delta s l r z y = delta s l r x y := by
  by_cases he : ∃ x ∈ A, Event w s k l r x y
  · obtain ⟨τ,ht,x,hx,htx⟩ := minimal_tuple l he
    let B := A.filter fun z => passes w s τ z y
    have hb' : ∃ x ∈ B, Event w s k l r x y :=
      ⟨x,mem_filter.mpr ⟨hx,htx⟩,τ,htx⟩
    obtain ⟨σ,hs,u,hu,hsu⟩ := minimal_tuple r hb'
    obtain ⟨v,hv,hvs⟩ := hp.2 l r hr y τ σ
    refine ⟨v,hv,⟨u,(mem_filter.mp hu).1,(hvs u).mpr ⟨(mem_filter.mp hu).2,hsu⟩⟩,?_⟩
    intro z hz hvz
    obtain ⟨hτ,hσ⟩ := (hvs z).mp hvz
    obtain ⟨C,hC,hzC,hleft,hsub⟩ :=
      (hb A).marker hshift (mem_Icc.mpr ⟨le_rfl,hl⟩) hr ht hz hτ
    have hCA : C ⊆ A := (books A).sub C hC
    have hCB : C ⊆ B := fun j hj => mem_filter.mpr ⟨hCA hj,hsub j hj⟩
    obtain ⟨U,hU,hzU,hright,_⟩ :=
      (hb C).marker hshift (mem_Icc.mpr ⟨hl,le_rfl⟩) hr (hs.restrict hCB) hzC hσ
    have hUC := (books C).sub _ hU
    obtain ⟨f,hf⟩ := halign k hk hkb l r hl hr U {y}
      (hq.restrict (hUC.trans hCA) Subset.rfl) l r (hleft.restrict hUC Subset.rfl) hright
    refine ⟨U,mem_biUnion.mpr ⟨C,hC,hU⟩,hzU,?_⟩
    intro j hj
    exact (hf j hj y (mem_singleton_self _)).trans (hf z hzU y (mem_singleton_self _)).symm
  have hh : Quiet w s k l r A {y} := by
    intro x hx j hj h
    rw [mem_singleton.mp hj] at h
    exact he ⟨x,hx,h⟩
  obtain ⟨x,hx⟩ := hA
  refine ⟨_,hp.1,⟨x,hx,one_ne_zero⟩,?_⟩
  intro z hz _
  obtain ⟨U,hU,hzU,hf⟩ := (hb A).2.1 l r hl hr y hh z hz
  exact ⟨U,mem_biUnion.mpr ⟨U,hU,(hb U).1⟩,hzU,hf⟩

variable [Fintype Y]

theorem traces (hs : PrivateSteps s m c) (hlow : PrivateWalk.Lower w s m k D)
    (hp : CoversPairs w s m k V')
    (hshift : ∀ z a, w k (fun i => z i - a) ↔ w k z)
    (halign : Alignment w s m b) (hk : 2 ≤ k) (hkb : k ≤ b)
    (L : E → ℝ) (ha : A ⊆ S) (hA : A.Nonempty) :
    Trace.Dictionary (fun x j => L (answer s m x j)) A (eligible w s m (k+1) S)
      V' (traceCost c k D + traceCost c k D) := by
  choose books hb using offer hs hlow (by omega : 1 ≤ k)
  let F := (books A).chain books
  refine ⟨F.sets,F.count,F.sub,?_⟩
  rintro ⟨y,i,j⟩ h
  obtain ⟨hle,hq⟩ := (mem_filter.mp h).2
  have hij : i.val ≤ j.val := hle
  have hj : j.val ≤ m := Nat.le_of_lt_succ j.isLt
  obtain ⟨v,hv,hp',hf⟩ := certify books hb hp hshift halign hk hkb hA hij hj
    (hq.restrict ha Subset.rfl)
  refine ⟨v,hv,hp',?_⟩
  intro x hx he
  obtain ⟨U,hU,hu,hh⟩ := hf x hx he
  exact ⟨U,hU,hu,L (delta s i j x y),fun z hz => congrArg L (hh z hz)⟩

variable [Module ℝ E] [Fintype X]

def nextCost (d k c D : ℕ) :=
  (d+1)*(spaceCost k d+(traceCost c k D+traceCost c k D))

theorem step (hw : Rules w s m b) (hp : PolynomialTest w)
    (hs : PrivateSteps s m c) (hk : 2 ≤ k) (hkb : k ≤ b)
    (hc : c ≤ d) (hkd : k ≤ d) (hlow : PrivateWalk.Lower w s m k D) :
    PrivateWalk.Lower w s m (k+1) (nextCost d k c D) := by
  obtain ⟨V,hV,hpair⟩ := witness_space hp hw.pair (hw.shift k) hs hk hkd hc
  obtain ⟨L,g,hg⟩ := decode (answer s m)
  have hh := ((hs.factors L).relax (Nat.pow_le_pow_right (by decide) hc)).rank_le
  intro S
  have ht := Trace.explicit hh hV (S := S)
    (fun _ ha hn => traces hs hlow hpair (hw.shift k) hw.align hk hkb L ha hn)
  exact (ht.map (fun z _ => g z)).congr fun x _ j _ => hg x j

end LogRank.PrivateWalk
