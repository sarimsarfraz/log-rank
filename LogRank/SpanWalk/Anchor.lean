module
public import LogRank.SpanWalk.Determinant

/-! Reading a complete tuple relative to any prescribed anchor. -/
@[expose] public section
noncomputable section
namespace LogRank.SpanWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D : ℕ}

variable [AddCommGroup E] {s : ℕ → X → Y → E}

variable {i j u v : ℕ} {w : Test E}


/-- The radius is measured in the original time coordinate. Only its
order matters. No messages communicate a time in the original word. -/
def radius (a : ℕ) (τ : Times l r k) : ℕ :=
  univ.sup fun i => (τ i).val - a + (a - (τ i).val)

omit [AddCommGroup E] in
lemma inside {τ : Times l r k} (h : ∀ σ : Times l r k, radius a σ < radius a τ →
      ∀ x ∈ S, ∀ y ∈ T, ¬passes w s σ x y)
    (hu : l ≤ u) (hv : v ≤ r) (hp : 0 < radius a τ)
    (hsmall : ∀ j, u ≤ j → j ≤ v → j-a+(a-j) < radius a τ) :
    Quiet w s k u v S T := by
  rintro x hx y hy ⟨σ,hh⟩
  let σ' : Times l r k := fun i => ⟨σ i,Icc_subset_Icc hu hv (σ i).property⟩
  refine h σ' ?_ x hx y hy hh
  apply (Finset.sup_lt_iff (show (⊥:ℕ) < radius a τ from hp)).mpr
  intro i _
  exact hsmall (σ i).val (mem_Icc.mp (σ i).property).1 (mem_Icc.mp (σ i).property).2

lemma chain (h : BobOn (delta s i j) S T D) (h' : BobOn (delta s j u) S T c) :
    BobOn (delta s i u) S T (D+c) := by
  refine ((h'.pair h).map (fun z _ => z.1 + z.2)).congr ?_
  intro x _ y _
  exact sub_add_sub_cancel _ _ _

theorem read_tuple {τ : Times l r k} (ha : a ∈ Icc l r) (hr : r ≤ m)
    (hs : VectorSteps s m c) (hlower : Lower w s m k D)
    (h : ∀ σ : Times l r k, radius a σ < radius a τ →
      ∀ x ∈ S, ∀ y ∈ T, ¬passes w s σ x y) :
    BobOn (record s a τ) S T (k*(D+c)) := by
  apply BobOn.collect
  intro i
  let j := (τ i).val
  have h₁ := mem_Icc.mp ha
  have h₂ : l ≤ j ∧ j ≤ r := mem_Icc.mp (τ i).property
  have h₃ : j-a+(a-j) ≤ radius a τ :=
    le_sup (f := fun z => (τ z).val - a + (a - (τ z).val)) (mem_univ i)
  change BobOn (delta s a j) S T (D+c)
  rcases lt_trichotomy a j with he|he|he
  · have hq : Quiet w s k a (j-1) S T :=
      inside h h₁.1 (by omega) (by omega) (by intro z hz hz'; omega)
    have hh := hlower a (j-1) (by omega) (by omega) S T hq
    have hb : BobOn (delta s (j-1) j) S T c := by
      have hu : BobOn (delta s (j-1) (j-1+1)) S T c := (hs (j-1) (by omega)).on S T
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hu
    exact chain hh hb
  · rw [he]
    exact ⟨_,.leaf (fun _ => 0) _,fun _ _ _ _ => (sub_self _).symm⟩
  have hq : Quiet w s k (j+1) a S T :=
    inside h (by omega) h₁.2 (by omega) (by intro z hz hz'; omega)
  have hh := hlower (j+1) a he (by omega) S T hq
  have hb : BobOn (delta s j (j+1)) S T c := (hs j (by omega)).on S T
  exact chain hh.reverse hb.reverse

/-- Uniformly over anchors and over subrectangles, one obtains either a
column-constant answer or a marker centered at the requested time. -/
def Anchors (w : Test E) (s : ℕ → X → Y → E) (m k n : ℕ) : Prop :=
  ∀ l r a, a ∈ Icc l r → r ≤ m → ∀ (S : Finset X) (T : Finset Y), 0 < S.card*T.card →
    ∃ U ⊆ S, ∃ V ⊆ T, Large S T U V n ∧
      (Column (delta s l r) U V ∨ Marker w s k l r a U V)

def anchorCost (k d D c : ℕ) :=
  priorityCost (3*k^2*d) + k*(D+c) + D + 2

variable [Module ℝ E] [Fintype X] [Fintype Y]

theorem higher (hw : PolynomialTest w) (hn : Narrow s m q) (hs : VectorSteps s m c)
    (hd : size q c ≤ d) (hk : 3 ≤ k) (hkd : k ≤ d)
    (hShift : ∀ z a, w k (fun i => z i - a) ↔ w k z) (hlower : Lower w s m k D) :
    Anchors w s m k (anchorCost k d D c) := by
  intro l r a ha hr S T hp
  have hl := (mem_Icc.mp ha).1.trans (mem_Icc.mp ha).2
  have h := ranks hw hn hs hd hk hkd hl hr hShift
  rcases locate h (radius a) hp with ⟨U,hu,V,hv,hg,hq⟩ | ⟨τ,U,hu,V,hv,hg,hb⟩
  · have hh : Quiet w s k l r U V := by
      rintro x hx y hy ⟨σ,hσ⟩
      exact hq x hx y hy σ hσ
    obtain ⟨A,hA,B,hB,hg',hc⟩ := (hlower l r hl hr U V hh).column
    exact ⟨A,hA.trans hu,B,hB.trans hv,(hg.trans hg').mono
      (by unfold anchorCost; omega),Or.inl hc⟩
  have h' := read_tuple ha hr hs hlower hb
  obtain ⟨A,hA,B,hB,hg',hc,he⟩ := h'.extract (fun z _ => w k z)
  have hm : mass U V (passes w s τ) ≤ mass U V (fun x y => w k (record s a τ x y)) :=
    mass_mono (fun x _ y _ hh => (hShift _ (s a x y)).mpr hh)
  have hh : Large S T A B (priorityCost (3*k^2*d) + k*(D+c)) := by
    unfold Large
    rw [pow_add,mul_assoc]
    exact hg.trans (Nat.mul_le_mul_left _ (hm.trans hg'))
  exact ⟨A,hA.trans hu,B,hB.trans hv,hh.mono (by unfold anchorCost; omega),
    Or.inr ⟨ha,τ,hc,he⟩⟩

end LogRank.SpanWalk
