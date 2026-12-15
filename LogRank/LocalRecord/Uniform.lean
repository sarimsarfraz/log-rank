module
public import LogRank.LocalRecord.Estimate

/-!
# A single representative for each record

Choose the representative using one output position. Permutation
invariance gives the same guarantee at every other position.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows MonoidTest GroupEntropy CharacterMonoid CharacterMonoid.Key
open MarkedRows (graph record listed GoodBook marks_of_le)
open MarkedPoly (LocalData)
open scoped ComplexConjugate InnerProductSpace Matrix

variable {G A I : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  [Fintype I] [DecidableEq I] {μ : Law (Key P)} {K L : ℝ} {d D : ℕ}
  {u : Key P → G → ℂ} {book : Finset (I × Key P) → Finset (Key P)}

omit [Fintype A] [Group G] [Fintype G] in
theorem rest_change {M : Type} [AddCommMonoid M] (y : I → M) (e : Equiv.Perm I) (j : I) :
    rest (y ∘ e) j = rest y (e j) := by
  have h (i : I) : univ.erase i = univ.filter (fun k => k ≠ i) := by ext; simp
  rw [rest,rest,h,h,sum_filter,sum_filter,← Equiv.sum_comp e
    (fun i => if i ≠ e j then y i else 0)]
  simp

theorem rotate (μ : Law (Key P)) (P₀ : (I → Key P) → Key P → Key P → Prop) (j k : I) :
    (draw μ I).prob (fun t => P₀ t.1 (t.2 j) (rest t.2 j)) =
      (draw μ I).prob (fun t => P₀ t.1 (t.2 k) (rest t.2 k)) := by
  let e := Equiv.swap j k
  rw [prob_E,prob_E,← E_perm μ e
    (fun t => if P₀ t.1 (t.2 j) (rest t.2 j) then 1 else 0)]
  refine (draw μ I).E_congr fun t _ => ?_
  simp [rest_change,e]

theorem localize (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hp : Stretched.small μ K d) (hb : MonoidHeat.WeakBound μ K d)
    (hdec : Decoder μ K) (hg : RareBad μ K (fun a => a ≠ bad))
    (hu : ∀ a, Coeff (charVal a) (u a)) (hc : GoodBook μ K L D book) :
    ∃ ready localData, MarkedPoly.Localization μ u K D book ready localData := by
  obtain ⟨j⟩ : Nonempty I := Fintype.card_pos_iff.mp ((by decide : 0 < 2).trans_le h.n_two)
  obtain ⟨f,hf⟩ := select (draw μ I) (code μ K j D)
    (fun x y => ¬ correct μ K j u D book x y)
  let ready r := accept μ K j u D book (f r) ∧ r = code μ K j D (f r)
  let localData r := data μ K j (f r)
  refine ⟨ready,localData,?_,?_⟩
  · intro r hr
    obtain ⟨ha,he⟩ := hr
    have hx : r.1 = (f r).2 j := congrArg Prod.fst he
    exact ⟨he.symm ▸ ha.1, hx.symm ▸ ha.2.1, by rw [hx]; exact ha.2.2⟩
  intro k
  let P₀ (X : I → Key P) (a w : Key P) : Prop :=
    let r := (a,MarkedRows.marks D (J μ K X a) X)
    ¬ (ready r ∧ ∀ g ω, (localData r).test (u a) g ω =
      test P (row X) (J μ K X a) ω (MonoidTest.shift g (u a) * charVal w))
  refine (rotate μ P₀ k j).le.trans ?_
  refine (prob_mono_on _ ?_).trans (hf.trans (success h j hp hb hdec hg hu hc))
  intro x _ hn h'
  exact hn ⟨⟨h'.1,h'.2.1⟩,h'.2.2⟩

end LogRank.LocalRecord
