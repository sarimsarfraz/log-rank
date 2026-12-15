module
public import LogRank.LocalRecord.Extension

/-!
# Usable completions of a record

A completion supplies a test on the marked slots. Validity can be
checked for the completed sample, without any chosen representative.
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

variable (μ K) (j : I)

def positions (x : Sample I (Key P)) := J μ K x.1 (x.2 j)

def data (x : Sample I (Key P)) : LocalData P I where
  X := x.1
  w := rest x.2 j
  J := positions μ K j x

def code (D : ℕ) (x : Sample I (Key P)) := record μ K D x j

def accept (u : Key P → G → ℂ) (D : ℕ) (book : Finset (I × Key P) → Finset (Key P))
    (x : Sample I (Key P)) : Prop :=
  listed book (code μ K j D x) ∧ 0 < μ (x.2 j) ∧
    (data μ K j x).Valid D (x.2 j) (u (x.2 j))

variable {μ K j} {x y : Sample I (Key P)}

theorem accept_seen (h : accept μ K j u D book x) :
    (code μ K j D x).2 = seen (positions μ K j x) x :=
  marks_of_le h.2.2.degree x.1

theorem accept_same (hx : accept μ K j u D book x) (hy : accept μ K j u D book y)
    (he : code μ K j D x = code μ K j D y) :
    x.2 j = y.2 j ∧ positions μ K j x = positions μ K j y ∧
      ∀ i ∈ positions μ K j x, x.1 i = y.1 i := by
  have ht := congrArg Prod.snd he
  rw [accept_seen hx,accept_seen hy] at ht
  exact ⟨congrArg Prod.fst he,MarkedRows.of_graph_eq ht⟩

theorem accept_of_usable {dec : Key P → Key P → Key P} (hx : 0 < draw μ I x)
    (hu : ∀ a, Coeff (charVal a) (u a))
    (hs : Usable μ K (fun a => a ≠ bad) dec j x)
    (hd : (positions μ K j x).card ≤ D) (hl : listed book (code μ K j D x)) :
    accept μ K j u D book x := by
  have hy : 0 < μ.samples I x.2 := by
    rw [← (coupling μ I).right]
    exact hx.trans_le ((draw μ I).le_push Prod.snd x)
  have he := (coupling μ I).same x hx
  refine ⟨hl,tensor_pos (fun _ : I => μ) hy j,hs.1,hd,(add_rest x.2 j).trans he.symm,?_⟩
  intro g
  have hw := usable_support (fun _ h => h) he hs ((hu _).shift g)
  rw [hs.2.1] at hw
  exact hw

variable (j)

theorem accept_often (h : MarkedRows.Scale d D (Fintype.card I) K L)
    (hp : Stretched.small μ K d) (hb : MonoidHeat.WeakBound μ K d)
    (hdec : Decoder μ K) (hg : RareBad μ K (fun a => a ≠ bad))
    (hu : ∀ a, Coeff (charVal a) (u a)) (hc : GoodBook μ K L D book) :
    (draw μ I).prob (fun x => ¬ accept μ K j u D book x) ≤ exp (-L/5) := by
  obtain ⟨dec,hd⟩ := MarkedRows.exists_usable h hdec hg
  have hu' := hd j
  have hh := MarkedRows.few_J h hp hb j
  have h₁ : K^(-(5:ℝ)) ≤ exp (-L/4) := by
    rw [rpow_def_of_pos h.Kpos,exp_le_exp]
    linarith only [h.KL,h.L1]
  have h₂ : exp (-L/3) ≤ exp (-L/4) := exp_le_exp.mpr (by linarith only [h.L1])
  have h₃ : 3 * exp (-L/4) ≤ exp (-L/5) := absorb_exp (by linarith only [h.L1])
  refine (prob_mono_on _ ?_).trans ((prob_or _ _ _).trans ((add_le_add hu'
    ((prob_or _ _ _).trans (add_le_add hh (hc.miss j)))).trans ?_))
  · intro x hx hn
    by_contra! hs
    exact hn (accept_of_usable hx hu hs.1 hs.2.1 hs.2.2)
  linarith only [h₁,h₂,h₃]

end LogRank.LocalRecord
