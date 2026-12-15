module
public import LogRank.LocalRecord.Comparison
public import LogRank.MarkedRows.Record

/-!
# Sampling the unobserved inputs

Conditioning on a graph of the selected positions in the first row
leaves the sum on the complementary positions at its ordinary walk law.
-/
@[expose] public section
noncomputable section
namespace LogRank.LocalRecord
open Entropy Entropy.Law Finset Real Heat
open Stretched (prob_or prob_mono_on prob_push prob_union_le absorb_exp)
open scoped Classical
open MonoidRows
open MarkedRows (graph)
variable {M I : Type} [Fintype M] [AddCommMonoid M] [Fintype I] [DecidableEq I]
    (μ : Law M) (S : Finset I)

abbrev Sample (I M : Type) := (I → M) × (I → M)

def seen (t : Sample I M) := graph S t.1
def outside (X : I → M) : M := ∑ i ∈ Sᶜ, X i
def remaining (t : Sample I M) := outside S t.1

omit [Fintype M] in
theorem split_sum (X : I → M) :
    (∑ i ∈ S, X i) + outside S X = ∑ i, X i := sum_add_sum_compl _ _

theorem E_split (f : Finset (I × M) → M → ℝ) :
    (μ.samples I).E (fun x => f (graph S x) (outside S x)) =
      (μ.samples I).E (fun x => (MonoidHeat.walk μ (Sᶜ.card)).E (f (graph S x))) := by
  let U := {i // i ∈ S}
  let V := {i // i ∉ S}
  let e : (I → M) ≃ (U → M) × (V → M) :=
    Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => M)
  let Q := μ.samples U
  let R := μ.samples V
  let g (x : U → M) := graph S (fun i => if h : i ∈ S then x ⟨i,h⟩ else 0)
  have hg (x : I → M) : g (e x).1 = graph S x := by
    apply MarkedRows.graph_eq
    intro i hi
    simp only [dite_eq_left hi]
    rfl
  have hs (x : I → M) : ∑ i, (e x).2 i = outside S x := by
    rw [outside, sum_subtype Sᶜ (p := fun i => i ∉ S) (by simp)]
    rfl
  have hr (x : I → M) : μ.samples I x = (Q.pair R) (e x) := by
    simp only [Q,R,pair_apply,samples_apply]
    symm
    convert! Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => μ (x i)) using 3
    ext; simp [U]
  have hm (F : Finset (I × M) → M → ℝ) :
      (μ.samples I).E (fun x => F (graph S x) (outside S x)) =
      Q.E (fun x => R.E fun y => F (g x) (∑ i, y i)) := by
    rw [← E_pair Q R (fun z => F (g z.1) (∑ i, z.2 i))]
    exact Fintype.sum_equiv e _ _ fun x => by simp only [hr,hg,hs]
  have hv : Fintype.card V = Sᶜ.card := by
    simp [V,Fintype.card_subtype,filter_not]; rfl
  rw [hm,hm (fun z _ => (MonoidHeat.walk μ (Sᶜ.card)).E (f z))]
  refine Q.E_congr fun x _ => ?_
  rw [E_const,MonoidHeat.E_samples_sum,hv]

theorem outside_law {t : Sample I M} (ht : 0 < draw μ I t) :
    (posterior (draw μ I) (seen S) t).push (remaining S) =
    MonoidHeat.walk μ Sᶜ.card := by
  ext a
  refine posterior_unique _ _ _ (fun _ => MonoidHeat.walk μ Sᶜ.card)
    (fun _ _ _ => rfl) ?_ ht a
  intro f
  unfold seen remaining
  rw [E_left μ (fun x => f (graph S x) (outside S x)),E_split]
  exact (E_left μ (fun x => (MonoidHeat.walk μ Sᶜ.card).E (f (graph S x)))).symm

theorem E_outside (f : Sample I M → M → ℝ) :
    (copies (draw μ I) (seen S)).E (fun z => f z.1 (remaining S z.2)) =
      (draw μ I).E (fun t => (MonoidHeat.walk μ Sᶜ.card).E (f t)) := by
  rw [copies,E_joint]
  refine (draw μ I).E_congr fun t ht => ?_
  rw [← outside_law μ S ht,E_push]

end LogRank.LocalRecord
