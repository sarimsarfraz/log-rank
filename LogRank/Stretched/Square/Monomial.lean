module
public import LogRank.Stretched.Square.Model
public import LogRank.Stretched.Square.Fibers

/-!
# Expansion in ordered pairs

Many letters can have the same monomial. Grouping ordered pairs of
letters by the ordered pair of their monomials gives exactly the
coefficient sums for the polynomial square.
-/

@[expose] public section
noncomputable section
namespace LogRank.Stretched.Square
open Heat Entropy Entropy.Law Finset
open scoped Classical

variable {G I : Type} [Fintype G] [Fintype I] [DecidableEq I]

def pair (M : G → Finset I) (p : G × G) := (M p.1, M p.2)

def active (S : Finset (Finset I)) (M : G → Finset I) : Finset (G × G) :=
  univ.filter fun p => pair M p ∈ S ×ˢ S

lemma expand (S : Finset (Finset I)) (M : G → Finset I) (u : G → ℂ) :
    squareMass S (coeff univ M u) =
      mass (active S M) (fun p => Inventory.code (pair M p)) (fun p => u p.1 * u p.2) := by
  refine sum_congr rfl fun z _ => congrArg norm ?_
  have hm : ∀ p ∈ (active S M).filter (fun p => Inventory.code (pair M p) = z),
      pair M p ∈ (S ×ˢ S).filter (fun e => Inventory.code e = z) :=
    fun _ hp => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩
  simp only [coeff]
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun t ht => ?_
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [mem_product, mem_filter, mem_univ, true_and, active]
  constructor
  · intro hp
    have he : pair M p = t := Prod.ext hp.1 hp.2
    rw [he]
    exact ⟨⟨mem_product.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩, rfl⟩
  exact fun hp => ⟨congrArg Prod.fst hp.2, congrArg Prod.snd hp.2⟩

variable [AddCommGroup G]

def single (η : Law G) (σ χ : G → ℂ) (n : ℕ) (q a : G) : ℂ :=
  (Rows.p η n q a : ℂ) * σ a * χ a

def independent (η : Law G) (σ χ : G → ℂ) (n : ℕ) (q : G) (p : G × G) : ℂ :=
  single η σ χ n q p.1 * single η σ χ n q p.2

lemma square_eq (η : Law G) (σ χ : G → ℂ) (D : ℕ) (K : ℝ) (x : I → G) :
    squareMass (sets I D) (poly η K σ χ x) =
      mass (active (sets I D) (Rows.J η K x))
        (fun p => Inventory.code (pair (Rows.J η K x) p))
        (independent η σ χ (Fintype.card I) (∑ i, x i)) :=
  expand (sets I D) (Rows.J η K x) (single η σ χ (Fintype.card I) (∑ i, x i))

end LogRank.Stretched.Square
