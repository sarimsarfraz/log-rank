module
public import LogRank.Rank

/-! Independent variables multiply the dimensions of function spaces. -/
@[expose] public section
noncomputable section
namespace LogRank.Charts
open Finset Matrix Module
open scoped Classical

variable {X Y : Type}

abbrev Space (X : Type) := Submodule ℂ (X → ℂ)

def outer (u : X → ℂ) (v : Y → ℂ) (z : X × Y) : ℂ := u z.1 * v z.2

variable [Fintype X] [Fintype Y]

def tensor (U : Space X) (V : Space Y) : Space (X × Y) :=
  Submodule.span ℂ (Set.range fun p : Fin (finrank ℂ U) × Fin (finrank ℂ V) =>
    outer (finBasis ℂ U p.1) (finBasis ℂ V p.2))

lemma tensor_dim (U : Space X) (V : Space Y) :
    finrank ℂ (tensor U V) ≤ finrank ℂ U * finrank ℂ V := by
  unfold tensor
  exact (finrank_range_le_card _ (R := ℂ)).trans (by simp)

lemma expansion (U : Space X) {u : X → ℂ} (hu : u ∈ U) :
    ∃ c : Fin (finrank ℂ U) → ℂ, ∀ x, u x = ∑ i, c i * (finBasis ℂ U i).val x := by
  let b := finBasis ℂ U
  refine ⟨b.repr ⟨u,hu⟩,fun x => ?_⟩
  have h := congrArg (fun w : U => w.val x) (b.sum_repr ⟨u,hu⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, b] using h.symm

lemma tensor_mem {U : Space X} {V : Space Y} {u : X → ℂ} {v : Y → ℂ}
    (hu : u ∈ U) (hv : v ∈ V) : outer u v ∈ tensor U V := by
  obtain ⟨c,hc⟩ := expansion U hu
  obtain ⟨d,hd⟩ := expansion V hv
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun p => c p.1 * d p.2,?_⟩
  ext z
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outer, hc z.1, hd z.2,
    Fintype.sum_prod_type, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma rank_le {M : Matrix X X ℝ} {U : Space X}
    (h : ∀ x, (fun y => (M x y:ℂ)) ∈ U) : M.rank ≤ finrank ℂ U := by
  rw [← rank_complexify, rank_eq_finrank_span_row]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact h x

end LogRank.Charts
