module
public import LogRank.Park.Projection

/-! The exact additive cost of a tower of quotient maps. -/
@[expose] public section
noncomputable section
namespace LogRank.Park
open Entropy Entropy.Law Finset Real
open scoped Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

variable (U V : AddSubgroup G)

lemma card_pre (W : AddSubgroup (G ⧸ U)) :
    Nat.card (pre U W) = Nat.card U * Nat.card W := by
  apply Nat.mul_left_cancel (show 0 < W.index from AddSubgroup.index_pos)
  have he : (pre U W).index = W.index :=
    W.index_comap_of_surjective (QuotientAddGroup.mk'_surjective U)
  have hh := (pre U W).index_mul_card
  rw [he] at hh
  rw [hh,mul_left_comm,W.index_mul_card,Nat.mul_comm]
  exact U.card_eq_card_quotient_mul_card_addSubgroup

lemma size_pre (W : AddSubgroup (G ⧸ U)) :
    size (pre U W) = size U + size W := by
  unfold size
  have : 0 < Nat.card U := Nat.card_pos
  have : 0 < Nat.card W := Nat.card_pos
  rw [card_pre,Nat.cast_mul,log_mul (by positivity) (by positivity)]

lemma size_sup : size (U ⊔ V) ≤ size U + size V := by
  let f : U × V → ↥(U ⊔ V : AddSubgroup G) := fun x =>
    ⟨x.1 + x.2,AddSubgroup.mem_sup.mpr ⟨_,x.1.property,_,x.2.property,rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨y,hy,z,hz,h⟩ := AddSubgroup.mem_sup.mp hx
    exact ⟨(⟨y,hy⟩,⟨z,hz⟩),Subtype.ext h⟩
  have hcard := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_prod] at hcard
  have : 0 < Nat.card U := Nat.card_pos
  have : 0 < Nat.card V := Nat.card_pos
  have hp : 0 < Nat.card ↥(U ⊔ V : AddSubgroup G) := Nat.card_pos
  rw [size,size,size,← log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact log_le_log (by positivity) (by exact_mod_cast hcard)

end LogRank.Park
