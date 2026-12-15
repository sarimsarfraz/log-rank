module
public import LogRank.Fractional.Domain.Cosets

/-!
# Intersections of translated subgroup images

The preimage of one frame inside another, when nonempty, is a single
left coset of a subgroup of the current local group. Splitting into
cosets of that subgroup resolves the intersection on every branch.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional.Frame
open Finset
open scoped Classical

variable {G L H U : Type} [Group G] [Group L] [Group H] [Group U]

def Meets (C : Frame G L) (D : Frame G H) (z : L) : Prop := ∃ w, C.eval z = D.eval w

def Proper (C : Frame G L) (D : Frame G H) : Prop := (∃ z, C.Meets D z) ∧ ¬ C.Inside D

def kernel (C : Frame G L) (D : Frame G H) : Subgroup L :=
  D.map.range.comap ((MulAut.conj (D.b*C.b⁻¹)).toMonoidHom.comp C.map)

lemma kernel_iff (C : Frame G L) (D : Frame G H) (x y : L) :
    x⁻¹*y ∈ C.kernel D ↔ ∃ u, D.map u = D.b * ((C.eval x)⁻¹ * C.eval y) * D.b⁻¹ := by
  rw [kernel,Subgroup.mem_comap,MonoidHom.mem_range]
  apply exists_congr
  intro u
  exact iff_of_eq (congrArg (D.map u = ·) (by
    change (D.b*C.b⁻¹) * C.map (x⁻¹*y) * (D.b*C.b⁻¹)⁻¹ = _
    simp only [eval,map_mul,map_inv]
    group))

variable {C : Frame G L} {D : Frame G H} {E : Frame G U} {w : L}

lemma Meets.iff (hw : C.Meets D w) (z : L) :
    C.Meets D z ↔ w⁻¹*z ∈ C.kernel D := by
  obtain ⟨a,ha⟩ := hw
  rw [kernel_iff,ha]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨a⁻¹*b,?_⟩
    rw [hb]
    simp only [eval,map_mul,map_inv]
    group
  rintro ⟨b,hb⟩
  refine ⟨a*b,?_⟩
  change C.eval z = D.a * D.map (a*b) * D.b
  rw [map_mul,hb]
  unfold eval
  group

lemma Proper.ancestor (hp : E.Proper D) (he : E.Inside C) : C.Proper D := by
  obtain ⟨⟨x,y,hx⟩,hn⟩ := hp
  obtain ⟨z,hz⟩ := he x
  exact ⟨⟨z,y,hz.symm.trans hx⟩,fun hc => hn (he.trans hc)⟩

lemma resolved (C : Frame G L) (D : Frame G H) (g : L) :
    ¬ (C.sub (C.kernel D) g 1).Proper D := by
  rintro ⟨⟨u,w,hu⟩,hn⟩
  rw [eval_sub,mul_one] at hu
  have hh : C.Meets D (g*u.val) := ⟨w,hu⟩
  apply hn
  intro v
  rw [eval_sub,mul_one]
  apply (hh.iff (g*v.val)).mpr
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact (C.kernel D).mul_mem ((C.kernel D).inv_mem u.property) v.property

lemma Meets.labels (hw : C.Meets D w) (x y : L) :
    C.Meets D (x*y) ↔ Cosets.key (C.kernel D) (x⁻¹*w) = Cosets.key (C.kernel D) y := by
  rw [hw.iff,Cosets.key,Cosets.key,QuotientGroup.eq,mul_inv_rev,inv_inv,mul_assoc]

lemma matched_factor (K : Subgroup L) (w x y : L) {q : L ⧸ K}
    (hx : Cosets.key K (x⁻¹*w) = q) (hy : Cosets.key K y = q) :
    x*y = w * ((Cosets.coord K (x⁻¹*w))⁻¹ * Cosets.coord K y : K) := by
  have he := Cosets.reconstruct K (x⁻¹*w)
  have hf := Cosets.reconstruct K y
  rw [hx] at he
  rw [hy] at hf
  have hw' : w = x*q.out*(Cosets.coord K (x⁻¹*w)).val := by
    rw [mul_assoc,he,mul_inv_cancel_left]
  rw [Subgroup.coe_mul,Subgroup.coe_inv]
  calc
    _ = (x*q.out*(Cosets.coord K (x⁻¹*w)).val) *
        ((Cosets.coord K (x⁻¹*w)).val⁻¹ * (Cosets.coord K y).val) := by
      simp [mul_assoc,hf]
    _ = _ := by rw [← hw']

variable [Fintype L]

def cut (C : Frame G L) (D : Frame G H) : Finset L := univ.filter fun z => C.Meets D z

@[simp] lemma mem_cut (C : Frame G L) (D : Frame G H) (z : L) :
    z ∈ C.cut D ↔ C.Meets D z := by simp [cut]

lemma Proper.card (h : C.Proper D) : (C.cut D).card * (C.kernel D).index = Fintype.card L := by
  obtain ⟨w,hw⟩ := h.1
  have he : (C.cut D).card = Fintype.card (C.kernel D) := by
    rw [← card_univ]
    refine card_bij (fun z hz => (⟨w⁻¹*z,(hw.iff _).mp ((C.mem_cut _ _).mp hz)⟩ : C.kernel D))
      (fun _ _ => mem_univ _) ?_ ?_
    · intro x _ y _ he
      exact mul_left_cancel (congrArg Subtype.val he)
    intro k _
    have hm : w*k.val ∈ C.cut D := by
      rw [mem_cut,hw.iff,inv_mul_cancel_left]
      exact k.property
    exact ⟨w*k.val,hm,Subtype.ext (inv_mul_cancel_left _ _)⟩
  rw [he,← Nat.card_eq_fintype_card,Subgroup.card_mul_index,Nat.card_eq_fintype_card]

end LogRank.Fractional.Frame
