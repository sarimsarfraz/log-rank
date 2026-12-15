module
public import LogRank.Interaction.Orbit.Action

/-!
# Logarithmic subgroup size

An explicit injection proves the submodularity inequality. In
particular, the logarithmic cost of adding generators can only
decrease when starting from a larger subgroup.
-/

@[expose] public section
noncomputable section
namespace LogRank.Interaction.Orbit
open Finset Real
open scoped Classical

variable {V Q : Type} [AddCommGroup V] [Fintype V] [Group Q]

def volume (H : AddSubgroup V) : ℝ := log (Nat.card H : ℝ)

theorem card_pos (H : AddSubgroup V) : 0 < (Nat.card H : ℝ) :=
  Nat.cast_pos.mpr Nat.card_pos

omit [Fintype V] in
@[simp] theorem volume_bot : volume (⊥ : AddSubgroup V) = 0 := by
  simp [volume]

theorem volume_nn (H : AddSubgroup V) : 0 ≤ volume H :=
  log_nonneg (Nat.one_le_cast.mpr Nat.card_pos)

theorem volume_mono {H J : AddSubgroup V} (h : H ≤ J) : volume H ≤ volume J :=
  log_le_log (card_pos _) (Nat.cast_le.mpr (AddSubgroup.card_le_of_le h))

omit [Fintype V] in
theorem volume_map (ρ : Q →* AddMonoid.End V) (g : Q) (H : AddSubgroup V) :
    volume (H.map (ρ g)) = volume H := by
  rw [volume,volume,AddSubgroup.card_map_of_injective (act_injective ρ g)]

theorem volume_sup {H J I : AddSubgroup V} (h : I ≤ H) (k : I ≤ J) :
    volume (H ⊔ J) + volume I ≤ volume H + volume J := by
  have ex (x : ↥(H ⊔ J)) : ∃ a : H, ∃ b : J, (a:V) + (b:V) = (x:V) := by
    obtain ⟨a,ha,b,hb,e⟩ := AddSubgroup.mem_sup.mp x.property
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,e⟩
  choose a b he using ex
  let f : ↥(H ⊔ J) × I → H × J := fun t =>
    (⟨(a t.1 : V) + t.2,H.add_mem (a _).property (h t.2.property)⟩,
     ⟨(b t.1 : V) - t.2,J.sub_mem (b _).property (k t.2.property)⟩)
  have hf : Function.Injective f := by
    have val (x : ↥(H ⊔ J)) (y : I) :
        ((f (x,y)).1:V) + ((f (x,y)).2:V) = (x:V) := by
      dsimp [f]
      rw [← he x]
      abel
    rintro ⟨x,y⟩ ⟨x',y'⟩ hh
    have hxx : x = x' := Subtype.ext (by rw [← val x y,hh,val])
    subst x'
    have ha := congrArg (fun z : H × J => (z.1:V)) hh
    dsimp only [f] at ha
    exact Prod.ext rfl (Subtype.ext (add_left_cancel ha))
  have hc := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod,Nat.card_prod] at hc
  unfold volume
  rw [← log_mul (card_pos _).ne' (card_pos _).ne',
    ← log_mul (card_pos _).ne' (card_pos _).ne']
  exact log_le_log (mul_pos (card_pos _) (card_pos _)) (by exact_mod_cast hc)

theorem volume_subadd (H J : AddSubgroup V) : volume (H ⊔ J) ≤ volume H + volume J := by
  simpa only [volume_bot,add_zero] using
    volume_sup (H := H) (J := J) (I := ⊥) bot_le bot_le

theorem volume_step {I J : AddSubgroup V} (hi : I ≤ J) (H : AddSubgroup V) :
    volume (J ⊔ H) - volume (I ⊔ H) ≤ volume J - volume I := by
  have hu := volume_sup hi (show I ≤ I ⊔ H from le_sup_left)
  rw [← sup_assoc,sup_eq_left.mpr hi] at hu
  linarith only [hu]

theorem volume_generated (s : Finset V) {R : ℝ}
    (ho : ∀ x ∈ s, (addOrderOf x : ℝ) ≤ R) :
    volume (AddSubgroup.closure (s : Set V)) ≤ s.card * log R := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [coe_insert,← Set.singleton_union,AddSubgroup.closure_union,
      ← AddSubgroup.zmultiples_eq_closure,card_insert_of_notMem ha]
    have hz : volume (AddSubgroup.zmultiples a) ≤ log R := by
      unfold volume
      rw [Nat.card_eq_fintype_card,Fintype.card_zmultiples]
      exact log_le_log (Nat.cast_pos.mpr (addOrderOf_pos _)) (ho a (mem_insert_self _ _))
    push_cast
    exact (volume_subadd _ _).trans ((add_le_add hz (ih fun x hx =>
      ho x (mem_insert_of_mem hx))).trans_eq (by ring))

theorem order_sub (x y : V) : addOrderOf (x-y) ≤ addOrderOf x * addOrderOf y := by
  refine Nat.le_of_dvd (Nat.mul_pos (addOrderOf_pos _) (addOrderOf_pos _))
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ?_)
  rw [nsmul_sub,mul_smul _ _ y,addOrderOf_nsmul_eq_zero,smul_zero,sub_zero]
  rw [mul_comm,mul_smul,addOrderOf_nsmul_eq_zero,smul_zero]

end LogRank.Interaction.Orbit
