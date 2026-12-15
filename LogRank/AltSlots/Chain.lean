module

public import LogRank.AltSlots.Quotient
public import LogRank.Chief.Factor

/-!
# Descent through protected factors
-/

@[expose] public section
noncomputable section
namespace LogRank.AltSlots
open GroupEntropy Interaction.Clifford Finset Module
open scoped Classical Matrix InnerProductSpace ComplexConjugate

variable {G H S : Type} [Group G] [Group H] [Group S] {B B' : ℝ}
  (R : Chief.Series G B) (e : H →* G) (f : S →* H)

/-- The upper group can be a subgroup of a subgroup. Use its map into
the ambient group to work directly with the ambient normal series. -/
lemma lift_subgroup (he : Function.Injective e) {N : Subgroup G} (hn : N ≤ e.range) :
    ∃ u : N →* H, ∀ n, e (u n) = n.val := by
  choose u hu using fun n : N => (show ∃ h, e h = n.val from hn n.property)
  exact ⟨{ toFun := u
           map_one' := he (by rw [hu,map_one]; rfl)
           map_mul' := fun x y => he (by rw [hu,map_mul,hu,hu]; rfl) },hu⟩

variable [Finite H] {j : ℕ} (L : Subgroup H) [L.Normal]

/-- Descend one factor. At small factors the induced image is too small.
At protected factors use triviality of the induced inner action. -/
theorem protected_step (he : Function.Injective e) (hn : R.N j ≤ e.range)
    (hp : R.Protected j B') (ha : Avoids S B') {i : ℕ} (hi : i < j)
    (hk : ∀ s, e (f s) ∈ R.K i)
    (hs : ∀ s, f s ∈ (R.N (i+1)).comap e ⊔ L) :
    ∀ s, f s ∈ (R.N i).comap e ⊔ L := by
  let C := (R.N i).comap e ⊔ L
  let q := QuotientGroup.mk' C
  obtain ⟨u,hu⟩ := lift_subgroup e he ((R.monotone hi).trans hn)
  have hker : (R.p i).ker ≤ (q.comp u).ker := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (u x)).mpr
    apply (le_sup_left : (R.N i).comap e ≤ C)
    rw [Subgroup.mem_comap,hu]
    exact (R.ker i x).mp hx
  obtain ⟨v,hv⟩ := factor_through (R.p i) (R.surjective i) (q.comp u) hker
  have hr (s : S) : q (f s) ∈ v.range := by
    obtain ⟨x,hx,z,hz,hxz⟩ := Subgroup.mem_sup_of_normal_right.mp (hs s)
    let y : R.N (i+1) := ⟨e x,hx⟩
    have hy : u y = x := he (hu y)
    have hl : q z = 1 := (QuotientGroup.eq_one_iff z).mpr ((le_sup_right : L ≤ C) hz)
    refine ⟨R.p i y,?_⟩
    rw [hv,MonoidHom.comp_apply,hy,← hxz,map_mul,hl,mul_one]
  intro s
  apply (QuotientGroup.eq_one_iff (N := C) (f s)).mp
  change q (f s) = 1
  rcases hp i hi with hsmall|hw
  · have hsmall' := hsmall.of_surjective v.rangeRestrict v.rangeRestrict_surjective
    exact congrArg Subtype.val (ha _ hsmall' ((q.comp f).codRestrict v.range hr) s)
  obtain ⟨x,hx⟩ := hr s
  rw [← hx]
  apply MonoidHom.mem_ker.mp
  apply hw _ (hk s) v.ker x
  intro y
  obtain ⟨t,rfl⟩ := R.surjective i y
  let z : R.N (i+1) := ⟨e (f s) * t * (e (f s))⁻¹,(R.normal _).conj_mem _ t.property _⟩
  have hz : u z = f s * u t * (f s)⁻¹ := by
    apply he
    rw [hu,map_mul,map_mul,map_inv,hu]
  rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one,
    (R.factor i).action_apply]
  change v (R.p i z) = v (x * R.p i t * x⁻¹)
  rw [hv,map_mul,map_mul,map_inv,hx,hv,MonoidHom.comp_apply,MonoidHom.comp_apply,
    hz,map_mul,map_mul,map_inv]

/-- An image lying in the last subgroup modulo L lies in L. -/
theorem protected_chain (he : Function.Injective e) (hn : R.N j ≤ e.range)
    (hp : R.Protected j B') (ha : Avoids S B')
    (hk : ∀ i < j, ∀ s, e (f s) ∈ R.K i)
    (hb : Sections.Small (H ⧸ ((R.N j).comap e ⊔ L)) B') : ∀ s, f s ∈ L := by
  have htop : ∀ s, f s ∈ (R.N j).comap e ⊔ L := fun s =>
    (QuotientGroup.eq_one_iff _).mp
      (ha _ hb ((QuotientGroup.mk' ((R.N j).comap e ⊔ L)).comp f) s)
  have hdrop (i : ℕ) (hi : i ≤ j) (hs : ∀ s, f s ∈ (R.N i).comap e ⊔ L) :
      ∀ s, f s ∈ L := by
    induction i with
    | zero =>
      have hbot : (R.N 0).comap e = ⊥ := by
        rw [R.bottom]
        ext x
        rw [Subgroup.mem_comap,Subgroup.mem_bot,Subgroup.mem_bot,← he.eq_iff,map_one]
      rwa [hbot,bot_sup_eq] at hs
    | succ i ih =>
      exact ih (Nat.le_of_succ_le hi) (protected_step R e f L he hn hp ha hi (hk i hi) hs)
  exact hdrop j le_rfl htop

end LogRank.AltSlots
