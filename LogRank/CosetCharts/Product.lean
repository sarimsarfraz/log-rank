module

public import LogRank.CosetCharts.Basic
public import LogRank.AltSlots.Action

/-!
# Width on a direct product from the two commuting actions
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open GroupEntropy Interaction.Clifford Chief Charts Coordinate AltSlots Finset Module
open scoped Classical Matrix

variable {G H Λ Γ ι κ : Type} [Group G] [Group H] [Group Λ] [Group Γ]
  [Fintype ι] [DecidableEq ι] {r c b : ℕ} {B : ℝ}

variable [Fintype G] [Fintype Λ] [Fintype Γ] {A : Type} [Fintype A]
  {N S : Subgroup G} {P : Table N A} {U : URep G ι} {u : A}

omit [Fintype Λ] in
/-- All embedded copies use the same space of multiplicity coefficients. -/
lemma within_copies (C : Copies P U u)
    {V : URep S (Fin (P.multiplicity (U.restrict N) u))}
    (hv : Acts P U u C S V) {W : Space Λ} {a : Λ → S}
    (ha : Within W (V.mat ∘ a)) (j) :
    Within W (fun x => U.mat (a x:G) * C.J j) := by
  intro g i k
  have he : (fun x => (U.mat (a (g*x):G) * C.J j) i k) =
      ∑ l, C.J l i k • (fun x => V.mat (a (g*x)) l j) := by
    ext x
    rw [hv _ _]
    simp only [Matrix.sum_apply,Matrix.smul_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (ha g l j)

/-- This is one summand for a single type, with all copies included.
The cost is the product of the two widths, independent of the copy count. -/
lemma width_copies (C : Copies P U u)
    {V : URep S (Fin (P.multiplicity (U.restrict N) u))}
    (hv : Acts P U u C S V) {a : Λ → S} {y : Γ → N}
    (ha : Width (V.mat ∘ a) c) (hy : Width ((P.rep u).mat ∘ y) b) :
    Width (fun z : Λ × Γ => ∑ j,
      U.mat (a z.1:G) * C.J j * (P.rep u).mat (y z.2) * (C.J j)ᴴ) (c*b) := by
  obtain ⟨W,hw,hW⟩ := ha
  obtain ⟨Z,hz,hZ⟩ := hy
  refine ⟨tensor W Z,?_,(tensor_dim _ _).trans (Nat.mul_le_mul hW hZ)⟩
  intro g i k
  let T := fun j (z : Λ × Γ) =>
    U.mat (a z.1:G) * C.J j * (P.rep u).mat (y z.2) * (C.J j)ᴴ
  have he : (fun x => (∑ j, T j (g*x)) i k) =
      ∑ j, (fun x => T j (g*x) i k) := by ext; simp only [Matrix.sum_apply,Finset.sum_apply]
  change (fun x => (∑ j, T j (g*x)) i k) ∈ _
  rw [he]
  exact Submodule.sum_mem _ fun j _ =>
    (((within_copies C hv hw j).mul hz).right (C.J j)ᴴ) g i k

/-- A normal subgroup and a second subgroup with trivial conjugation on the
first type spaces. For direct products ordinary commutation suffices. -/
theorem width_commuting [N.Normal] (P : Table N A) (U : URep G ι)
    (hu : Fintype.card ι ≤ r) {a : Λ → S} {y : Γ → N}
    (ha : Good r (c+1) a) (hy : Good r (c+1) y)
    (hf : ∀ u ∈ types P U, Fixed P u S) :
    Width (fun z : Λ × Γ => U.mat ((a z.1:G) * (y z.2:G))) ((Fintype.card ι)^(c+1)) := by
  rw [funext fun z : Λ × Γ => Layers.reconstruct P U (a z.1:G) (y z.2) (copies P U)]
  apply width_mono _ (Layers.charge_types P U c)
  apply Width.sum
  intro u ht
  let b := P.multiplicity (U.restrict N) u
  have hdim : b * P.dim u ≤ Fintype.card ι := by
    rw [← dimension_sum P (U.restrict N)]
    exact single_le_sum (f := fun v => P.multiplicity (U.restrict N) v * P.dim v)
      (fun _ _ => Nat.zero_le _) (mem_univ u)
  have hb : b ≤ r := (Nat.le_mul_of_pos_right b (P.pos u)).trans (hdim.trans hu)
  let C := copies P U u
  have h₁ := ha _ (C.multiplicityRep (hf u ht)) (by rw [Fintype.card_fin]; exact hb)
  have h₂ := hy _ (P.rep u) (by rw [Fintype.card_fin]; exact (type_dim_le P U ht).trans hu)
  rw [Fintype.card_fin] at h₁ h₂
  refine width_mono (width_copies C (C.acts (hf u ht)) h₁ h₂) ?_
  rw [← mul_pow,pow_succ',← mul_assoc]
  exact Nat.mul_le_mul_left _ (pow_le_pow_left₀ (Nat.zero_le _) hdim _)

variable [Fintype H]

theorem Good.prod {a : Λ → G} {y : Γ → H} (ha : Good r (c+1) a) (hy : Good r (c+1) y) :
    Good r (c+1) (fun z : Λ × Γ => (a z.1,y z.2)) := by
  intro ι _ _ U hu
  let N := (MonoidHom.fst G H).ker
  let S := (MonoidHom.snd G H).ker
  let p : G →* S := (MonoidHom.inl G H).codRestrict S (fun _ => rfl)
  let q : H →* N := (MonoidHom.inr G H).codRestrict N (fun _ => rfl)
  have ha' : Good r (c+1) (p ∘ a) :=
    fun _ _ _ V h => ha _ (AltProjective.action V p) h
  have hy' : Good r (c+1) (q ∘ y) :=
    fun _ _ _ V h => hy _ (AltProjective.action V q) h
  obtain ⟨m,⟨P⟩⟩ := table_exists N
  have hf (u : Fin m) (_hu : u ∈ types P U) : Fixed P u S := by
    intro s n
    apply congrArg (P.rep u).mat
    apply Subtype.ext
    rw [conjH_apply]
    have hs : s.val.2 = 1 := s.property
    have hn : n.val.1 = 1 := n.property
    ext <;> simp [hs,hn]
  have h := width_commuting P U hu ha' hy' hf
  have he (z : Λ × Γ) : ((p ∘ a) z.1:G × H) * ((q ∘ y) z.2:G × H) = (a z.1,y z.2) := by
    change (a z.1,(1:H)) * ((1:G),y z.2) = _
    ext <;> simp
  simp_rw [he] at h
  exact h

/-- No increase in exponent for direct products. -/
theorem Admit.prod (hg : Admit G r (c+1) B) (hh : Admit H r (c+1) B) :
    Admit (G × H) r (c+1) B := by
  obtain ⟨Λ,_,_,a,ha,hg',hw⟩ := hg
  obtain ⟨Γ,_,_,y,hy,hh',hv⟩ := hh
  refine ⟨Λ × Γ,inferInstance,inferInstance,_,?_,profile_prod hg' hh',hw.prod hv⟩
  rintro ⟨g,h⟩
  obtain ⟨x,rfl⟩ := ha g
  obtain ⟨z,rfl⟩ := hy h
  exact ⟨(x,z),rfl⟩

/-- The bound is uniform in the number and sizes of the factors. -/
theorem Admit.pi {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
    [∀ i, Group (T i)] [∀ i, Fintype (T i)] (h : ∀ i, Admit (T i) r (c+1) B) :
    Admit (∀ i, T i) r (c+1) B := by
  rcases isEmpty_or_nonempty I with hi|hne
  · refine ⟨PUnit,inferInstance,inferInstance,fun _ => 1,?_,
      Profile.of_small Sections.Small.solvable,?_⟩
    · exact fun f => ⟨PUnit.unit,funext fun i => isEmptyElim i⟩
    · apply Good.of_scalar
      intro ι _ _ _ U _ _
      exact width_mono (AltChart.width_const _) (one_le_pow₀ Fintype.card_pos)
  obtain ⟨i⟩ := hne
  let J := {j : I // j ≠ i}
  let e : (∀ j, T j) ≃* T i × (∀ j : J, T j.val) :=
    { Equiv.piSplitAt i T with map_mul' := fun _ _ => rfl }
  have h' : Admit (∀ j : J, T j.val) r (c+1) B :=
    Admit.pi (I := J) (T := fun j => T j.val) (fun j => h j.val)
  exact ((h i).prod h').push e.symm.toMonoidHom e.symm.surjective
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x := i) (fun h => h rfl)

#print axioms Admit.pi
#print axioms Admit.cover

end LogRank.CosetCharts
