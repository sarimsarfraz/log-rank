module

public import LogRank.Layers.Cost
public import LogRank.Chief.Profile
public import LogRank.AltProjective.Pull

/-!
# Maps whose translate width grows polynomially in the degree
-/

@[expose] public section
noncomputable section
namespace LogRank.CosetCharts
open GroupEntropy Interaction.Clifford Chief Charts Coordinate AltSlots Finset Module
open scoped Classical Matrix

variable {G H Λ Γ ι κ : Type} [Group G] [Group H] [Group Λ] [Group Γ]
  [Fintype ι] [DecidableEq ι] {r c b : ℕ} {B : ℝ}

/-- A single parametrization works for every action through the degree cutoff.
The matrices for a fixed action, including all translates, share one space. -/
def Good (r c : ℕ) (a : Λ → G) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : URep G ι),
    Fintype.card ι ≤ r → Width (U.mat ∘ a) ((Fintype.card ι)^c)

/-- A finite group with controlled composition factors supplies the parameters.
The map onto G need not be a homomorphism. -/
def Admit (G : Type) [Group G] (r c : ℕ) (B : ℝ) : Prop :=
  ∃ (Λ : Type) (_ : Group Λ) (_ : Fintype Λ) (a : Λ → G),
    Function.Surjective a ∧ Profile Λ B ∧ Good r c a

lemma profile_prod (hg : Profile G B) (hh : Profile H B) : Profile (G × H) B := by
  let Q : Bool → Type := fun i => cond i G H
  let _ : ∀ i, Group (Q i) := fun i => by cases i <;> simp only [Q,cond] <;> infer_instance
  let p : ∀ i, G × H →* Q i
    | true => MonoidHom.fst _ _
    | false => MonoidHom.snd _ _
  refine Profile.subdirect p ?_ ?_ ?_
  · rintro (_|_) x
    · exact ⟨(1,x),rfl⟩
    · exact ⟨(x,1),rfl⟩
  · exact fun x hx => Prod.ext (hx true) (hx false)
  · rintro (_|_)
    · exact hh
    · exact hg

lemma width_action (U : URep G ι) : Width U.mat ((Fintype.card ι)^2) := by
  refine ⟨entries U.mat,?_,by rw [sq]; exact entries_dim _⟩
  intro g i j
  simp_rw [map_mul,Matrix.mul_apply]
  rw [show (fun x => ∑ k, U.mat g i k * U.mat x k j) =
      ∑ k, U.mat g i k • (fun x => U.mat x k j) by
        ext; simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (entry _ k j)

omit [Fintype ι] [DecidableEq ι] in
lemma width_arbitrary [Fintype G] (M : G → Matrix ι κ ℂ) : Width M (Fintype.card G) := by
  refine ⟨⊤,fun _ _ _ => Submodule.mem_top,?_⟩
  exact (Submodule.finrank_le _).trans_eq (finrank_pi ℂ)

lemma dim_pow {d : ℕ} (hc : 0 < c) (h : c ≤ b) : d ^ c ≤ d ^ b := by
  rcases d.eq_zero_or_pos with hd|hd
  · rw [hd,zero_pow hc.ne']
    exact Nat.zero_le _
  exact pow_le_pow_right₀ hd h

lemma Good.mono {a : Λ → G} (ha : Good r c a) (hc : 0 < c) (h : c ≤ b) :
    Good r b a := fun _ _ _ U hu => width_mono (ha _ U hu) (dim_pow hc h)

lemma Admit.mono (h : Admit G r c B) (hc : 0 < c) (he : c ≤ b) : Admit G r b B := by
  obtain ⟨Λ,_,_,a,ha,hp,hg⟩ := h
  exact ⟨Λ,inferInstance,inferInstance,a,ha,hp,hg.mono hc he⟩

lemma Admit.of_profile [Fintype G] (h : Profile G B) : Admit G r 2 B :=
  ⟨G,inferInstance,inferInstance,id,Function.surjective_id,h,fun _ _ _ U _ => width_action U⟩

lemma Admit.push (h : Admit G r c B) (p : G →* H) (hp : Function.Surjective p) :
    Admit H r c B := by
  obtain ⟨Λ,_,_,a,ha,hg,hw⟩ := h
  refine ⟨Λ,inferInstance,inferInstance,p ∘ a,hp.comp ha,hg,?_⟩
  exact fun _ _ _ U hu => hw _ (AltProjective.action U p) hu

/-- Reduction to the scalar-commutant case. Width is summed over the actual
constituents, including repetitions. -/
lemma Good.of_scalar [Fintype Λ] [Fintype G] {a : Λ → G}
    (h : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (U : URep G ι),
      U.Scalar → Fintype.card ι ≤ r → Width (U.mat ∘ a) ((Fintype.card ι)^(c+1))) :
    Good r (c+1) a := by
  intro ι _ _ U hu
  let N : Subgroup G := ⊤
  let y : Λ → N := Subgroup.topEquiv.symm ∘ a
  obtain ⟨m,⟨P⟩⟩ := table_exists N
  have he : U.mat ∘ a = (fun z => U.mat (1 * (y z:G))) := by
    ext z i j
    rw [one_mul]
    rfl
  rw [he]
  refine Layers.step P U (n := c) (fun _ => 1) y ?_ ?_
  · intro u hu
    exact ⟨1,fun _ => AltChart.width_const _,by
      rw [one_mul]
      exact pow_le_pow_left₀ (Nat.zero_le _) (type_dim_le P U hu) _⟩
  · intro u ht
    have : Nonempty (Fin (P.dim u)) := Fin.pos_iff_nonempty.mp (P.pos u)
    have h' := h _ (AltProjective.action (P.rep u) Subgroup.topEquiv.symm.toMonoidHom)
      (Layers.pull_scalar _ Subgroup.topEquiv.symm.surjective _ (scalar P u))
      (by rw [Fintype.card_fin]; exact (type_dim_le P U ht).trans hu)
    rw [Fintype.card_fin] at h'
    exact h'

/-- In a product of two homomorphic images the exponents add. Neither image
has to be normal, and the two images need not commute. -/
theorem Admit.cover {T : Type} [Group T]
    (hg : Admit G r c B) (hh : Admit H r b B)
    (p : G →* T) (q : H →* T) (h : ∀ x : T, ∃ g k, p g * q k = x) :
    Admit T r (c+b) B := by
  obtain ⟨Λ,_,_,a,ha,hg',hw⟩ := hg
  obtain ⟨Γ,_,_,e,he,hh',hv⟩ := hh
  refine ⟨Λ × Γ,inferInstance,inferInstance,fun z => p (a z.1) * q (e z.2),
    ?_,profile_prod hg' hh',?_⟩
  · intro x
    obtain ⟨g,k,hx⟩ := h x
    obtain ⟨x,rfl⟩ := ha g
    obtain ⟨y,rfl⟩ := he k
    exact ⟨(x,y),hx⟩
  · intro ι _ _ U hu
    simp only [Function.comp_def,map_mul,pow_add]
    exact (hw _ (AltProjective.action U p) hu).mul (hv _ (AltProjective.action U q) hu)

end LogRank.CosetCharts
