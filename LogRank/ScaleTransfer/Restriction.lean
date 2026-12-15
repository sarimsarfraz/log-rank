module

public import LogRank.ScaleTransfer.BundleStep
public import LogRank.ScaleTransfer.Events

/-!
# A single restriction step

First retain a common level and select one tuple at each label. The
two-marginal estimate supplies a single violating tuple. Only then
construct its list of tests. The original first signals pass the whole
list on a large part of this event by the assumed bound for fixed tests.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ}
variable {μ ν : Law X} {v : X → H → ℝ} {y : X → G → ℝ}
  {w : X → ∀ i, W i → ℝ} {k : ℕ}
  {c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S}

def Rare (μ : Law X) (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (v : X → H → ℝ) (K e d : ℝ) : Prop :=
  ∀ b, Y.adm b → μ.prob (fun x => ¬ Pass N C d (v x) b) ≤ exp (-(K^(e/3)))

lemma feasible_add {x : H → ℝ} {A : Directions G (signCount S)}
    (hx : feasible N C (family l) d x)
    (h : ¬ ∃ i, ¬ Pass N C d x (direction Y A i)) :
    feasible N C (family (addList l Y A)) d x := by
  refine ⟨hx.1,?_⟩
  rintro ⟨b,hb⟩
  rcases mem_union.mp hb with hi|hi
  · exact hx.2 ⟨_,hi⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  exact by_contra fun he => h ⟨i,he⟩

namespace Regime

variable (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)

structure Stage (μ ν : Law X) (N : Gauge (∀ i, W i)) (Y : Gauge G)
    (C : Matrix (∀ i, W i) (H × G) ℝ) (v : X → H → ℝ)
    {w : X → ∀ i, W i → ℝ} (c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S)
    (k : ℕ) (l : Family G) : Prop where
  likelihood : Change μ ν (cost K e k)
  count : logCard l ≤ listCost S k
  adm : ∀ i, Y.adm (family l i)
  valid : ∀ x, 0 < ν x → feasible N C (family l) d (v x)
  spent : ∀ x, 0 < ν x → r.aggregate N Y C l (c x) + k*mesh S ≤ (S:ℝ)^110

include r in
lemma good_list (h : Rare μ N Y C v K e d)
    (hk : k ≤ rounds S) (hν : Change μ ν (cost K e k + K^(e/8)))
    (A : Directions G (signCount S)) :
    ν.prob (fun x => ∃ i, ¬Pass N C d (v x) (direction Y A i)) ≤ exp (-(K^(e/8))) := by
  have hh := union_cost hν (P := fun i x => ¬Pass N C d (v x) (direction Y A i))
    (fun i => h _ (direction_adm _ _ i))
  exact hh.trans (exp_le_exp.mpr (r.charge hk))

lemma start (o : Operators N Y C K D R S)
    (hv : ∀ x, 0 < μ x → vnorm (v x) ≤ 1)
    (hw : ∀ x, 0 < μ x → N.adm (product (w x)))
    (c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S) :
    r.Stage μ μ N Y C v c 0 ∅ := by
  refine ⟨fun x => ?_,?_,fun i => False.elim (notMem_empty _ i.property),?_,?_⟩
  · simp [cost]
  · simp only [logCard,Fintype.card_coe,card_empty,Nat.cast_zero,add_zero,listCost,
      zero_mul]
    exact (log_le_self (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
  · exact fun x hx => ⟨hv x hx,fun i => False.elim (notMem_empty _ i.property)⟩
  intro x hx
  rw [Nat.cast_zero,zero_mul,add_zero]
  exact r.aggregate_upper N Y C _ _ (o.witness r.radius.le (hw x hx))

lemma restrict (o : Operators N Y C K D R S)
    (hcase : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hy : ∀ x, 0 < μ x → Y.adm (y x))
    (hw : ∀ x, 0 < μ x → N.adm (product (w x)))
    (hs : ∀ x, 0 < μ x → τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|)
    (h : Rare μ N Y C v K e d)
    (hk : k ≤ rounds S) (st : r.Stage μ ν N Y C v c k l) :
    ∃ ν' l', r.Stage μ ν' N Y C v c (k+1) l' := by
  let L := fun (j : Fin (J+1)) x =>
    selectedLevel N Y C l (Cᵀ *ᵥ product (w x)) τ F d j
  have hlev (x) (hx : 0 < ν x) : ∃ j, L j x := by
    have hm := st.likelihood.ac x hx
    exact r.selection_ready o hcase (st.valid x hx) (hy x hm) (hw x hm) (hs x hm)
  obtain ⟨j,ρ,hρ,hj⟩ := common_event hlev
  have hρ' := st.likelihood.trans (hρ.mono r.level_cost)
  have hch (x) : ∃ p y', 0 < ρ x →
      Candidate N Y C (family l) F (d*F^j.val) (levelScore τ F j) p y' ∧
        r.improves N Y C l (c x) j p := by
    by_cases hx : 0 < ρ x
    · obtain ⟨p,y',hp⟩ := r.pick o (hw x (hρ'.ac x hx)) (c x) (j := j) (hj x hx)
      exact ⟨p,y',fun _ => hp⟩
    exact ⟨0,0,fun he => (hx he).elim⟩
  choose p y' hp using hch
  obtain ⟨b,hb,hb'⟩ := r.bundle_at o hk st.count st.adm ρ (j := j)
    (p := p) (y := y') (fun x hx => (hp x hx).1)
  obtain ⟨A,a,he⟩ := canonical_list hb r.mesh_pos r.mesh_le r.samples_pos r.signs_large
  obtain ⟨ν',hν',hgood⟩ := keep_good (by linarith only [r.experiment_big] : 2 ≤ K^(e/8))
    hb' (r.good_list h hk hρ' A)
  refine ⟨ν',addList l Y A,(hρ'.trans hν').mono (r.charge_next k),
    r.next_count st.count Y A,family_adm st.adm A,?_,?_⟩
  · exact fun x hx => feasible_add (st.valid x (hρ.ac x (hν'.ac x hx))) (hgood x hx).2
  intro x hx
  have hh := (hp x (hν'.ac x hx)).2 b A a he (hgood x hx).1
  have hprev := st.spent x (hρ.ac x (hν'.ac x hx))
  rw [Nat.cast_succ]
  linarith only [hh,hprev]

end Regime

end LogRank.ScaleTransfer.Coord
