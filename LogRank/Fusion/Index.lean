module

public import LogRank.Fusion.Basic

/-! Reindexing product laws and turning a successful batch into certificates
with the prescribed auxiliary cardinality. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.Fusion

open Parent

variable {A X Y : Type} [Fintype X] [Fintype Y]

lemma sum_join [AddCommGroup A] (x : X → A) (y : Y → A) :
    (∑ a, Sum.elim x y a) = (∑ i, x i) + ∑ j, y j := by
  rw [Fintype.sum_sum_type]
  rfl

lemma iid_join (p : A → ℝ) (x : X → A) (y : Y → A) :
    iid p (Sum.elim x y) = iid p x * iid p y := by
  unfold iid
  rw [Fintype.prod_sum_type]
  rfl

lemma sum_index [AddCommGroup A] (e : X ≃ Y) (x : X → A) :
    (∑ a, x (e.symm a)) = ∑ a, x a := e.symm.sum_comp x

variable [Fintype A] [DecidableEq X] [DecidableEq Y]

lemma avg_join (p : A → ℝ) (F : (X ⊕ Y → A) → ℝ) :
    avg (iid p) F = avg (iid p) (fun x => avg (iid p) (fun y => F (Sum.elim x y))) := by
  let e : (X → A) × (Y → A) ≃ (X ⊕ Y → A) :=
    { toFun := fun z => Sum.elim z.1 z.2
      invFun := fun u => (fun i => u (.inl i), fun j => u (.inr j))
      left_inv := fun _ => rfl
      right_inv := fun _ => funext fun i => by cases i <;> rfl }
  rw [← avg_pair]
  exact (avg_equiv e (iid p) F (fun z => iid_join p z.1 z.2)).symm

lemma avg_index (e : X ≃ Y) (p : A → ℝ) (F : (Y → A) → ℝ) :
    avg (iid p) (fun x => F (fun i => x (e.symm i))) = avg (iid p) F :=
  avg_equiv (e.arrowCongr (Equiv.refl A)) (iid p) F
    fun x => e.symm.prod_comp (fun i => p (x i))

variable {I U : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [AddCommGroup A] {p : A → ℝ} {C : ℝ} {n : ℕ} {E : (I → A) → Prop}
  {g h : (I → A) → A}

/-- A batch has two designated coordinates. Either one can stand as the
designated coordinate of a certificate with flattened tuple labels. -/
lemma Batch.certify (B : Batch A I U X Y)
    (hcount : Fintype.card U = n)
    (hfull : Fintype.card X + Fintype.card Y = Fintype.card I + n)
    (hs : B.Sound E g h) (hb : B.Bounded p C)
    (hc : ∀ z, E z → 1 ≤ C * B.share p z) :
    Cert p E g n C ∧ Cert p E h n C := by
  let a : Fin n ≃ U := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcount])
  let b : X ⊕ Y ≃ I ⊕ Fin n :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, hfull])
  let aux := fun (v : Fin n → A) (i : U) => v (a.symm i)
  let join := fun (x : X → A) (y : Y → A) (i : I ⊕ Fin n) => Sum.elim x y (b.symm i)
  let ok := fun z v => B.ok z (aux v)
  let out := fun z v => join (B.first z (aux v)) (B.second z (aux v))
  have hsuccess (z : I → A) (hz : E z) :
      1 ≤ C * ∑ v, if ok z v then iid p v else 0 := by
    rw [avg_mark, avg_index a p (fun u => mark (B.ok z u))]
    exact hc z hz
  have hcap : Cap p ok out C := by
    intro F hF
    have ha := hb (fun x y => F (join x y)) (fun _ _ => hF _)
    have href : avg (iid p) F =
        avg (iid p) (fun x => avg (iid p) (fun y => F (join x y))) := by
      rw [← avg_index b p F, avg_join]
    rw [href]
    refine le_trans (le_of_eq (avg_ext ?_)) ha
    intro z
    exact avg_index a p (fun u => mark (B.ok z u) * F (join (B.first z u) (B.second z u)))
  have single (r : X ⊕ Y) (f : (I → A) → A)
      (hr : ∀ z u, B.ok z u → Sum.elim (B.first z u) (B.second z u) r = f z) :
      Cert p E f n C := by
    refine ⟨b r, ok, out, ?_, hsuccess, (cap_iff _ _ _ _).mp hcap⟩
    intro z v hv
    obtain ⟨hz, _, _, ht⟩ := hs z (aux v) hv
    refine ⟨hz, ?_, ?_⟩
    · simp only [out, join, b.symm_apply_apply, hr z (aux v) hv]
    · unfold out join
      rw [sum_index b, sum_join, ht, show (∑ i, aux v i) = ∑ j, v j from sum_index a v]
  exact ⟨single (.inl B.i) g (fun z u hu => (hs z u hu).2.1),
    single (.inr B.j) h (fun z u hu => (hs z u hu).2.2.1)⟩

end LogRank.Fusion
