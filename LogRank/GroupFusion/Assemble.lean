module

public import LogRank.Fusion.Assemble
public import LogRank.GroupFusion.Spec

/-! Recombine independent certificates and track their total keys. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupFusion

open Parent Fusion

variable {A I U V X Y M : Type} [AddCommMonoid M] {key : A → M}
  [Fintype I] [Fintype U] [Fintype V] [Fintype X] [Fintype Y]

def Sound (key : A → M) (B : Batch A I U X Y)
    (E : (I → A) → Prop) (g h : (I → A) → A) : Prop :=
  ∀ z u, B.ok z u → E z ∧ B.first z u B.i = g z ∧ B.second z u B.j = h z ∧
    (∑ a, key (B.first z u a)) + (∑ b, key (B.second z u b)) =
      (∑ a, key (z a)) + ∑ b, key (u b)

lemma key_join (key : A → M) (x : X → A) (y : Y → A) :
    (∑ a, key (Sum.elim x y a)) = (∑ i, key (x i)) + ∑ j, key (y j) := by
  rw [Fintype.sum_sum_type]
  rfl

lemma key_index (key : A → M) (e : X ≃ Y) (x : X → A) :
    (∑ a, key (x (e.symm a))) = ∑ a, key (x a) := e.symm.sum_comp (fun i => key (x i))

variable [DecidableEq I]

lemma key_blend (key : A → M) (J : Finset I) (x y : I → A) :
    (∑ i, key (blend J x y i)) + (∑ i, key (blend J y x i)) =
      (∑ i, key (x i)) + ∑ i, key (y i) := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ J <;> simp [blend, hi, add_comm]

variable [Fintype A] [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y]
  {p : A → ℝ} {E : (I → A) → Prop} {g h : (I → A) → A}
  {C c : ℝ} {J K : Finset I} {n : ℕ}
  {ok₁ : (I → A) → (U → A) → Prop} {ok₂ : (I → A) → (V → A) → Prop}
  {L : (I → A) → (U → A) → (X → A)} {R : (I → A) → (V → A) → (Y → A)}

/-- A batch has two designated coordinates. Either one can stand as the
designated coordinate of a certificate with flattened tuple labels. -/
lemma certify (B : Batch A I U X Y)
    (hcount : Fintype.card U = n)
    (hfull : Fintype.card X + Fintype.card Y = Fintype.card I + n)
    (hs : Sound key B E g h) (hb : B.Bounded p C)
    (hc : ∀ z, E z → 1 ≤ C * B.share p z) :
    KeyCert key p E g n C ∧ KeyCert key p E h n C := by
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
      KeyCert key p E f n C := by
    refine ⟨b r, ok, out, ?_, hsuccess, (cap_iff _ _ _ _).mp hcap⟩
    intro z v hv
    obtain ⟨hz, _, _, ht⟩ := hs z (aux v) hv
    refine ⟨hz, ?_, ?_⟩
    · simp only [out, join, b.symm_apply_apply, hr z (aux v) hv]
    · unfold out join
      rw [key_index key b, key_join, ht, show (∑ i, key (aux v i)) = ∑ j, key (v j) from
        key_index key a v]
  exact ⟨single (.inl B.i) g (fun z u hu => (hs z u hu).2.1),
    single (.inr B.j) h (fun z u hu => (hs z u hu).2.2.1)⟩

omit [Fintype A] [DecidableEq U] [DecidableEq V] [DecidableEq X] [DecidableEq Y] in
lemma key_assemble_sound {i : X} {j : Y}
    (hl : ∀ x u, ok₁ x u → E x ∧ L x u i = g x ∧
        (∑ a, key (L x u a)) = (∑ a, key (x a)) + ∑ b, key (u b))
    (hr : ∀ y v, ok₂ y v → E y ∧ R y v j = h y ∧
        (∑ a, key (R y v a)) = (∑ a, key (y a)) + ∑ b, key (v b))
    (hg : Uses J g) (hh : Uses K h) (hd : Disjoint J K) :
    Sound key (assemble J E i j ok₁ ok₂ L R) E g h := by
  intro z a ha
  obtain ⟨hz, hx, hy⟩ := ha
  obtain ⟨_, h₁, h₂⟩ := hl _ _ hx
  obtain ⟨_, h₃, h₄⟩ := hr _ _ hy
  refine ⟨hz, h₁.trans (blend_preserves_left hg _ _),
    h₃.trans (blend_preserves_right hh hd _ _), ?_⟩
  simp only [assemble, h₂, h₄, Fintype.sum_sum_type]
  rw [add_add_add_comm, key_blend, add_assoc]

/-- A pair of certificates on disjoint visible coordinates gives a batch
with a positive total mass of successful completions. -/
lemma key_prepare (hp : IsLaw p) (hC : 0 < C) (hc : 0 < c) (hE : c ≤ mass p E)
    {m n : ℕ} (hl : KeyCert key p E g m C) (hr : KeyCert key p E h n C)
    (hg : Uses J g) (hh : Uses K h) (hd : Disjoint J K) :
    ∃ B : Batch A I (I ⊕ Fin m ⊕ Fin n) (I ⊕ Fin m) (I ⊕ Fin n),
      Sound key B E g h ∧ B.Bounded p (C ^ 2) ∧
      c ^ 4 / C ^ 2 ≤ avg (iid p) (B.share p) := by
  obtain ⟨i, ok₁, L, hs₁, hm₁, hb₁⟩ := hl
  obtain ⟨j, ok₂, R, hs₂, hm₂, hb₂⟩ := hr
  simp_rw [avg_mark] at hm₁ hm₂
  refine ⟨assemble J E i j ok₁ ok₂ L R, key_assemble_sound hs₁ hs₂ hg hh hd,
    assemble_bound hp hC.le ((cap_iff _ _ _ _).mpr hb₁) ((cap_iff _ _ _ _).mpr hb₂) _ _ _ _, ?_⟩
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hc.le hE 4) (sq_nonneg C)).trans
    (assemble_mass hp hC hm₁ hm₂ J i j L R)

end LogRank.GroupFusion
