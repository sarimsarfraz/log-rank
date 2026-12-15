module
public import LogRank.TangentRun.Complete

/-!
# Independent transcript formulation of the public communication theorem

A plan selects both the speaker and the private Boolean function solely
from the public transcript. An observer who gets only the final transcript
must recover the real entry. Padding with dummy bits gives fixed length.
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentAudit.Transcripts
open Matrix Real Finset
open scoped Classical

universe u v u' v'

abbrev Message (X : Type u) (Y : Type v) := (X → Bool) ⊕ (Y → Bool)
abbrev Transcript (n : ℕ) := Fin n → Bool
abbrev Plan (X : Type u) (Y : Type v) := ∀ n, Transcript n → Message X Y

variable {X : Type u} {Y : Type v} {X' : Type u'} {Y' : Type v'}

def emit (q : Message X Y) (x : X) (y : Y) : Bool :=
  Sum.elim (fun f => f x) (fun g => g y) q

def after (p : Plan X Y) (b : Bool) : Plan X Y :=
  fun n w => p (n+1) (Fin.cons b w)

def head (p : Plan X Y) : Message X Y := p 0 Fin.elim0

def play : (n : ℕ) → Plan X Y → X → Y → Transcript n
  | 0, _, _, _ => Fin.elim0
  | n+1, p, x, y =>
    let b := emit (head p) x y
    Fin.cons b (play n (after p b) x y)

def node (q : Message X Y) (t : Bool → Plan X Y) : Plan X Y
  | 0, _ => q
  | n+1,w => t (w 0) n (Fin.tail w)

lemma node_after (q : Message X Y) (t : Bool → Plan X Y) (b : Bool) :
    after (node q t) b = t b := by
  funext n w
  simp [after,node]

lemma node_play (n : ℕ) (q : Message X Y) (t : Bool → Plan X Y) (x : X) (y : Y) :
    play (n+1) (node q t) x y =
      Fin.cons (emit q x y) (play n (t (emit q x y)) x y) := by
  rw [play]
  simp only [head,node,node_after]

def pull (p : Plan X Y) (a : X' → X) (b : Y' → Y) : Plan X' Y' :=
  fun n w => (p n w).map (· ∘ a) (· ∘ b)

lemma pull_play (n : ℕ) (p : Plan X Y) (a : X' → X) (b : Y' → Y) (x : X') (y : Y') :
    play n (pull p a b) x y = play n p (a x) (b y) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have hh : emit (head (pull p a b)) x y = emit (head p) (a x) (b y) := by
      unfold head pull
      cases p 0 Fin.elim0 <;> rfl
    rw [play,play]
    simp only [hh]
    exact congrArg (Fin.cons _) (ih _)

section Small
variable {A B : Type} {f : A → B → Bool} {n : ℕ}

theorem compile (h : Protocol f n) :
    ∃ (p : Plan A B) (d : Transcript n → Bool), ∀ x y, d (play n p x y) = f x y := by
  induction h with
  | leaf b n => exact ⟨fun _ _ => .inl fun _ => false,fun _ => b,fun _ _ => rfl⟩
  | alice q F n _ ih =>
    choose p d h using ih
    refine ⟨node (.inl q) p,fun w => d (w 0) (Fin.tail w),fun x y => ?_⟩
    simp [node_play,emit,h]
  | bob q F n _ ih =>
    choose p d h using ih
    refine ⟨node (.inr q) p,fun w => d (w 0) (Fin.tail w),fun x y => ?_⟩
    simp [node_play,emit,h]

theorem interpret (p : Plan A B) (d : Transcript n → Bool) :
    Protocol (fun x y => d (play n p x y)) n := by
  induction n generalizing p with
  | zero => exact Protocol.leaf (d Fin.elim0) _
  | succ n ih =>
    let F (b : Bool) (x : A) (y : B) :=
      d (Fin.cons b (play n (after p b) x y))
    have hf (b : Bool) : Protocol (F b) n := ih (after p b) fun w => d (Fin.cons b w)
    change Protocol (fun x y => F (emit (head p) x y) x y) (n+1)
    cases head p with
    | inl q => exact Protocol.alice q F n hf
    | inr q => exact Protocol.bob q F n hf

theorem transcript_iff :
    Protocol f n ↔ ∃ (p : Plan A B) (d : Transcript n → Bool),
      ∀ x y, d (play n p x y) = f x y := by
  refine ⟨compile,?_⟩
  rintro ⟨p,d,h⟩
  exact (show (fun x y => d (play n p x y)) = f from
    funext fun x => funext (h x)) ▸ interpret p d

theorem minimum_iff [Fintype A] [Fintype B] :
    PaperAudit.D f ≤ n ↔ ∃ (p : Plan A B) (d : Transcript n → Bool),
      ∀ x y, d (play n p x y) = f x y :=
  PaperAudit.optimal.symm.trans transcript_iff

end Small


lemma fiber (n : ℕ) (p : Plan X Y) (w : Transcript n) :
    ∃ (A : X → Prop) (B : Y → Prop), ∀ x y, play n p x y = w ↔ A x ∧ B y := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => True,fun _ => True,fun x y => ?_⟩
    exact iff_of_true (Subsingleton.elim _ _) ⟨trivial,trivial⟩
  | succ n ih =>
    obtain ⟨A,B,h⟩ := ih (after p (w 0)) (Fin.tail w)
    have ht (x : X) (y : Y) : play (n+1) p x y = w ↔
        emit (head p) x y = w 0 ∧ A x ∧ B y := by
      rw [play,← h]
      constructor
      · intro he
        have hb := congrFun he 0
        have hw := congrArg Fin.tail he
        simp only [Fin.cons_zero,Fin.tail_cons] at hb hw
        exact ⟨hb, hb ▸ hw⟩
      · rintro ⟨hb,hw⟩
        rw [hb,hw,Fin.cons_self_tail]
    cases he : head p with
    | inl q =>
      refine ⟨fun x => q x = w 0 ∧ A x,B,fun x y => ?_⟩
      rw [ht,he,and_assoc]; rfl
    | inr q =>
      refine ⟨A,fun y => q y = w 0 ∧ B y,fun x y => ?_⟩
      rw [ht,he,and_left_comm]; rfl

variable [Fintype X] [Fintype Y]

lemma fiber_box (n : ℕ) (p : Plan X Y) (w : Transcript n) :
    ∃ (S : Finset X) (T : Finset Y), univ.filter (fun z : X × Y => play n p z.1 z.2 = w)
      = S ×ˢ T := by
  obtain ⟨A,B,h⟩ := fiber n p w
  refine ⟨univ.filter A,univ.filter B,?_⟩
  ext z
  simp [h]



lemma heavy (n : ℕ) (p : Plan X Y) (μ : X × Y → ℝ) (ht : ∑ z, μ z = 1) :
    ∃ w : Transcript n, (2:ℝ)^(-(n:ℝ)) ≤
      ∑ z ∈ univ.filter (fun z : X × Y => play n p z.1 z.2 = w), μ z := by
  have he : ∑ _w : Transcript n, (2:ℝ)^(-(n:ℝ)) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul,rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast]
    simp [Transcript]
  have hj := Finset.sum_fiberwise univ (fun z : X × Y => play n p z.1 z.2) μ
  rw [ht] at hj
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le (univ_nonempty (α := Transcript n))
    (he.trans hj.symm).le
  exact ⟨w,hw⟩

lemma partition {n : ℕ} {M : Matrix X Y ℝ} (p : Plan X Y) (d : Transcript n → ℝ)
    (h : ∀ x y, d (play n p x y) = M x y) :
    ∃ (S : Transcript n → Finset X) (T : Transcript n → Finset Y),
      (∀ w x y, (x,y) ∈ S w ×ˢ T w ↔ play n p x y = w) ∧
      (∀ w, ∀ x ∈ S w, ∀ y ∈ T w, M x y = d w) ∧
      ∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → ∑ z, μ z = 1 →
        ∃ w, (S w).Nonempty ∧ (T w).Nonempty ∧
          (2:ℝ)^(-(n:ℝ)) ≤ ∑ z ∈ S w ×ˢ T w, μ z := by
  choose S T hs using fiber_box n p
  have hf (w : Transcript n) (x : X) (y : Y) :
      (x,y) ∈ S w ×ˢ T w ↔ play n p x y = w := by
    rw [← hs]
    simp
  refine ⟨S,T,hf,?_,?_⟩
  · intro w x hx y hy
    rw [← h x y,(hf w x y).mp (mem_product.mpr ⟨hx,hy⟩)]
  intro μ _ ht
  obtain ⟨w,hw⟩ := heavy n p μ ht
  rw [hs] at hw
  have hp := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).trans_le hw
  refine ⟨w,?_,?_,hw⟩
  · by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at hp
    simp at hp
  · by_contra hh
    rw [not_nonempty_iff_eq_empty.mp hh] at hp
    simp at hp


/-- A fixed-length private-bit protocol, partition into transcript
rectangles, and a heavy rectangle for every joint distribution. Both
protocol and partition are chosen before the distribution. -/
def Statement : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ c < 1 ∧ ∀ a b : ℝ, a ≠ b →
    ∀ {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (M : Matrix X Y ℝ),
      (∀ x y, M x y = a ∨ M x y = b) →
      let B := exp (C * (log (2+(M.rank:ℝ)))^(1-c))
      ∃ (n : ℕ) (p : Plan X Y) (d : Transcript n → ℝ)
        (S : Transcript n → Finset X) (T : Transcript n → Finset Y),
        (n:ℝ) ≤ B ∧ (∀ x y, d (play n p x y) = M x y) ∧
        (∀ w x y, (x,y) ∈ S w ×ˢ T w ↔ play n p x y = w) ∧
        (∀ w, ∀ x ∈ S w, ∀ y ∈ T w, M x y = d w) ∧
        ∀ μ : X × Y → ℝ, (∀ z, 0 ≤ μ z) → ∑ z, μ z = 1 →
          ∃ w, (S w).Nonempty ∧ (T w).Nonempty ∧
            (2:ℝ)^(-B) ≤ ∑ z ∈ S w ×ˢ T w, μ z

theorem of_literal (h : TangentAudit.Literal) : Statement.{u,v} := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := h
  refine ⟨C,c,hC,hc,hc',?_⟩
  intro a b hab X Y _ _ M hm B
  let e := Fintype.equivFin X
  let f := Fintype.equivFin Y
  let N := Matrix.reindex e f M
  have hN : ∀ x y, N x y = a ∨ N x y = b := fun _ _ => hm _ _
  let g (x : Fin (Fintype.card X)) (y : Fin (Fintype.card Y)) := decide (N x y = b)
  let n := PaperAudit.D g
  have hn : (n:ℝ) ≤ B := by
    have ht := (h a b hab N hN).1
    rw [show N.rank = M.rank from Matrix.rank_reindex e f M] at ht
    exact ht
  obtain ⟨q,d,hd⟩ := minimum_iff.mp (le_rfl : PaperAudit.D g ≤ n)
  let p := pull q e f
  let k (w : Transcript n) := if d w then b else a
  have he (x : X) (y : Y) : k (play n p x y) = M x y := by
    dsimp only [k,p]
    rw [pull_play,hd]
    have hs : N (e x) (f y) = M x y := by simp [N]
    rcases hm x y with h|h <;> simp [g,hs,h,hab]
  obtain ⟨S,T,hfib,hmono,hp⟩ := partition p k he
  refine ⟨n,p,k,S,T,hn,he,hfib,hmono,?_⟩
  intro μ hμ ht
  obtain ⟨w,hw,hv,hh⟩ := hp μ hμ ht
  exact ⟨w,hw,hv,(rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg hn)).trans hh⟩

theorem direct : Statement.{u,v} := of_literal tangent_literal


theorem to_bound (h : Statement.{0,0}) : TangentBound := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := h
  refine ⟨C,c,hC,hc,hc',?_⟩
  intro A B _ _ g hg f r
  let M := Matrix.of fun x y => g (f x y)
  have hm (x : A) (y : B) : M x y = g false ∨ M x y = g true := by
    change g (f x y) = _ ∨ g (f x y) = _
    cases f x y <;> simp
  obtain ⟨n,p,d,S,T,hn,hd,_,hmono,hp⟩ :=
    h (g false) (g true) (hg.ne (by decide)) M hm
  let b (w : Transcript n) := decide (d w = g true)
  have hb (x : A) (y : B) (w : Transcript n) (he : d w = M x y) : b w = f x y := by
    rw [show b w = decide (d w = g true) from rfl,he]
    change decide (g (f x y) = g true) = _
    simp [hg.eq_iff]
  refine ⟨⟨n,transcript_iff.mpr ⟨p,b,fun x y => hb x y _ (hd x y)⟩,hn⟩,?_⟩
  intro μ hμ ht
  obtain ⟨w,_,_,hw⟩ := hp μ hμ ht
  exact ⟨S w,T w,b w,fun x hx y hy => (hb x y _ (hmono w x hx y hy).symm).symm,hw⟩

theorem equivalence : TangentBound ↔ Statement.{0,0} :=
  ⟨fun h => of_literal (TangentAudit.literal h),to_bound⟩

end LogRank.TangentAudit.Transcripts

#print axioms LogRank.TangentAudit.Transcripts.minimum_iff
#print axioms LogRank.TangentAudit.Transcripts.direct
#print axioms LogRank.TangentAudit.Transcripts.equivalence
