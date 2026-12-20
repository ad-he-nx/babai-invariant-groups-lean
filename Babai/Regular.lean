module

public import Babai.Transport

@[expose] public section

/-!
# Two regular actions on a common vertex set

A labelling is a bijection from the group onto the vertex set. We use G
itself for the latter, so that all parameters live in one finite type.
-/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

def shift (p : Perm G) (a : G) : Perm G := p * Equiv.mulLeft a * p⁻¹

@[simp] theorem shift_apply (p : Perm G) (a x : G) : shift p a (p x) = p (a * x) := by
  simp [shift]

def regular (p : Perm G) : Subgroup (Perm G) where
  carrier := {k | ∃ a : G, ∀ x, k (p x) = p (a * x)}
  one_mem' := ⟨1, fun x => by simp⟩
  mul_mem' := by
    rintro k l ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a*b, fun x => by rw [Perm.mul_apply, hb, ha, mul_assoc]⟩
  inv_mem' := by
    rintro k ⟨a, ha⟩
    exact ⟨a⁻¹, fun x => k.injective (by rw [ha]; simp)⟩

lemma shift_mem (p : Perm G) (a : G) : shift p a ∈ regular p :=
  ⟨a, shift_apply p a⟩

lemma shift_unique (p : Perm G) (a : G) {k : Perm G}
    (hk : k ∈ regular p) (h : k (p 1) = p a) : k = shift p a := by
  obtain ⟨b, hb⟩ := hk
  rw [hb, mul_one] at h
  have ba := p.injective h
  subst b
  ext x
  obtain ⟨y, rfl⟩ := p.surjective x
  rw [hb, shift_apply]

/-- Every vertex is reached from p(1) by exactly one element of the regular subgroup. -/
theorem regular_action (p : Perm G) (y : G) :
    ∃! k : Perm G, k ∈ regular p ∧ k (p 1) = y := by
  obtain ⟨a, rfl⟩ := p.surjective y
  exact ⟨shift p a, ⟨shift_mem p a, by simp⟩, fun _ h => shift_unique p a h.1 h.2⟩

def joint (p q : Perm G) : Subgroup (Perm G) := regular p ⊔ regular q

/-- Left composition by k conjugates the regular action by k. -/
lemma regular_comp (k q r : Perm G) :
    r ∈ regular (k*q) ↔ k⁻¹ * r * k ∈ regular q := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun x => ?_⟩
    simp only [Perm.mul_apply] at h ⊢
    rw [h]; simp
  · rintro ⟨a, h⟩
    refine ⟨a, fun x => ?_⟩
    simp only [Perm.mul_apply] at h ⊢
    simpa using congrArg k (h x)

lemma joint_comp_le {p q k : Perm G} (hk : k ∈ joint p q) :
    joint p (k*q) ≤ joint p q := by
  refine sup_le le_sup_left ?_
  intro r hr
  have hm : k⁻¹ * r * k ∈ joint p q :=
    (show regular q ≤ joint p q from le_sup_right) ((regular_comp k q r).mp hr)
  simpa [mul_assoc] using (joint p q).mul_mem ((joint p q).mul_mem hk hm)
    ((joint p q).inv_mem hk)

/-- Invariably generating, ordered, nonconjugate regular subgroups. -/
def Eligible (p q : Perm G) : Prop :=
  ∀ k ∈ joint p q, joint p (k*q) = joint p q ∧ regular p ≠ regular (k*q)

/-- A graph X on the common vertex set in coordinates p. -/
def Labels (X : SimpleGraph G) (p : Perm G) (S : Connection G) : Prop :=
  ∀ x y, X.Adj (p x) (p y) ↔ (cayley S).Adj x y

def symmetry (X : SimpleGraph G) : Subgroup (Perm G) where
  carrier := {k | ∀ x y, X.Adj (k x) (k y) ↔ X.Adj x y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro k l hk hl x y
    exact (hk (l x) (l y)).trans (hl x y)
  inv_mem' := by
    intro k hk x y
    simpa using (hk (k⁻¹ x) (k⁻¹ y)).symm

variable {X : SimpleGraph G} {p q : Perm G} {S T : Connection G}

lemma Labels.regular_le (h : Labels X p S) : regular p ≤ symmetry X := by
  rintro k ⟨a, ha⟩ x y
  obtain ⟨x, rfl⟩ := p.surjective x
  obtain ⟨y, rfl⟩ := p.surjective y
  rw [ha, ha, h, h]
  simp [cayley, mul_assoc]

lemma Labels.joint_le (hs : Labels X p S) (ht : Labels X q T) : joint p q ≤ symmetry X :=
  sup_le hs.regular_le ht.regular_le

lemma Labels.comp (ht : Labels X q T) {k : Perm G} (hk : k ∈ symmetry X) :
    Labels X (k*q) T :=
  fun x y => (hk (q x) (q y)).trans (ht x y)

def Labels.iso (hs : Labels X p S) (ht : Labels X q T) : cayley S ≃g cayley T where
  toEquiv := p.trans q.symm
  map_rel_iff' := by
    intro x y
    change (cayley T).Adj (q.symm (p x)) (q.symm (p y)) ↔ _
    rw [← ht, q.apply_symm_apply, q.apply_symm_apply, hs]

/-- If the regular subgroups coincide, the change of label is affine.
Normalizing by the image of 1 gives an automorphism carrying S to T. -/
lemma transport_of_regular_eq (hs : Labels X p S) (ht : Labels X q T)
    (he : regular p = regular q) :
    ∃ e : G ≃* G, ∀ g, g ∈ S.carrier ↔ e g ∈ T.carrier := by
  let b := p.trans q.symm
  have mul : ∀ a x, b (a*x) = b a * (b 1)⁻¹ * b x := by
    intro a x
    have hh := shift_mem p a
    rw [he] at hh
    obtain ⟨c, hc⟩ := hh
    have H (y : G) : b (a*y) = c * b y := by
      apply q.injective
      rw [← hc]
      simp [b]
    have ha := H 1
    rw [mul_one] at ha
    rw [H, ha, mul_inv_cancel_right]
  let e : G ≃* G := {
    toEquiv := b.trans (Equiv.mulLeft (b 1)⁻¹)
    map_mul' := by
      intro a x
      change (b 1)⁻¹ * b (a*x) = (b 1)⁻¹ * b a * ((b 1)⁻¹ * b x)
      rw [mul]
      simp only [mul_assoc] }
  refine ⟨e, fun g => ?_⟩
  have h := (hs.iso ht).map_adj_iff (v := 1) (w := g)
  change ((b 1)⁻¹ * b g ∈ T.carrier ↔ (1 : G)⁻¹ * g ∈ S.carrier) at h
  rw [inv_one, one_mul] at h
  exact h.symm

variable [Fintype G]

/-- A witness to any failure can be taken with invariable generation and
nonconjugate factors. Minimality is among labels for the *same* graph and sets. -/
theorem minimal_labels (e : cayley S ≃g cayley T)
    (hne : ¬ ∃ a : G ≃* G, ∀ g, g ∈ S.carrier ↔ a g ∈ T.carrier) :
    ∃ q : Perm G, Labels (cayley S) q T ∧ Eligible 1 q := by
  let p : Perm G := 1
  have hp : Labels (cayley S) p S := fun _ _ => Iff.rfl
  let U := {q : Perm G | Labels (cayley S) q T}
  have hu : U.Nonempty := ⟨e.symm.toEquiv, fun _ _ => e.symm.map_adj_iff⟩
  obtain ⟨q, hq, hmin⟩ := U.toFinite.exists_minimalFor (joint p) U hu
  change Labels (cayley S) q T at hq
  refine ⟨q, hq, fun k hk => ?_⟩
  have hl := hq.comp (hp.joint_le hq hk)
  refine ⟨le_antisymm (joint_comp_le hk) (hmin hl (joint_comp_le hk)), fun h => ?_⟩
  exact hne (transport_of_regular_eq hp hl h)

end Babai
