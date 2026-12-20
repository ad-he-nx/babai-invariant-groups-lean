module

public import Babai.Normalized
public import Mathlib.GroupTheory.Complement

@[expose] public section

/-!
# Exact factorizations in the permutation model

For each candidate, both copies of G complement the same point stabilizer
in their join. The stabilizer is core-free. The unordered orbits used in
the coefficient test are the inverse-paired stabilizer double cosets.
-/
open Equiv MulAction
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G] {K : Subgroup (Perm G)} {p q : Perm G}

def shiftHom (p : Perm G) : G →* regular p where
  toFun g := ⟨shift p g, shift_mem p g⟩
  map_one' := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨y, rfl⟩ := p.surjective x
    change shift p 1 (p y) = p y
    simp
  map_mul' a b := by
    apply Subtype.ext
    apply Perm.ext
    intro x
    obtain ⟨y, rfl⟩ := p.surjective x
    change shift p (a*b) (p y) = shift p a (shift p b (p y))
    simp [mul_assoc]

def regularEquiv (p : Perm G) : G ≃* regular p := by
  apply MulEquiv.ofBijective (shiftHom p)
  constructor
  · intro a b h
    have H := congrArg (fun k : regular p => k.val (p 1)) h
    change shift p a (p 1) = shift p b (p 1) at H
    simpa using H
  · rintro ⟨k, hk⟩
    obtain ⟨g, hg⟩ := hk
    exact ⟨g, Subtype.ext (shift_unique p g ⟨g, hg⟩ (by rw [hg, mul_one])).symm⟩

abbrev point (K : Subgroup (Perm G)) := stabilizer K (1 : G)

def copyEquiv (hp : regular p ≤ K) : G ≃* (regular p).subgroupOf K :=
  (regularEquiv p).trans (Subgroup.subgroupOfEquivOfLe hp).symm

theorem exact_factor (hp : regular p ≤ K) (hp1 : p 1 = 1) :
    ((regular p).subgroupOf K).IsComplement' (point K) := by
  apply Subgroup.isComplement'_stabilizer
  · intro k hk
    apply Subtype.ext
    apply Subtype.ext
    change k.val.val (1 : G) = 1 at hk
    exact (regular_action p 1).unique
      ⟨k.property, by rw [hp1, hk]⟩ ⟨(regular p).one_mem, hp1⟩
  · intro k
    let x := p.symm (k.val 1)
    refine ⟨⟨⟨shift p x⁻¹, hp (shift_mem _ _)⟩, shift_mem _ _⟩, ?_⟩
    change shift p x⁻¹ (k.val 1) = 1
    have hx : k.val 1 = p x := (p.apply_symm_apply _).symm
    rw [hx, shift_apply, inv_mul_cancel, hp1]

theorem point_core_free (hp : regular p ≤ K) (hp1 : p 1 = 1) :
    (point K).normalCore = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro k hk
  apply Subtype.ext
  apply Perm.ext
  intro x
  obtain ⟨a, rfl⟩ := p.surjective x
  let r : K := ⟨shift p a, hp (shift_mem p a)⟩
  have hr : r.val 1 = p a := by
    change shift p a 1 = p a
    simpa [hp1] using shift_apply p a 1
  have H := hk r⁻¹
  rw [inv_inv] at H
  change r.val⁻¹ (k.val (r.val 1)) = 1 at H
  apply_fun r.val at H
  simpa [hr] using H

theorem simultaneous (q : Perm G) (hq : q 1 = 1) :
    let K := joint 1 q
    let L := point K
    L.normalCore = ⊥ ∧ L.index = Nat.card G ∧
    ((regular 1).subgroupOf K).IsComplement' L ∧ ((regular q).subgroupOf K).IsComplement' L ∧
    Nonempty (G ≃* (regular 1).subgroupOf K) ∧ Nonempty (G ≃* (regular q).subgroupOf K) := by
  have h : regular 1 ≤ joint (1 : Perm G) q := le_sup_left
  have h' : regular q ≤ joint (1 : Perm G) q := le_sup_right
  exact ⟨point_core_free h rfl, (exact_factor h rfl).index_eq_card.trans
    (Nat.card_congr (copyEquiv h).toEquiv.symm), exact_factor h rfl,
    exact_factor h' hq, ⟨copyEquiv h⟩, ⟨copyEquiv h'⟩⟩

/-- Membership of y in the double coset L x L. -/
def double (K : Subgroup (Perm G)) (x y : K) : Prop :=
  ∃ a ∈ point K, ∃ b ∈ point K, y = a*x*b

omit [Group G] in
lemma orbit_hit {x y u v : G} :
    (u,v) ∈ orbit K x y ↔ orbit K u v = orbit K x y := by
  constructor
  · rintro ⟨k, hk, h | h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact orbit_move hk x y
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact (orbit_move hk y x).trans (orbit_comm K y x)
  · intro h
    rw [← h]
    exact ⟨1, K.one_mem, Or.inl rfl⟩

lemma double_iff (x y : K) :
    double K x y ↔ ∃ a : K, a.val 1 = 1 ∧ a.val (x.val 1) = y.val 1 := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    change b.val 1 = 1 at hb
    exact ⟨a, ha, by simp [hb]⟩
  · rintro ⟨a, ha, he⟩
    refine ⟨a, ha, (a*x)⁻¹*y, ?_, (mul_inv_cancel_left _ _).symm⟩
    change (a.val * x.val)⁻¹ (y.val 1) = 1
    rw [← he]
    exact (a.val * x.val).symm_apply_apply 1

theorem orbit_eq_iff_double (x y : K) :
    orbit K 1 (y.val 1) = orbit K 1 (x.val 1) ↔ double K x y ∨ double K x⁻¹ y := by
  rw [← orbit_hit, double_iff, double_iff]
  constructor
  · rintro ⟨k, hk, h | h⟩
    · exact Or.inl ⟨⟨k,hk⟩, (Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
    · have h1 := (Prod.mk.inj h).1.symm
      have h2 := (Prod.mk.inj h).2.symm
      exact Or.inr ⟨(⟨k,hk⟩ : K)*x, h1, by simpa using h2⟩
  · rintro (⟨a, ha, he⟩ | ⟨a, ha, he⟩)
    · exact ⟨a.val, a.property, Or.inl (Prod.ext ha.symm he.symm)⟩
    · exact ⟨(a*x⁻¹).val, (a*x⁻¹).property, Or.inr (Prod.ext (by simp [ha]) he.symm)⟩

end Babai
