module

public import Babai.Statement

@[expose] public section

/-!
# It suffices to vary a single permutation fixing the identity

Make the first regular representation standard, then move the origin of
the second by an element of the generated subgroup. This avoids traversing
all ordered pairs of labellings.
-/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

lemma Eligible.move {p q k : Perm G} (h : Eligible p q) (hk : k ∈ joint p q) :
    Eligible p (k*q) := by
  intro l hl
  have he := (h k hk).1
  rw [he] at hl
  rw [he, ← mul_assoc]
  exact h _ ((joint p q).mul_mem hl hk)

variable [Fintype G]

def NormalizedCriterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ q : Perm G, q 1 = 1 → Eligible 1 q →
    ∀ d ∈ degrees G, LocalTest (joint 1 q) 1 q d

theorem isBabaiInvariant_iff_normalized_criterion (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ NormalizedCriterion G := by
  constructor
  · intro h q _ he
    exact (isBabaiInvariant_iff_orbital_criterion G).mp h _ _ he
  rw [statement_iff, bi_iff_reduced]
  rintro h S T ⟨e⟩ d
  by_cases htr : ∃ a : G ≃* G, ∀ g, g ∈ S.carrier ↔ a g ∈ T.carrier
  · obtain ⟨a, ha⟩ := htr
    exact reduced_transport a ha d
  obtain ⟨q, ht, he⟩ := minimal_labels e htr
  have hs : Labels (cayley S) 1 S := fun _ _ => Iff.rfl
  let k := shift q (q.symm 1)
  have hk : k ∈ joint 1 q :=
    (show regular q ≤ joint 1 q from le_sup_right) (shift_mem _ _)
  let r := k*q
  have hr : r 1 = 1 := by simp [r, k]
  have hl : Labels (cayley S) r T := ht.comp (hs.joint_le ht hk)
  by_cases hd : d ∈ degrees G
  · have H := h r hr (he.move hk) d hd
    have H' := (local_iff (K := joint 1 r) le_sup_left le_sup_right d).mp H
      (flags _ (cayley S))
    rw [recover (K := joint 1 r) hs le_sup_left (hs.joint_le hl),
      recover (K := joint 1 r) hl le_sup_right (hs.joint_le hl)] at H'
    exact H'
  · rintro z ⟨χ, _⟩
    exact (hd (degree_mem χ)).elim

/-- A missing character sum has a certificate at one degree, one profile,
and a support of the prescribed parity and bounded size. -/
theorem not_babaiInvariant_iff_nonzero_coefficient (G : Type) [Group G] [Fintype G] :
    ¬ IsBabaiInvariant G ↔
      ∃ (q : Perm G), q 1 = 1 ∧ Eligible 1 q ∧
        ∃ d ∈ degrees G, ∃ u : Profile (joint 1 q) 1 d,
          ∃ U : Finset (Colour (joint 1 q)),
            Walsh.Relevant (Fintype.card (Profile (joint 1 q) q d)) U ∧
            Walsh.coeff (differences q d u.val) Finset.univ.toList U ≠ 0 := by
  rw [isBabaiInvariant_iff_normalized_criterion]
  unfold NormalizedCriterion LocalTest Walsh.Test
  push Not
  rfl

end Babai
