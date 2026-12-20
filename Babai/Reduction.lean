module

public import Babai.Principal
public import Babai.Orbit

@[expose] public section

/-! # Comparing two regular actions on the same graph -/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G] [Fintype G]

lemma reduced_transport {S T : Connection G}
    (e : G ≃* G) (h : ∀ g, g ∈ S.carrier ↔ e g ∈ T.carrier) (d : ℕ) :
    reduced S d ⊆ reduced T d := by
  rintro z ⟨χ, rfl⟩
  have hn : χ.val.comp e.symm ≠ principal G := by
    intro he
    apply χ.property.2
    apply Subtype.ext
    funext g
    have H := congrArg (fun ψ : Irr G => ψ (e g)) he
    change χ.val (e.symm (e g)) = 1 at H
    rwa [e.symm_apply_apply] at H
  have hd : χ.val.comp e.symm 1 = (d : ℂ) := by
    change χ.val (e.symm 1) = _
    rw [map_one, χ.property.1]
  refine ⟨⟨χ.val.comp e.symm, hd, hn⟩, ?_⟩
  symm
  apply Fintype.sum_equiv e.toEquiv
  intro g
  change (if g ∈ S.carrier then χ.val g else 0) =
    if e g ∈ T.carrier then χ.val (e.symm (e g)) else 0
  simp only [h, e.symm_apply_apply]

def OrbitalProperty (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ (p q : Perm G), Eligible p q → ∀ (d : ℕ) (s : Colour (joint p q) → Bool),
    reduced (connection (p := p) (K := joint p q) le_sup_left s) d ⊆
      reduced (connection (p := q) (K := joint p q) le_sup_right s) d

theorem bi_iff_orbital : BI G ↔ OrbitalProperty G := by
  rw [bi_iff_reduced]
  constructor
  · intro h p q _ d s
    exact h _ _ ⟨(union_labels le_sup_left s).iso (union_labels le_sup_right s)⟩ d
  · rintro h S T ⟨e⟩ d
    by_cases htr : ∃ a : G ≃* G, ∀ g, g ∈ S.carrier ↔ a g ∈ T.carrier
    · obtain ⟨a, ha⟩ := htr
      exact reduced_transport a ha d
    obtain ⟨q, ht, he⟩ := minimal_labels e htr
    let p : Perm G := 1
    have hs : Labels (cayley S) p S := fun _ _ => Iff.rfl
    have sub := h p q he d (flags _ (cayley S))
    rw [recover (K := joint p q) hs le_sup_left (hs.joint_le ht), recover (K := joint p q) ht le_sup_right (hs.joint_le ht)] at sub
    exact sub

end Babai
