module

public import Babai.Transport

@[expose] public section

/-!
# Removing the principal character

Equality of sets on complementary graphs detects any collision with the valency.
-/
open CategoryTheory CategoryTheory.Limits
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

theorem trivial_simple :
    Simple (FDRep.of (Representation.trivial ℂ G ℂ)) := by
  let : (Action.forget (FGModuleCat ℂ) G).ReflectsIsomorphisms := by
    constructor
    intro A B f hf
    change IsIso f.hom at hf
    let i : A ≅ B := Action.mkIso (asIso f.hom) (fun g => f.comm g)
    exact (show IsIso i.hom by infer_instance)
  apply reflect_simple (Action.forget (FGModuleCat ℂ) G)
  apply reflect_simple (forget₂ (FGModuleCat ℂ) (ModuleCat ℂ))
  change Simple (ModuleCat.of ℂ ℂ)
  infer_instance

def principal (G : Type) [Group G] : Irr G :=
  ⟨fun _ => 1, FDRep.of (Representation.trivial ℂ G ℂ), trivial_simple, by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    simp⟩

@[simp] lemma principal_apply (g : G) : principal G g = 1 := rfl

def complement (S : Connection G) : Connection G where
  carrier := {g | g ≠ 1 ∧ g ∉ S.carrier}
  one_not := fun h => h.1 rfl
  inv_mem {g} h := ⟨inv_ne_one.mpr h.1, fun h' => h.2 (by simpa using S.inv_mem h')⟩

lemma compl_adj (S : Connection G) (x y : G) :
    (cayley (complement S)).Adj x y ↔ x ≠ y ∧ ¬(cayley S).Adj x y := by
  change (x⁻¹ * y ≠ 1 ∧ x⁻¹ * y ∉ S.carrier) ↔ _
  simp [cayley, inv_mul_eq_one]

def compl_iso {S T : Connection G} (e : cayley S ≃g cayley T) :
    cayley (complement S) ≃g cayley (complement T) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (cayley (complement T)).Adj (e x) (e y) ↔ _
    rw [compl_adj, compl_adj, e.map_adj_iff, e.injective.ne_iff]

variable [Fintype G]

lemma nonprincipal_total (χ : Irr G) (h : χ ≠ principal G) : ∑ g, χ g = 0 := by
  have H := extract_char (principal G) χ
  rw [ite_eq_right h] at H
  have nz : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simpa [extract, nz] using H

lemma compl_sum (S : Connection G) (χ : Irr G) (h : χ ≠ principal G) :
    charSum (complement S) χ = -χ 1 - charSum S χ := by
  have H : charSum (complement S) χ + charSum S χ + χ 1 = ∑ g, χ g := by
    unfold charSum
    rw [← Finset.sum_add_distrib, ← Fintype.sum_ite_eq (1 : G) (fun g => χ g),
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    by_cases h1 : g = 1
    · subst g
      simp [complement, S.one_not]
    · by_cases hg : g ∈ S.carrier <;> simp [complement, h1, Ne.symm h1, hg]
  rw [nonprincipal_total χ h] at H
  exact eq_sub_iff_add_eq.mpr (eq_neg_of_add_eq_zero_left H)

def valency (S : Connection G) : ℕ := (Finset.univ.filter (· ∈ S.carrier)).card

lemma principal_sum (S : Connection G) : charSum S (principal G) = (valency S : ℂ) := by
  simp [charSum, valency]

lemma valency_sum_iso {S T : Connection G} (e : cayley S ≃g cayley T) :
    charSum S (principal G) = charSum T (principal G) := by
  apply Fintype.sum_equiv (e.toEquiv.trans (Equiv.mulLeft (e 1)⁻¹))
  intro g
  have h : (e 1)⁻¹ * e g ∈ T.carrier ↔ g ∈ S.carrier := by
    simpa [cayley] using (e.map_adj_iff (v := 1) (w := g))
  change _ = if (e 1)⁻¹ * e g ∈ T.carrier then 1 else 0
  simp [h]

/-- Rows of a given degree, with the principal row removed. -/
abbrev Row (G : Type) [Group G] (d : ℕ) :=
  {χ : Irr G // χ 1 = (d : ℂ) ∧ χ ≠ principal G}

def reduced (S : Connection G) (d : ℕ) : Set ℂ :=
  Set.range (fun χ : Row G d => charSum S χ.val)

lemma reduced_subset_of_bi (h : BI G) {S T : Connection G}
    (e : cayley S ≃g cayley T) (d : ℕ) : reduced S d ⊆ reduced T d := by
  rintro z ⟨χ, rfl⟩
  obtain ⟨ψ, hψ, he⟩ := (show charSum S χ.val ∈ sums T d by
    rw [← h S T ⟨e⟩ d]
    exact ⟨χ.val, χ.property.1, rfl⟩)
  by_cases hp : ψ = principal G
  · subst ψ
    obtain ⟨θ, hθ, ht⟩ := (show charSum (complement S) χ.val ∈ sums (complement T) d by
      rw [← h _ _ ⟨compl_iso e⟩ d]
      exact ⟨χ.val, χ.property.1, rfl⟩)
    rw [compl_sum S _ χ.property.2, χ.property.1] at ht
    have hn : θ ≠ principal G := by
      intro hp'
      subst θ
      rw [← he, ← hψ, principal_apply, principal_sum, principal_sum] at ht
      have hh : ((valency (complement T) + 1 + valency T : ℕ) : ℂ) = 0 := by
        push_cast
        rw [ht]
        ring
      exact (Nat.ne_of_gt (by omega : 0 < valency (complement T) + 1 + valency T))
        (by exact_mod_cast hh)
    rw [compl_sum T _ hn, hθ] at ht
    exact ⟨⟨θ, hθ, hn⟩, sub_right_injective ht⟩
  · exact ⟨⟨ψ, hψ, hp⟩, he⟩

theorem bi_iff_reduced : BI G ↔ ∀ (S T : Connection G),
    Nonempty (cayley S ≃g cayley T) → ∀ d, reduced S d ⊆ reduced T d := by
  refine ⟨fun h _ _ ⟨e⟩ => reduced_subset_of_bi h e, fun h => ?_⟩
  have sub : ∀ (S T : Connection G), (cayley S ≃g cayley T) → ∀ d,
      sums S d ⊆ sums T d := by
    rintro S T e d z ⟨χ, hd, rfl⟩
    by_cases hp : χ = principal G
    · subst χ
      exact ⟨principal G, hd, (valency_sum_iso e).symm⟩
    · obtain ⟨ψ, he⟩ := h S T ⟨e⟩ d (show charSum S χ ∈ reduced S d from ⟨⟨χ, hd, hp⟩, rfl⟩)
      exact ⟨ψ.val, ψ.property.1, he⟩
  rintro S T ⟨e⟩ d
  exact Set.Subset.antisymm (sub S T e d) (sub T S e.symm d)

end Babai
