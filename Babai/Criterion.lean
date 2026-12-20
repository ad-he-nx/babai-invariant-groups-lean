module

public import Babai.Reduction
public import Babai.Coefficients

@[expose] public section

/-!
# The classification criterion

A character profile records its totals on the orbits of unordered pairs
for one labelling. Taking the image counts each profile once.
-/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G] [Fintype G]

def weight (K : Subgroup (Perm G)) (p : Perm G) (χ : Irr G) (t : Colour K) : ℂ :=
  ∑ g : G, if hg : g ≠ 1 then (if tag K p g hg = t then χ g else 0) else 0

abbrev Profile (K : Subgroup (Perm G)) (p : Perm G) (d : ℕ) :=
  ↥(Set.range (fun χ : Row G d => weight K p χ.val))

lemma card_profile_le (K : Subgroup (Perm G)) (p : Perm G) (d : ℕ) :
    Fintype.card (Profile K p d) ≤ Fintype.card G :=
  (Fintype.card_range_le (fun χ : Row G d => weight K p χ.val)).trans
    ((Fintype.card_subtype_le _).trans card_irr_le)

variable {K : Subgroup (Perm G)} {p q : Perm G} {d : ℕ}

lemma linear_weight (hp : regular p ≤ K) (χ : Row G d) (s : Colour K → Bool) :
    Walsh.linear (weight K p χ.val) s =
      2 * charSum (connection hp s) χ.val + (d : ℂ) := by
  unfold Walsh.linear weight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  let S := connection hp s
  calc
    _ = ∑ g : G, (2 * (if g ∈ S.carrier then χ.val g else 0) - χ.val g +
        (if (1 : G) = g then χ.val g else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : g = 1
      · subst g
        simp [S.one_not]
      · have he := mem_connection hp s g hg
        change g ∈ S.carrier ↔ _ at he
        simp only [dite_eq_left hg, ite_eq_right (Ne.symm hg), ite_mul, zero_mul,
          Fintype.sum_ite_eq, he]
        cases s (tag K p g hg) <;> simp [Walsh.sign]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        nonprincipal_total _ χ.property.2, sub_zero, Fintype.sum_ite_eq, χ.property.1]
      rfl

def differences (q : Perm G) (d : ℕ) (u : Colour K → ℂ) (v : Profile K q d) :
    Colour K → ℂ := fun t => u t - v.val t

def LocalTest (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) : Prop :=
  ∀ u : Profile K p d, Walsh.Test (differences q d u.val)

lemma linear_differences (hp : regular p ≤ K) (hq : regular q ≤ K)
    (χ ψ : Row G d) (s : Colour K → Bool) :
    Walsh.linear (fun t => weight K p χ.val t - weight K q ψ.val t) s = 0 ↔
      charSum (connection hq s) ψ.val = charSum (connection hp s) χ.val := by
  simp only [Walsh.linear, sub_mul, Finset.sum_sub_distrib]
  change Walsh.linear (weight K p χ.val) s - Walsh.linear (weight K q ψ.val) s = 0 ↔ _
  rw [linear_weight hp χ, linear_weight hq ψ, sub_eq_zero, add_left_inj,
    mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0), eq_comm]

theorem local_iff (hp : regular p ≤ K) (hq : regular q ≤ K) (d : ℕ) :
    LocalTest K p q d ↔ ∀ s : Colour K → Bool,
      reduced (connection hp s) d ⊆ reduced (connection hq s) d := by
  constructor
  · rintro h s z ⟨χ, rfl⟩
    let u : Profile K p d := ⟨_, χ, rfl⟩
    obtain ⟨⟨_, ψ, rfl⟩, he⟩ := (Walsh.test_iff _).mp (h u) s
    exact ⟨ψ, (linear_differences hp hq χ ψ s).mp he⟩
  · rintro h ⟨_, χ, rfl⟩
    apply (Walsh.test_iff _).mpr
    intro s
    obtain ⟨ψ, he⟩ := h s (show charSum (connection hp s) χ.val ∈
      reduced (connection hp s) d from ⟨χ, rfl⟩)
    exact ⟨⟨_, ψ, rfl⟩, (linear_differences hp hq χ ψ s).mpr he⟩

/-- Only degrees occurring in the character table are needed. -/
def degrees (G : Type) [Group G] [Fintype G] : Finset ℕ :=
  Finset.univ.image (fun χ : Irr G => Classical.choose χ.degree)

lemma degree_mem (χ : Row G d) : d ∈ degrees G := by
  refine Finset.mem_image.mpr ⟨χ.val, Finset.mem_univ _, ?_⟩
  exact Nat.cast_injective (R := ℂ) ((Classical.choose_spec χ.val.degree).symm.trans χ.property.1)

/-- The group-theoretic test involves only permutation groups, orbit
totals of character rows, and finite coefficient recurrences. -/
def Criterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ p q : Perm G, Eligible p q → ∀ d ∈ degrees G, LocalTest (joint p q) p q d

/-- Classification of all finite BI-groups by orbital coefficients. -/
theorem bi_iff_criterion : BI G ↔ Criterion G := by
  rw [bi_iff_orbital]
  constructor
  · exact fun h p q he d _ =>
      (local_iff (K := joint p q) le_sup_left le_sup_right d).mpr (h p q he d)
  · intro h p q he d
    apply (local_iff (K := joint p q) le_sup_left le_sup_right d).mp
    rintro ⟨_, χ, rfl⟩
    exact h p q he d (degree_mem χ) ⟨_, χ, rfl⟩

end Babai
