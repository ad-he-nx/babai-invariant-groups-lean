module

public import Babai.Criterion

@[expose] public section

/-!
# Babai invariance for undirected Cayley graphs

We write a graph isomorphism as a bijection preserving adjacency in both
directions. Theorem statement_iff identifies this formulation with the
one using SimpleGraph.Iso.
-/
open CategoryTheory
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

/-- The set of character sums in degree d, expressed in terms of traces. -/
def M [Fintype G] (S : Set G) (d : ℕ) : Set ℂ :=
  {z | ∃ V : FDRep ℂ G, Simple V ∧ Module.finrank ℂ V = d ∧
    ∑ g ∈ S.toFinset, LinearMap.trace ℂ V (V.ρ g) = z}

/-- Babai invariance for undirected Cayley graphs. The sets may be empty or fail to generate the group. -/
def IsBabaiInvariant (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ S T : Set G, 1 ∉ S → 1 ∉ T →
    (∀ g ∈ S, g⁻¹ ∈ S) → (∀ g ∈ T, g⁻¹ ∈ T) →
    (∃ f : G ≃ G, ∀ x y, x⁻¹ * y ∈ S ↔ (f x)⁻¹ * f y ∈ T) →
    ∀ d : ℕ, 0 < d → M S d = M T d

lemma simple_dim_pos (V : FDRep ℂ G) [Simple V] : 0 < Module.finrank ℂ V := by
  apply Module.finrank_pos_iff.mpr
  by_contra hn
  have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hn
  apply id_nonzero V
  ext x
  exact @Subsingleton.elim V hsub _ _

variable [Fintype G]

lemma M_zero (S : Set G) : M S 0 = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨V, hV, hd, _⟩
  exact (simple_dim_pos V).ne' hd

lemma trace_sum (V : FDRep ℂ G) (S : Connection G) (χ : Irr G)
    (h : V.character = χ.val) :
    ∑ g ∈ S.carrier.toFinset, LinearMap.trace ℂ V (V.ρ g) = charSum S χ := by
  change (∑ g ∈ S.carrier.toFinset, V.character g) = _
  rw [h]
  have he : S.carrier.toFinset = Finset.univ.filter (· ∈ S.carrier) := by ext; simp
  rw [he, Finset.sum_filter]
  rfl

theorem M_eq (S : Connection G) (d : ℕ) : M S.carrier d = sums S d := by
  ext z
  constructor
  · rintro ⟨V, hs, hd, rfl⟩
    let χ : Irr G := ⟨V.character, V, hs, rfl⟩
    exact ⟨χ, by change V.character 1 = _; rw [FDRep.char_one, hd], (trace_sum V S χ rfl).symm⟩
  · rintro ⟨χ, hd, rfl⟩
    obtain ⟨V, hs, he⟩ := χ.property
    rw [← he, FDRep.char_one] at hd
    exact ⟨V, hs, Nat.cast_injective (R := ℂ) hd, trace_sum V S χ he⟩

theorem statement_iff : IsBabaiInvariant G ↔ BI G := by
  constructor
  · rintro h S T ⟨e⟩ d
    rw [← M_eq, ← M_eq]
    by_cases hd : d = 0
    · simp [hd, M_zero]
    exact h _ _ S.one_not T.one_not (fun _ hg => S.inv_mem hg)
      (fun _ hg => T.inv_mem hg) ⟨e.toEquiv, fun _ _ => e.map_adj_iff.symm⟩ d
      (Nat.pos_of_ne_zero hd)
  · rintro h S T hs ht hsi hti ⟨f, hf⟩ d _
    let A : Connection G := ⟨S, hs, fun {g} => hsi g⟩
    let B : Connection G := ⟨T, ht, fun {g} => hti g⟩
    let e : cayley A ≃g cayley B := ⟨f, fun {x y} => (hf x y).symm⟩
    exact (M_eq A d).trans ((h A B ⟨e⟩ d).trans (M_eq B d).symm)

/-- The criterion in terms of regular permutation subgroups. -/
theorem isBabaiInvariant_iff_orbital_criterion (G : Type) [Group G] [Fintype G] : IsBabaiInvariant G ↔ Criterion G :=
  statement_iff.trans bi_iff_criterion

end Babai
