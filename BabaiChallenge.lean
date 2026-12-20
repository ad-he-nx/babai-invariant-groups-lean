module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.GroupTheory.Complement

/-!
# Babai invariant groups

For an undirected Cayley graph, fix the dimension and form the set of sums
of irreducible characters on its connection set. Which groups preserve
these sets under arbitrary graph isomorphisms? Theorem 7.1 of
[A characterization of Babai invariant groups](https://zenodo.org/records/25377265)
gives a coefficient test. The five statements at the end use no structural
assumptions on the finite group. The auxiliary proofs here construct the
finite character index and the trivial character using Mathlib alone.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G H : Type} [Group G] [Group H]

/-- Trace sums over S for the simple complex representations of dimension d. Repetitions count once. -/
def M [Fintype G] (S : Set G) (d : ℕ) : Set ℂ :=
  {z | ∃ V : FDRep ℂ G, Simple V ∧ Module.finrank ℂ V = d ∧
    ∑ g ∈ S.toFinset, LinearMap.trace ℂ V (V.ρ g) = z}

/-- Every adjacency-preserving bijection in both directions preserves all positive-degree sets.
The connection sets exclude the identity, are closed under inversion and need not generate G. -/
def IsBabaiInvariant (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ S T : Set G, 1 ∉ S → 1 ∉ T →
    (∀ g ∈ S, g⁻¹ ∈ S) → (∀ g ∈ T, g⁻¹ ∈ T) →
    (∃ f : G ≃ G, ∀ x y, x⁻¹ * y ∈ S ↔ (f x)⁻¹ * f y ∈ T) →
    ∀ d : ℕ, 0 < d → M S d = M T d

/-- Ordinary irreducible characters identified by their values. -/
def Irr (G : Type) [Group G] := {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}
instance : CoeFun (Irr G) (fun _ => G → ℂ) := ⟨fun χ => χ.val⟩

lemma Irr.degree (χ : Irr G) : ∃ d : ℕ, χ 1 = (d : ℂ) := by
  obtain ⟨V, _, hV⟩ := χ.property
  exact ⟨Module.finrank ℂ V, by rw [← hV, FDRep.char_one]⟩
variable [Fintype G]

/-- The character inner product against ψ, linear in the first variable. -/
def extract (ψ : Irr G) : (G → ℂ) →ₗ[ℂ] ℂ where
  toFun f := (Fintype.card G : ℂ)⁻¹ * ∑ g, f g * ψ g⁻¹
  map_add' f g := by simp [add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    rw [← Finset.mul_sum, mul_left_comm]

theorem extract_char (ψ χ : Irr G) :
    extract ψ χ.val = if χ = ψ then 1 else 0 := by
  let : Invertible (Fintype.card G : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast (Fintype.card_ne_zero (α := G)))
  obtain ⟨V, hV, hχ⟩ := χ.property
  change (Fintype.card G : ℂ)⁻¹ * ∑ g, χ g * ψ g⁻¹ = _
  rw [← invOf_eq_inv]
  by_cases e : χ = ψ
  · subst ψ
    rw [ite_eq_left rfl, ← hχ]
    simpa [smul_eq_mul, show Nonempty (V ≅ V) from ⟨Iso.refl V⟩] using FDRep.char_orthonormal V V
  · obtain ⟨W, hW, hψ⟩ := ψ.property
    have ne : ¬ Nonempty (V ≅ W) := fun h => h.elim fun i =>
      e (Subtype.ext (hχ.symm.trans ((FDRep.char_iso i).trans hψ)))
    rw [ite_eq_right e, ← hχ, ← hψ]
    simpa [ne, smul_eq_mul] using FDRep.char_orthonormal V W

theorem irr_independent : LinearIndependent ℂ (fun χ : Irr G => χ.val) := by
  rw [linearIndependent_iff']
  intro s f h i hi
  have eq := congrArg (extract i) h
  simpa [map_sum, map_smul, extract_char, hi] using eq

instance : Fintype (Irr G) := by
  letI : Finite (Irr G) := irr_independent.finite
  exact Fintype.ofFinite _

theorem reflect_simple {C D : Type*} [Category C] [Category D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] (F : C ⥤ D)
    [F.PreservesZeroMorphisms] [F.PreservesMonomorphisms]
    [F.ReflectsIsomorphisms] [F.Faithful] {V : C} (h : Simple (F.obj V)) :
    Simple V where
  mono_isIso_iff_nonzero {Y} f _ := by
    have H := Simple.mono_isIso_iff_nonzero (F.map f)
    rw [Ne, F.map_eq_zero_iff] at H
    exact ⟨fun _ => H.mp (by infer_instance),
      fun hf => by
        have := H.mpr hf
        exact isIso_of_reflects_iso f F⟩

omit [Fintype G] in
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

/-- Character of the trivial one-dimensional representation. -/
def principal (G : Type) [Group G] : Irr G :=
  ⟨fun _ => 1, FDRep.of (Representation.trivial ℂ G ℂ), trivial_simple, by
    funext g
    change LinearMap.trace ℂ ℂ 1 = 1
    simp⟩

/-- Nonprincipal irreducible characters of degree d. -/
abbrev Row (G : Type) [Group G] (d : ℕ) :=
  {χ : Irr G // χ 1 = (d : ℂ) ∧ χ ≠ principal G}

/-- The degrees which occur in the character table. -/
def degrees (G : Type) [Group G] [Fintype G] : Finset ℕ :=
  Finset.univ.image (fun χ : Irr G => Classical.choose χ.degree)

namespace Walsh
variable {I J : Type}

/-- Symmetric difference of a support with the singleton {i}. -/
def toggle (i : I) (U : Finset I) : Finset I := if i ∈ U then U.erase i else insert i U
variable [Fintype I]

/-- Coefficient of a support U in a product of linear forms, with each variable squaring to one. -/
def coeff (A : J → I → ℂ) : List J → Finset I → ℂ
  | [], U => if U = ∅ then 1 else 0
  | j :: l, U => ∑ i, A j i * coeff A l (toggle i U)

/-- The support size is bounded by the number of linear factors and has the same parity. -/
def Relevant (b : ℕ) (U : Finset I) : Prop :=
  U.card ≤ b ∧ U.card % 2 = b % 2
variable [Fintype J]

/-- All relevant coefficients of the product vanish. -/
def Test (A : J → I → ℂ) : Prop :=
  ∀ U : Finset I, Relevant (Fintype.card J) U →
    coeff A (Finset.univ : Finset J).toList U = 0

/-- Sum of the squared complex norms of the relevant coefficients. -/
def error (A : J → I → ℂ) : ℝ :=
  ∑ U ∈ (Finset.univ : Finset (Finset I)).filter (Relevant (Fintype.card J)),
    Complex.normSq (coeff A (Finset.univ : Finset J).toList U)

end Walsh

namespace Factors

/-- Membership of y in the double coset LxL. -/
def dc (L : Subgroup H) (x y : H) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, y = a*x*b

/-- The union of a double coset with its inverse. -/
def pair (L : Subgroup H) (x : H) : Set H :=
  {y | dc L x y ∨ dc L x⁻¹ y}

/-- Distinct inverse-paired double cosets, including L. -/
abbrev Bin (L : Subgroup H) := ↥(Set.range (pair L))

/-- The bin containing x. -/
def bin (L : Subgroup H) (x : H) : Bin L := ⟨pair L x, x, rfl⟩
variable [Fintype H]

/-- Sum of χ over nonidentity elements mapped to t by r. The L entry vanishes for a complement. -/
def totals (L : Subgroup H) (r : G →* H) (χ : Irr G) (t : Bin L) : ℂ :=
  ∑ g : G, if g ≠ 1 ∧ bin L (r g) = t then χ g else 0

/-- For each row on the first copy, take differences against all rows of the same degree on the second. -/
def Compare (L : Subgroup H) (r s : G →* H) (d : ℕ) : Prop :=
  ∀ χ : Row G d, Walsh.Test (fun (ψ : Row G d) (t : Bin L) =>
    totals L r χ.val t - totals L s ψ.val t)

end Factors
open Factors

/-- The two embedded copies of G complement the same core-free subgroup of index |G|.
The order bound comes from the faithful coset action. Both orders of every pair are tested. -/
def FactorCriterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ (H : Type) [Group H] [Fintype H], Fintype.card H ≤ (Fintype.card G).factorial →
    ∀ L : Subgroup H, L.normalCore = ⊥ → L.index = Fintype.card G →
    ∀ r s : G →* H, Function.Injective r → Function.Injective s →
    r.range.IsComplement' L → s.range.IsComplement' L →
    ∀ d ∈ degrees G, Compare L r s d

/-- Left regular subgroup in the labelling p. -/
def regular (p : Perm G) : Subgroup (Perm G) where
  carrier := {k | ∃ a : G, ∀ x, k (p x) = p (a * x)}
  one_mem' := ⟨1, fun x => by simp⟩
  mul_mem' := by
    rintro k l ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a*b, fun x => by rw [Perm.mul_apply, hb, ha, mul_assoc]⟩
  inv_mem' := by
    rintro k ⟨a, ha⟩
    exact ⟨a⁻¹, fun x => k.injective (by rw [ha]; simp)⟩

/-- Subgroup generated by both regular copies. -/
def joint (p q : Perm G) : Subgroup (Perm G) := regular p ⊔ regular q

/-- Conjugating the second subgroup inside the join preserves the join and never gives the first subgroup. -/
def Eligible (p q : Perm G) : Prop :=
  ∀ k ∈ joint p q, joint p (k*q) = joint p q ∧ regular p ≠ regular (k*q)

/-- The unordered pair orbit, represented by both orientations. -/
def orbit (K : Subgroup (Perm G)) (x y : G) : Set (G × G) :=
  {z | ∃ k ∈ K, z = (k x, k y) ∨ z = (k y, k x)}

/-- Orbits of distinct unordered pairs. -/
abbrev Colour (K : Subgroup (Perm G)) :=
  ↥(Set.range (fun z : {z : G × G // z.1 ≠ z.2} => orbit K z.val.1 z.val.2))

/-- Orbit containing the pair {x,y}. -/
def colour (K : Subgroup (Perm G)) (x y : G) (h : x ≠ y) : Colour K :=
  ⟨orbit K x y, ⟨⟨(x,y), h⟩, rfl⟩⟩

/-- Colour of the edge from the labelled identity to the labelled g. -/
def tag (K : Subgroup (Perm G)) (p : Perm G) (g : G) (hg : g ≠ 1) : Colour K :=
  colour K (p 1) (p g) (p.injective.ne hg.symm)

/-- Sum of a character on one colour at the labelled identity. -/
def weight (K : Subgroup (Perm G)) (p : Perm G) (χ : Irr G) (t : Colour K) : ℂ :=
  ∑ g : G, if hg : g ≠ 1 then (if tag K p g hg = t then χ g else 0) else 0

/-- Distinct vectors of orbital sums in degree d. Equal vectors count once. -/
abbrev Profile (K : Subgroup (Perm G)) (p : Perm G) (d : ℕ) :=
  ↥(Set.range (fun χ : Row G d => weight K p χ.val))
variable {K : Subgroup (Perm G)}

/-- Coordinate differences between u and a profile for q. -/
def differences (q : Perm G) (d : ℕ) (u : Colour K → ℂ) (v : Profile K q d) :
    Colour K → ℂ := fun t => u t - v.val t

/-- Test the product for each first profile in degree d. -/
def LocalTest (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) : Prop :=
  ∀ u : Profile K p d, Walsh.Test (differences q d u.val)

/-- Test every eligible ordered pair of labellings in each occurring degree. -/
def Criterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ p q : Perm G, Eligible p q → ∀ d ∈ degrees G, LocalTest (joint p q) p q d

/-- Keep the first labelling standard and require the second to fix the identity. -/
def NormalizedCriterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ q : Perm G, q 1 = 1 → Eligible 1 q →
    ∀ d ∈ degrees G, LocalTest (joint 1 q) 1 q d

/-- Total coefficient norm sum at a fixed pair and degree. -/
def localError (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) : ℝ :=
  ∑ u : Profile K p d, Walsh.error (differences q d u.val)

/-- Total squared error for all eligible pairs and degrees. This is the Section 7 coefficient test. -/
def defect (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ p : Perm G, ∑ q ∈ Finset.univ.filter (Eligible p),
    ∑ d ∈ degrees G, localError (joint p q) p q d

end Babai

open Babai
namespace BabaiPalomar

/-- Theorem 7.1 in the version with all ordered complements and all nonprincipal rows. -/
theorem exact_factorizations (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ FactorCriterion G := by
  sorry

/-- The orbital form tests only eligible pairs and distinct profiles. -/
theorem orbital_criterion (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ Criterion G := by
  sorry

/-- One identity-fixing permutation suffices to parameterize the test. -/
theorem normalized_criterion (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ NormalizedCriterion G := by
  sorry

/-- A failure has a witness at one permutation, one degree, one profile and one relevant support. -/
theorem nonzero_coefficient (G : Type) [Group G] [Fintype G] :
    ¬ IsBabaiInvariant G ↔
      ∃ (q : Perm G), q 1 = 1 ∧ Eligible 1 q ∧
        ∃ d ∈ degrees G, ∃ u : Profile (joint 1 q) 1 d,
          ∃ U : Finset (Colour (joint 1 q)),
            Walsh.Relevant (Fintype.card (Profile (joint 1 q) q d)) U ∧
            Walsh.coeff (differences q d u.val) Finset.univ.toList U ≠ 0 := by
  sorry

/-- Babai invariance is equivalent to vanishing of the sum of squared coefficient norms. -/
theorem defect_zero (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ defect G = 0 := by
  sorry

end BabaiPalomar
