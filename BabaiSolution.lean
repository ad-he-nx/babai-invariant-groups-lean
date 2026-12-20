module

public import Babai

/-!
# The five proved forms of the coefficient criterion
Each statement below uses the definitions and proofs of the ported development.
-/

public section
open Equiv Babai
open scoped Classical
namespace BabaiPalomar

theorem exact_factorizations (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ FactorCriterion G :=
  Babai.isBabaiInvariant_iff_exact_factorizations G

theorem orbital_criterion (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ Criterion G :=
  Babai.isBabaiInvariant_iff_orbital_criterion G

theorem normalized_criterion (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ NormalizedCriterion G :=
  Babai.isBabaiInvariant_iff_normalized_criterion G

theorem nonzero_coefficient (G : Type) [Group G] [Fintype G] :
    ¬ IsBabaiInvariant G ↔
      ∃ (q : Perm G), q 1 = 1 ∧ Eligible 1 q ∧
        ∃ d ∈ degrees G, ∃ u : Profile (joint 1 q) 1 d,
          ∃ U : Finset (Colour (joint 1 q)),
            Walsh.Relevant (Fintype.card (Profile (joint 1 q) q d)) U ∧
            Walsh.coeff (differences q d u.val) Finset.univ.toList U ≠ 0 :=
  Babai.not_babaiInvariant_iff_nonzero_coefficient G

theorem defect_zero (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ defect G = 0 :=
  Babai.isBabaiInvariant_iff_defect_eq_zero G

end BabaiPalomar
