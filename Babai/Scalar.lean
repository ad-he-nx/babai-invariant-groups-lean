module

public import Babai.Statement

@[expose] public section

/-!
# A single nonnegative scalar for the coefficient criterion

This scalar sums squared complex norms of the coefficients. It is an
alternative to the isomorphism-weighted integer in Section 6 of the paper.
-/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G] [Fintype G]

namespace Walsh
variable {I J : Type} [Fintype I] [Fintype J]

def error (A : J → I → ℂ) : ℝ :=
  ∑ U ∈ (Finset.univ : Finset (Finset I)).filter (Relevant (Fintype.card J)),
    Complex.normSq (coeff A (Finset.univ : Finset J).toList U)

lemma error_nonneg (A : J → I → ℂ) : 0 ≤ error A :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem error_zero (A : J → I → ℂ) : error A = 0 ↔ Test A := by
  unfold error
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)]
  simp [Test]

end Walsh

def localError (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) : ℝ :=
  ∑ u : Profile K p d, Walsh.error (differences q d u.val)

lemma localError_nonneg (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) :
    0 ≤ localError K p q d :=
  Finset.sum_nonneg fun _ _ => Walsh.error_nonneg _

lemma localError_zero (K : Subgroup (Perm G)) (p q : Perm G) (d : ℕ) :
    localError K p q d = 0 ↔ LocalTest K p q d := by
  unfold localError
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Walsh.error_nonneg _)]
  simp [Walsh.error_zero, LocalTest]

def defect (G : Type) [Group G] [Fintype G] : ℝ :=
  ∑ p : Perm G, ∑ q ∈ Finset.univ.filter (Eligible p),
    ∑ d ∈ degrees G, localError (joint p q) p q d

theorem defect_nonneg (G : Type) [Group G] [Fintype G] : 0 ≤ defect G :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => localError_nonneg _ _ _ _

theorem defect_zero : defect G = 0 ↔ Criterion G := by
  have hd (p q : Perm G) : 0 ≤ ∑ d ∈ degrees G, localError (joint p q) p q d :=
    Finset.sum_nonneg fun _ _ => localError_nonneg _ _ _ _
  have hq (p : Perm G) : 0 ≤ ∑ q ∈ Finset.univ.filter (Eligible p),
      ∑ d ∈ degrees G, localError (joint p q) p q d :=
    Finset.sum_nonneg fun q _ => hd p q
  unfold defect
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun p _ => hq p)]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hd _ q),
    Finset.sum_eq_zero_iff_of_nonneg (fun d _ => localError_nonneg _ _ _ d),
    Finset.mem_filter, Finset.mem_univ, true_and, forall_const, localError_zero, Criterion]

theorem isBabaiInvariant_iff_defect_eq_zero (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ defect G = 0 :=
  (isBabaiInvariant_iff_orbital_criterion G).trans defect_zero.symm

theorem failure_iff (G : Type) [Group G] [Fintype G] :
    ¬ IsBabaiInvariant G ↔ 0 < defect G := by
  rw [isBabaiInvariant_iff_defect_eq_zero]
  exact ⟨fun hn => lt_of_le_of_ne (defect_nonneg G) (Ne.symm hn), fun h => h.ne'⟩

end Babai
