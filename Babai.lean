module

public import Babai.Intrinsic
public import Babai.Scalar

@[expose] public section

/-!
# A characterization of Babai invariant groups

* `Babai.isBabaiInvariant_iff_orbital_criterion` is the classification using orbital coefficients.
* `Babai.isBabaiInvariant_iff_exact_factorizations` uses abstract exact factorizations and double cosets.
* `Babai.isBabaiInvariant_iff_normalized_criterion` varies only one permutation fixing the identity.
* `Babai.not_babaiInvariant_iff_nonzero_coefficient` describes a finite witness to failure.
* `Babai.isBabaiInvariant_iff_defect_eq_zero` uses the sum of squared coefficient norms.
-/
