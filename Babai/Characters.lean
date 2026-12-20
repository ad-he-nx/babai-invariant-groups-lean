module

public import Babai.Base

@[expose] public section

/-!
# Finiteness of the set of irreducible characters

Orthogonality gives a linear functional for each row which is one on
that row and zero on every other row. This proves linear independence.
-/
open CategoryTheory
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

lemma Irr.degree (χ : Irr G) : ∃ d : ℕ, χ 1 = (d : ℂ) := by
  obtain ⟨V, _, hV⟩ := χ.property
  exact ⟨Module.finrank ℂ V, by rw [← hV, FDRep.char_one]⟩

variable [Fintype G]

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

theorem card_irr_le : Fintype.card (Irr G) ≤ Fintype.card G := by
  simpa using (irr_independent (G := G)).fintype_card_le_finrank

end Babai
