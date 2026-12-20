module

public import Babai.Characters
public import Mathlib.Algebra.Category.ModuleCat.Simple

@[expose] public section

/-! # Transport of irreducibles along group automorphisms -/
open CategoryTheory CategoryTheory.Limits
open scoped Classical
noncomputable section
namespace Babai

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

variable {G : Type} [Group G]

def pull (e : G ≃* G) : FDRep ℂ G ⥤ FDRep ℂ G :=
  Action.res (FGModuleCat ℂ) e.toMonoidHom

def undo (e : G ≃* G) (V : FDRep ℂ G) :
    (pull e.symm).obj ((pull e).obj V) ≅ V :=
  Action.mkIso (Iso.refl _) (by
    intro g
    change (Action.ρ V (e (e.symm g))).asHom ≫ 𝟙 V.V = 𝟙 V.V ≫ (Action.ρ V g).asHom
    simp)

instance (e : G ≃* G) : (pull e).IsEquivalence where
  faithful := by unfold pull; infer_instance
  full := Action.full_res _ _ e.surjective
  essSurj := ⟨fun V => ⟨(pull e.symm).obj V, ⟨undo e.symm V⟩⟩⟩

theorem pull_simple (e : G ≃* G) (V : FDRep ℂ G) [Simple V] :
    Simple ((pull e).obj V) :=
  reflect_simple (pull e.symm) (Simple.of_iso (undo e V))

def Irr.comp (χ : Irr G) (e : G ≃* G) : Irr G :=
  ⟨fun g => χ (e g), by
    obtain ⟨V, hV, hχ⟩ := χ.property
    refine ⟨(pull e).obj V, pull_simple e V, ?_⟩
    rw [← hχ]
    rfl⟩

variable [Fintype G]

theorem sums_subset_of_transport {S T : Connection G}
    (e : G ≃* G) (h : ∀ g, g ∈ S.carrier ↔ e g ∈ T.carrier) (d : ℕ) :
    sums S d ⊆ sums T d := by
  rintro z ⟨χ, hd, rfl⟩
  refine ⟨χ.comp e.symm, ?_, ?_⟩
  · change χ (e.symm 1) = _
    rwa [map_one]
  · symm
    apply Fintype.sum_equiv e.toEquiv
    intro g
    change (if g ∈ S.carrier then χ g else 0) =
      if e g ∈ T.carrier then χ (e.symm (e g)) else 0
    simp only [h, e.symm_apply_apply]

theorem sums_of_transport {S T : Connection G}
    (e : G ≃* G) (h : ∀ g, g ∈ S.carrier ↔ e g ∈ T.carrier) (d : ℕ) :
    sums S d = sums T d :=
  Set.Subset.antisymm (sums_subset_of_transport e h d)
    (sums_subset_of_transport e.symm (fun g => by simpa using (h (e.symm g)).symm) d)

end Babai
