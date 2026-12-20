module

public import Babai.DoubleCosets

@[expose] public section

/-! # The classification in terms of abstract groups and exact factorizations -/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
namespace Factors
variable {G : Type} [Group G] {K : Subgroup (Perm G)} {p : Perm G}

theorem exact_iff {H : Type} [Group H] {L : Subgroup H} {r : G →* H} :
    Exact L r ↔ Function.Injective r ∧ r.range.IsComplement' L := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_existsUnique_inv_mul_mem]
  constructor
  · intro h
    constructor
    · intro a b hab
      exact (h (r b)).unique (by rw [hab, inv_mul_cancel]; exact L.one_mem)
        (by rw [inv_mul_cancel]; exact L.one_mem)
    · intro x
      obtain ⟨g, hg, hu⟩ := h x
      refine ⟨⟨r g, ⟨g, rfl⟩⟩, hg, ?_⟩
      rintro ⟨_, a, rfl⟩ ha
      exact Subtype.ext (congrArg r (hu a ha))
  · rintro ⟨hinj, h⟩ x
    obtain ⟨⟨_, g, rfl⟩, hg, hu⟩ := h x
    refine ⟨g, hg, fun a ha => hinj ?_⟩
    exact congrArg Subtype.val (hu ⟨r a, ⟨a, rfl⟩⟩ ha)

/-- A regular subgroup as a homomorphism into the joint group. -/
def inclusion (hp : regular p ≤ K) : G →* K where
  toFun g := ⟨shift p g, hp (shift_mem _ _)⟩
  map_one' := Subtype.ext (congrArg (fun k : regular p => k.val) (map_one (shiftHom p)))
  map_mul' a b := Subtype.ext (congrArg (fun k : regular p => k.val) (map_mul (shiftHom p) a b))

lemma inclusion_at_one (hp : regular p ≤ K) (h1 : p 1 = 1) (g : G) :
    (inclusion hp g).val 1 = p g := by
  change shift p g 1 = p g
  simpa [h1] using shift_apply p g 1

lemma exact_inclusion (hp : regular p ≤ K) (h1 : p 1 = 1) :
    Exact (point K) (inclusion hp) := by
  intro z
  have H (g : G) : (inclusion hp g)⁻¹*z ∈ point K ↔ p g = z.val 1 := by
    change (inclusion hp g).val⁻¹ (z.val 1) = 1 ↔ _
    rw [← (inclusion hp g).val.injective.eq_iff, inclusion_at_one hp h1]
    simp [eq_comm]
  exact ⟨p.symm (z.val 1), (H _).mpr (p.apply_symm_apply _),
    fun y hy => p.injective ((H y).mp hy |>.trans (p.apply_symm_apply _).symm)⟩

lemma same_orbit (x y : K) :
    bin (point K) y = bin (point K) x ↔ orbit K 1 (y.val 1) = orbit K 1 (x.val 1) := by
  rw [bin_eq_iff, orbit_eq_iff_double]
  rfl

/-- Turn an orbital sign assignment into a sign assignment on paired
double cosets. The one bin meeting the stabilizer is always left unselected. -/
def liftFlags (K : Subgroup (Perm G)) (w : Colour K → Bool) (t : Bin (point K)) : Bool :=
  decide (∃ x : K, bin (point K) x = t ∧
    ∃ h : (1 : G) ≠ x.val 1, w (colour K 1 (x.val 1) h) = true)

lemma liftFlags_spec (K : Subgroup (Perm G)) (w : Colour K → Bool) (x : K)
    (hx : (1 : G) ≠ x.val 1) :
    liftFlags K w (bin (point K) x) = true ↔ w (colour K 1 (x.val 1) hx) = true := by
  rw [liftFlags, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, h, hw⟩
    have hc : colour K 1 (y.val 1) h = colour K 1 (x.val 1) hx :=
      Subtype.ext ((same_orbit x y).mp hy)
    rwa [hc] at hw
  · exact fun h => ⟨x, rfl, hx, h⟩

theorem select_inclusion (hp : regular p ≤ K) (h1 : p 1 = 1) (w : Colour K → Bool) :
    select (point K) (inclusion hp) (liftFlags K w) = connection hp w := by
  apply carrier_ext
  ext g
  by_cases hg : g = 1
  · subst g
    simp [(connection hp w).one_not, (select (point K) (inclusion hp) (liftFlags K w)).one_not]
  have hx : (1 : G) ≠ (inclusion hp g).val 1 := by
    rw [inclusion_at_one hp h1]
    simpa [h1] using p.injective.ne (Ne.symm hg)
  have htag : colour K 1 ((inclusion hp g).val 1) hx = tag K p g hg := by
    apply Subtype.ext
    change orbit K 1 ((inclusion hp g).val 1) = orbit K (p 1) (p g)
    rw [inclusion_at_one hp h1, h1]
  rw [mem_connection hp _ _ hg]
  change (g ≠ 1 ∧ liftFlags K w (bin (point K) (inclusion hp g)) = true) ↔ _
  rw [and_iff_right hg, liftFlags_spec K w _ hx, htag]

end Factors

open Factors

/-- Test only abstract overgroups of order at most n!, using inverse-paired
double cosets at a core-free subgroup of index n. Both orientations of the
two homomorphisms are included. -/
def FactorCriterion (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ (H : Type) [Group H] [Fintype H], Fintype.card H ≤ (Fintype.card G).factorial →
    ∀ L : Subgroup H, L.normalCore = ⊥ → L.index = Fintype.card G →
    ∀ r s : G →* H, Function.Injective r → Function.Injective s →
    r.range.IsComplement' L → s.range.IsComplement' L →
    ∀ d ∈ degrees G, Compare L r s d

/-- The criterion for Babai invariance by simultaneous exact factorizations. -/
theorem isBabaiInvariant_iff_exact_factorizations (G : Type) [Group G] [Fintype G] :
    IsBabaiInvariant G ↔ FactorCriterion G := by
  constructor
  · intro h H _ _ _ L _ _ r s ir isq hr hs d _
    apply (compare_iff L r s d).mpr
    intro w
    exact reduced_subset_of_bi (statement_iff.mp h)
      (select_iso (exact_iff.mpr ⟨ir, hr⟩) (exact_iff.mpr ⟨isq, hs⟩) w) d
  intro h
  apply (isBabaiInvariant_iff_normalized_criterion G).mpr
  intro q hq _ d hd
  let K := joint 1 q
  have hcard : Fintype.card K ≤ (Fintype.card G).factorial := by
    rw [← Fintype.card_perm]
    exact Fintype.card_le_of_injective (fun k : K => k.val) Subtype.val_injective
  have hp : regular 1 ≤ K := le_sup_left
  have hq' : regular q ≤ K := le_sup_right
  have hc : (point K).normalCore = ⊥ := point_core_free hp rfl
  have hi : (point K).index = Fintype.card G :=
    (simultaneous q hq).2.1.trans Nat.card_eq_fintype_card
  obtain ⟨ir, hr⟩ := exact_iff.mp (exact_inclusion hp rfl)
  obtain ⟨isq, hs⟩ := exact_iff.mp (exact_inclusion hq' hq)
  have test := h K hcard (point K) hc hi _ _ ir isq hr hs d hd
  apply (local_iff hp hq' d).mpr
  intro w
  have hw := (compare_iff _ _ _ d).mp test (liftFlags K w)
  rw [select_inclusion hp rfl, select_inclusion hq' hq] at hw
  exact hw

end Babai
