module

public import Babai.Factors

@[expose] public section

/-!
# An intrinsic test on simultaneous exact factorizations

Here H is an abstract finite group, L a subgroup, and r, s two homomorphisms
from G. The factorization hypothesis says precisely that every left coset
has a unique representative indexed by G. No permutation group occurs in
the coefficient test below.
-/
open scoped Classical
noncomputable section
namespace Babai.Factors

variable {G H : Type} [Group G] [Group H]

/-- Every h has a unique expression r(g) l, with g in G and l in L. -/
def Exact (L : Subgroup H) (r : G →* H) : Prop :=
  ∀ h : H, ∃! g : G, (r g)⁻¹ * h ∈ L

def dc (L : Subgroup H) (x y : H) : Prop :=
  ∃ a ∈ L, ∃ b ∈ L, y = a*x*b

def pair (L : Subgroup H) (x : H) : Set H :=
  {y | dc L x y ∨ dc L x⁻¹ y}

abbrev Bin (L : Subgroup H) := ↥(Set.range (pair L))

def bin (L : Subgroup H) (x : H) : Bin L := ⟨pair L x, x, rfl⟩

variable {L : Subgroup H} {r s : G →* H}

lemma dc_refl (L : Subgroup H) (x : H) : dc L x x :=
  ⟨1, L.one_mem, 1, L.one_mem, by simp⟩

lemma dc_trans {x y z : H} (hx : dc L x y) (hy : dc L y z) : dc L x z := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  obtain ⟨c, hc, d, hd, rfl⟩ := hy
  exact ⟨c*a, L.mul_mem hc ha, b*d, L.mul_mem hb hd, by simp [mul_assoc]⟩

lemma dc_symm {x y : H} (hx : dc L x y) : dc L y x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨a⁻¹, L.inv_mem ha, b⁻¹, L.inv_mem hb, by simp [mul_assoc]⟩

lemma dc_inv {x y : H} (hx : dc L x y) : dc L x⁻¹ y⁻¹ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  exact ⟨b⁻¹, L.inv_mem hb, a⁻¹, L.inv_mem ha, by simp [mul_assoc]⟩

lemma bin_inv (L : Subgroup H) (x : H) : bin L x⁻¹ = bin L x := by
  apply Subtype.ext
  change pair L x⁻¹ = pair L x
  ext y
  simp [pair, or_comm]

lemma bin_dc {x y : H} (hx : dc L x y) : bin L x = bin L y := by
  apply Subtype.ext
  change pair L x = pair L y
  ext z
  exact ⟨Or.imp (dc_trans (dc_symm hx)) (dc_trans (dc_symm (dc_inv hx))),
    Or.imp (dc_trans hx) (dc_trans (dc_inv hx))⟩

lemma bin_eq_iff {x y : H} : bin L y = bin L x ↔ y ∈ pair L x := by
  constructor
  · intro h
    have H : y ∈ (bin L y).val := Or.inl (dc_refl L y)
    rw [h] at H
    exact H
  · rintro (h|h)
    · exact (bin_dc h).symm
    · exact (bin_dc h).symm.trans (bin_inv L x)

def coord (hr : Exact L r) (y : H) : G := Classical.choose (hr y)

lemma coord_spec (hr : Exact L r) (y : H) : (r (coord hr y))⁻¹ * y ∈ L :=
  (Classical.choose_spec (hr y)).1

lemma coord_unique (hr : Exact L r) {g : G} {y : H} (h : (r g)⁻¹ * y ∈ L) :
    coord hr y = g := (hr y).unique (coord_spec hr y) h

def changeFactor (hr : Exact L r) (hs : Exact L s) : G ≃ G where
  toFun x := coord hs (r x)
  invFun x := coord hr (s x)
  left_inv x := coord_unique hr (by simpa using L.inv_mem (coord_spec hs (r x)))
  right_inv x := coord_unique hs (by simpa using L.inv_mem (coord_spec hr (s x)))

lemma change_bin (hr : Exact L r) (hs : Exact L s) (x y : G) :
    bin L (r (x⁻¹*y)) =
      bin L (s ((changeFactor hr hs x)⁻¹ * changeFactor hr hs y)) := by
  let f := changeFactor hr hs
  have H (z : G) : (s (f z))⁻¹ * r z ∈ L := coord_spec hs _
  symm
  apply bin_dc
  refine ⟨_, L.inv_mem (H x), _, H y, ?_⟩
  change r (x⁻¹*y) = ((s (f x))⁻¹ * r x)⁻¹ * s ((f x)⁻¹ * f y) * ((s (f y))⁻¹ * r y)
  simp [mul_assoc]

def select (L : Subgroup H) (r : G →* H) (w : Bin L → Bool) : Connection G where
  carrier := {g | g ≠ 1 ∧ w (bin L (r g)) = true}
  one_not := fun h => h.1 rfl
  inv_mem {g} h := ⟨inv_ne_one.mpr h.1, by rw [map_inv, bin_inv]; exact h.2⟩

def select_iso (hr : Exact L r) (hs : Exact L s) (w : Bin L → Bool) :
    cayley (select L r w) ≃g cayley (select L s w) where
  toEquiv := changeFactor hr hs
  map_rel_iff' := by
    intro x y
    simp only [cayley, select, Set.mem_ofPred_eq, ne_eq, inv_mul_eq_one,
      (changeFactor hr hs).injective.eq_iff, change_bin hr hs x y]

variable [Fintype G] [Fintype H]

/-- One coefficient for each inverse-paired double coset. The bin of L
itself has coefficient zero, since the identity has been excluded. -/
def totals (L : Subgroup H) (r : G →* H) (χ : Irr G) (t : Bin L) : ℂ :=
  ∑ g : G, if g ≠ 1 ∧ bin L (r g) = t then χ g else 0

def Compare (L : Subgroup H) (r s : G →* H) (d : ℕ) : Prop :=
  ∀ χ : Row G d, Walsh.Test (fun (ψ : Row G d) (t : Bin L) =>
    totals L r χ.val t - totals L s ψ.val t)

lemma linear_totals (L : Subgroup H) (r : G →* H) {d : ℕ}
    (χ : Row G d) (w : Bin L → Bool) :
    Walsh.linear (totals L r χ.val) w = 2 * charSum (select L r w) χ.val + (d : ℂ) := by
  unfold Walsh.linear totals
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g : G, (2 * (if g ∈ (select L r w).carrier then χ.val g else 0) - χ.val g +
        (if (1 : G) = g then χ.val g else 0)) := by
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : g = 1
      · subst g
        simp [select]
      · simp only [select, Set.mem_ofPred_eq, ne_eq, hg, ite_eq_right (Ne.symm hg),
          ite_mul, zero_mul]
        cases hs : w (bin L (r g)) <;> simp [Walsh.sign, hs]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        nonprincipal_total _ χ.property.2, sub_zero, Fintype.sum_ite_eq, χ.property.1]
      rfl

lemma compare_iff (L : Subgroup H) (r s : G →* H) (d : ℕ) :
    Compare L r s d ↔ ∀ w, reduced (select L r w) d ⊆ reduced (select L s w) d := by
  have key (χ ψ : Row G d) (w : Bin L → Bool) :
      Walsh.linear (fun t => totals L r χ.val t - totals L s ψ.val t) w = 0 ↔
        charSum (select L s w) ψ.val = charSum (select L r w) χ.val := by
    simp only [Walsh.linear, sub_mul, Finset.sum_sub_distrib]
    change Walsh.linear (totals L r χ.val) w - Walsh.linear (totals L s ψ.val) w = 0 ↔ _
    rw [linear_totals L r χ, linear_totals L s ψ, sub_eq_zero, add_left_inj,
      mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0), eq_comm]
  constructor
  · rintro h w z ⟨χ, rfl⟩
    obtain ⟨ψ, hp⟩ := (Walsh.test_iff _).mp (h χ) w
    exact ⟨ψ, (key χ ψ w).mp hp⟩
  · intro h χ
    apply (Walsh.test_iff _).mpr
    intro w
    obtain ⟨ψ, he⟩ := h w (show charSum (select L r w) χ.val ∈
      reduced (select L r w) d from ⟨χ, rfl⟩)
    exact ⟨ψ, (key χ ψ w).mpr he⟩

end Babai.Factors
