module

public import Babai.Regular

@[expose] public section

/-!
# Orbits of unordered pairs of distinct vertices

The two ends may be swapped. In particular every choice of orbits gives
inverse-closed sets in both sets of group coordinates.
-/
open Equiv
open scoped Classical
noncomputable section
namespace Babai
variable {G : Type} [Group G]

def orbit (K : Subgroup (Perm G)) (x y : G) : Set (G × G) :=
  {z | ∃ k ∈ K, z = (k x, k y) ∨ z = (k y, k x)}

abbrev Colour (K : Subgroup (Perm G)) :=
  ↥(Set.range (fun z : {z : G × G // z.1 ≠ z.2} => orbit K z.val.1 z.val.2))

def colour (K : Subgroup (Perm G)) (x y : G) (h : x ≠ y) : Colour K :=
  ⟨orbit K x y, ⟨⟨(x,y), h⟩, rfl⟩⟩

variable {K : Subgroup (Perm G)} {p q : Perm G}

omit [Group G] in
lemma orbit_comm (K : Subgroup (Perm G)) (x y : G) :
    orbit K x y = orbit K y x := by
  ext z
  simp only [orbit, Set.mem_ofPred_eq, or_comm]

omit [Group G] in
lemma orbit_move {k : Perm G} (h : k ∈ K) (x y : G) :
    orbit K (k x) (k y) = orbit K x y := by
  ext z
  constructor
  · rintro ⟨r, hr, hz⟩
    exact ⟨r*k, K.mul_mem hr h, hz⟩
  · rintro ⟨r, hr, hz⟩
    exact ⟨r*k⁻¹, K.mul_mem hr (K.inv_mem h), by simpa using hz⟩

def tag (K : Subgroup (Perm G)) (p : Perm G) (g : G) (hg : g ≠ 1) : Colour K :=
  colour K (p 1) (p g) (p.injective.ne hg.symm)

lemma tag_diff (hp : regular p ≤ K) (x y : G) (h : x ≠ y) :
    tag K p (x⁻¹*y) (by simpa [inv_mul_eq_one] using h) = colour K (p x) (p y) (p.injective.ne h) := by
  apply Subtype.ext
  change orbit K (p 1) (p (x⁻¹*y)) = orbit K (p x) (p y)
  rw [← orbit_move (hp (shift_mem p x)) (p 1)]
  simp

lemma tag_inv (hp : regular p ≤ K) (g : G) (hg : g ≠ 1) :
    tag K p g⁻¹ (inv_ne_one.mpr hg) = tag K p g hg := by
  apply Subtype.ext
  change orbit K (p 1) (p g⁻¹) = orbit K (p 1) (p g)
  rw [← orbit_move (hp (shift_mem p g)) (p 1) (p g⁻¹)]
  simpa using (orbit_comm K (p g) (p 1))

def connection (hp : regular p ≤ K) (s : Colour K → Bool) : Connection G where
  carrier := {g | ∃ hg : g ≠ 1, s (tag K p g hg) = true}
  one_not := fun ⟨h, _⟩ => h rfl
  inv_mem {g} := by
    rintro ⟨hg, hs⟩
    exact ⟨inv_ne_one.mpr hg, by rwa [tag_inv hp]⟩

lemma mem_connection (hp : regular p ≤ K) (s : Colour K → Bool) (g : G) (hg : g ≠ 1) :
    g ∈ (connection hp s).carrier ↔ s (tag K p g hg) = true :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hg, h⟩⟩

def unionGraph (K : Subgroup (Perm G)) (s : Colour K → Bool) : SimpleGraph G where
  Adj x y := ∃ h : x ≠ y, s (colour K x y h) = true
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  symm := ⟨fun x y => by
    rintro ⟨h, hs⟩
    have e : colour K y x h.symm = colour K x y h := Subtype.ext (orbit_comm K y x)
    exact ⟨h.symm, by rwa [e]⟩⟩

lemma union_labels (hp : regular p ≤ K) (s : Colour K → Bool) :
    Labels (unionGraph K s) p (connection hp s) := by
  intro x y
  by_cases h : x = y
  · subst y
    simp
  rw [show (cayley (connection hp s)).Adj x y ↔
      s (tag K p (x⁻¹*y) (by simpa [inv_mul_eq_one] using h)) = true from
      mem_connection hp s _ (by simpa [inv_mul_eq_one] using h), tag_diff hp x y h]
  exact ⟨fun ⟨_, hs⟩ => hs, fun hs => ⟨p.injective.ne h, hs⟩⟩

/-- Pick exactly those orbits containing an adjacent pair. -/
def flags (K : Subgroup (Perm G)) (X : SimpleGraph G) (t : Colour K) : Bool :=
  decide (∃ z ∈ t.val, X.Adj z.1 z.2)

omit [Group G] in
lemma flags_iff {X : SimpleGraph G} (hK : K ≤ symmetry X)
    (x y : G) (h : x ≠ y) : flags K X (colour K x y h) = true ↔ X.Adj x y := by
  rw [flags, decide_eq_true_eq]
  constructor
  · rintro ⟨z, ⟨k, hk, rfl | rfl⟩, he⟩
    · exact (hK hk x y).mp he
    · exact ((hK hk y x).mp he).symm
  · exact fun he => ⟨(x,y), ⟨1, K.one_mem, Or.inl rfl⟩, he⟩

lemma carrier_ext {S T : Connection G} (h : S.carrier = T.carrier) : S = T := by
  cases S
  cases T
  simp only [Connection.mk.injEq]
  exact h

lemma recover {X : SimpleGraph G} {S : Connection G}
    (hs : Labels X p S) (hp : regular p ≤ K) (hK : K ≤ symmetry X) :
    connection hp (flags K X) = S := by
  apply carrier_ext
  ext g
  by_cases hg : g = 1
  · subst g
    simp [(connection hp (flags K X)).one_not, S.one_not]
  rw [mem_connection hp _ g hg, tag, flags_iff hK, hs]
  simp [cayley]

lemma card_colour_le [Fintype G] (hp : regular p ≤ K) :
    Fintype.card (Colour K) ≤ Fintype.card G - 1 := by
  let f : {g : G // g ≠ 1} → Colour K := fun g => tag K p g.val g.property
  have surj : Function.Surjective f := by
    rintro ⟨_, ⟨⟨⟨u,v⟩, h⟩, rfl⟩⟩
    obtain ⟨x, rfl⟩ := p.surjective u
    obtain ⟨y, rfl⟩ := p.surjective v
    have ne : x ≠ y := p.injective.ne_iff.mp h
    exact ⟨⟨x⁻¹*y, by simpa [inv_mul_eq_one] using ne⟩, tag_diff hp x y ne⟩
  simpa using Fintype.card_le_of_surjective f surj

end Babai
