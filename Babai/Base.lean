module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Finite groups, their ordinary characters, and the BI property
-/
open CategoryTheory
open scoped Classical
noncomputable section
namespace Babai
variable (G : Type) [Group G]

/-- Ordinary irreducible characters are traces, with equality as functions. -/
def Irr := {χ : G → ℂ // ∃ V : FDRep ℂ G, Simple V ∧ V.character = χ}

instance : CoeFun (Irr G) (fun _ => G → ℂ) := ⟨fun χ => χ.val⟩

/-- Admissible connection sets. There is no generation requirement. -/
structure Connection where
  carrier : Set G
  one_not : 1 ∉ carrier
  inv_mem : ∀ {g}, g ∈ carrier → g⁻¹ ∈ carrier

variable {G}

def cayley (S : Connection G) : SimpleGraph G where
  Adj x y := x⁻¹ * y ∈ S.carrier
  symm := ⟨fun _ _ h => by simpa using S.inv_mem h⟩
  loopless := ⟨fun _ => by simpa using S.one_not⟩

variable [Fintype G]

def charSum (S : Connection G) (χ : Irr G) : ℂ :=
  ∑ g : G, if g ∈ S.carrier then χ g else 0

/-- Sets, so repetitions play no role. A degree with no characters gives the empty set. -/
def sums (S : Connection G) (d : ℕ) : Set ℂ :=
  {z | ∃ χ : Irr G, χ 1 = (d : ℂ) ∧ charSum S χ = z}

def BI (G : Type) [Group G] [Fintype G] : Prop :=
  ∀ (S T : Connection G), Nonempty (cayley S ≃g cayley T) → ∀ d : ℕ, sums S d = sums T d

end Babai
