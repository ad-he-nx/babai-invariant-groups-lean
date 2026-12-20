module

public import Babai.Walsh

@[expose] public section

/-!
# Multiplying linear forms in the sign algebra

For each factor, toggle one colour and multiply by the corresponding
coefficient. The list records the factors still to be processed.
-/
open scoped Classical
noncomputable section
namespace Babai.Walsh
variable {I J : Type} [Fintype I]

def linear (a : I → ℂ) (s : I → Bool) : ℂ := ∑ i, a i * sign (s i)

def coeff (A : J → I → ℂ) : List J → Finset I → ℂ
  | [], U => if U = ∅ then 1 else 0
  | j :: l, U => ∑ i, A j i * coeff A l (toggle i U)

lemma eval_toggle (c : Finset I → ℂ) (s : I → Bool) (i : I) :
    (∑ U, c (toggle i U) * word s U) = sign (s i) * eval c s := by
  unfold eval
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Function.Involutive.toPerm (toggle i) (toggle_twice i))
  intro U
  change sign (s i) * (c U * word s U) = c (toggle i (toggle i U)) * word s (toggle i U)
  rw [toggle_twice i U, word_toggle, mul_left_comm]

theorem eval_coeff (A : J → I → ℂ) (l : List J) (s : I → Bool) :
    eval (coeff A l) s = (l.map (fun j => linear (A j) s)).prod := by
  induction l with
  | nil => simp [eval, coeff, word]
  | cons j l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    change (∑ U, (∑ i, A j i * coeff A l (toggle i U)) * word s U) =
      (∑ i, A j i * sign (s i)) * eval (coeff A l) s
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, eval_toggle]

/-- At step b the size and parity of a support set have these restrictions. -/
def Relevant (b : ℕ) (U : Finset I) : Prop :=
  U.card ≤ b ∧ U.card % 2 = b % 2

omit [Fintype I] in
lemma relevant_step {U : Finset I} {b : ℕ} (i : I) (h : Relevant b (toggle i U)) :
    Relevant (b+1) U := by
  unfold Relevant at *
  by_cases hi : i ∈ U
  · rw [toggle, ite_eq_left hi, Finset.card_erase_of_mem hi] at h
    have := Finset.card_pos.mpr (show U.Nonempty from ⟨i, hi⟩)
    omega
  · rw [toggle, ite_eq_right hi, Finset.card_insert_of_notMem hi] at h
    omega

lemma support (A : J → I → ℂ) (l : List J) (U : Finset I)
    (h : coeff A l U ≠ 0) : Relevant l.length U := by
  induction l generalizing U with
  | nil =>
    by_cases he : U = ∅
    · simp [he, Relevant]
    · simp [coeff, he] at h
  | cons j l ih =>
    by_contra hn
    apply h
    rw [coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hz : coeff A l (toggle i U) = 0 := by
      by_contra hc
      exact hn (relevant_step i (ih _ hc))
    rw [hz, mul_zero]

variable [Fintype J]

/-- A finite coefficient test. No sign assignments occur in the test. -/
def Test (A : J → I → ℂ) : Prop :=
  ∀ U : Finset I, Relevant (Fintype.card J) U →
    coeff A (Finset.univ : Finset J).toList U = 0

theorem test_iff (A : J → I → ℂ) :
    Test A ↔ ∀ s : I → Bool, ∃ j, linear (A j) s = 0 := by
  let l := (Finset.univ : Finset J).toList
  have hl : l.length = Fintype.card J := by simp [l]
  have zero : Test A ↔ ∀ U, coeff A l U = 0 := by
    refine ⟨fun h U => ?_, fun h U _ => h U⟩
    by_contra hn
    have hr := support A l U hn
    rw [hl] at hr
    exact hn (h _ hr)
  rw [zero, ← eval_zero_iff]
  apply forall_congr'
  intro s
  rw [eval_coeff, List.prod_eq_zero_iff, List.mem_map]
  simp [l]

end Babai.Walsh
