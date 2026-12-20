module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The sign transform on the Boolean cube

The group algebra of an elementary abelian two-group is represented by
coefficient functions on finite subsets. Multiplication by one generator
toggles its index. We prove that evaluation at all signs separates coefficients.
-/
open scoped Classical
noncomputable section
namespace Babai.Walsh
variable {I : Type}

def sign (b : Bool) : ℂ := if b then 1 else -1

@[simp] lemma sign_squared (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

@[simp] lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

def word (s : I → Bool) (U : Finset I) : ℂ := ∏ i ∈ U, sign (s i)

def toggle (i : I) (U : Finset I) : Finset I := if i ∈ U then U.erase i else insert i U

theorem toggle_twice (i : I) : Function.Involutive (toggle i) := by
  intro U
  by_cases h : i ∈ U
  · simp [toggle, h, Finset.insert_erase h]
  · simp [toggle, h]

lemma word_toggle (s : I → Bool) (i : I) (U : Finset I) :
    word s (toggle i U) = sign (s i) * word s U := by
  unfold toggle word
  split
  next h =>
    rw [← Finset.mul_prod_erase U (fun j => sign (s j)) h, ← mul_assoc, sign_squared, one_mul]
  next h => rw [Finset.prod_insert h]

def flip (i : I) (s : I → Bool) (j : I) := if j = i then !(s j) else s j

lemma flip_twice (i : I) : Function.Involutive (flip i) := by
  intro s
  funext j
  by_cases h : j = i <;> simp [flip, h]

lemma word_flip (i : I) (s : I → Bool) (U : Finset I) :
    word (flip i s) U = if i ∈ U then -word s U else word s U := by
  have off (V : Finset I) (hi : i ∉ V) : word (flip i s) V = word s V := by
    apply Finset.prod_congr rfl
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    simp [flip, ne]
  by_cases h : i ∈ U
  · rw [ite_eq_left h, ← Finset.insert_erase h]
    have H := off (U.erase i) (Finset.notMem_erase i U)
    unfold word at H ⊢
    rw [Finset.prod_insert (Finset.notMem_erase i U), Finset.prod_insert
      (Finset.notMem_erase i U), H]
    simp [flip]
  · rw [ite_eq_right h, off U h]

lemma word_squared (s : I → Bool) (U : Finset I) : word s U * word s U = 1 := by
  simp [word, ← Finset.prod_mul_distrib]

variable [Fintype I]

lemma orthogonal (U V : Finset I) :
    ∑ s : I → Bool, word s U * word s V =
      if U = V then (Fintype.card (I → Bool) : ℂ) else 0 := by
  by_cases he : U = V
  · subst V
    simp [word_squared]
  rw [ite_eq_right he]
  obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ U ↔ i ∈ V) := by
    by_contra! h
    exact he (Finset.ext h)
  let f := fun s : I → Bool => word s U * word s V
  have hn : ∀ s, f (flip i s) = -f s := by
    intro s
    unfold f
    rw [word_flip, word_flip]
    by_cases hu : i ∈ U
    · have hv : i ∉ V := fun hv => hi (iff_of_true hu hv)
      simp [hu, hv]
    · have hv : i ∈ V := by by_contra hh; exact hi (iff_of_false hu hh)
      simp [hu, hv]
  have hx : (∑ s, f s) = ∑ s, -f s :=
    Fintype.sum_equiv (Function.Involutive.toPerm (flip i) (flip_twice i)) f
      (fun s => -f s) (fun s => by change f s = -f (flip i s); rw [hn, neg_neg])
  rw [Finset.sum_neg_distrib] at hx
  have hz : (2 : ℂ) * (∑ s, f s) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hx
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

def eval (c : Finset I → ℂ) (s : I → Bool) : ℂ := ∑ U, c U * word s U

theorem inversion (c : Finset I → ℂ) (V : Finset I) :
    ∑ s, eval c s * word s V = c V * (Fintype.card (I → Bool) : ℂ) := by
  simp only [eval, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, orthogonal]
  simp [mul_ite]

theorem eval_zero_iff (c : Finset I → ℂ) :
    (∀ s, eval c s = 0) ↔ ∀ U, c U = 0 := by
  constructor
  · intro h U
    have hn : (Fintype.card (I → Bool) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have H := inversion c U
    simp only [h, zero_mul, Finset.sum_const_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_right hn
  · intro h s
    simp [eval, h]

end Babai.Walsh
