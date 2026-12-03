```lean
namespace SwitchedChain

noncomputable def loss (t x : ℝ) : ℝ := (|x| - t)^2

private theorem loss_nonneg (t x : ℝ) : 0 ≤ loss t x := sq_nonneg _

private theorem separated (t x y d : ℝ) (hd : 0 ≤ d) (h : 2*d ≤ y-x) :
    2*d^2 ≤ (x-t)^2 + (y-t)^2 := by
  nlinarith only [sq_nonneg (x+y-2*t),
    mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ y-x+2*d by linarith)]

private theorem pair_loss (t x y d : ℝ) (hd : 0 ≤ d) (h : 2*d ≤ y-x)
    (hs : y ≤ 0 ∨ 0 ≤ x) : 2*d^2 ≤ loss t x + loss t y := by
  rcases hs with hy | hx
  · have hx : x ≤ 0 := by linarith
    simp only [loss, abs_of_nonpos hx, abs_of_nonpos hy]
    nlinarith only [separated (-t) x y d hd h]
  · have hy : 0 ≤ y := by linarith
    simpa only [loss, abs_of_nonneg hx, abs_of_nonneg hy] using separated t x y d hd h

theorem chain_three (t d x y z : ℝ) (hd : 0 ≤ d)
    (hxy : 2*d ≤ y-x) (hyz : 2*d ≤ z-y) :
    2*d^2 ≤ loss t x + loss t y + loss t z := by
  rcases le_total y 0 with h | h
  · linarith only [pair_loss t x y d hd hxy (Or.inl h), loss_nonneg t z]
  · linarith only [pair_loss t y z d hd hyz (Or.inr h), loss_nonneg t x]

theorem chain_four (t d a b c e : ℝ) (hd : 0 ≤ d)
    (hab : 2*d ≤ b-a) (hbc : 2*d ≤ c-b) (hce : 2*d ≤ e-c) :
    4*d^2 ≤ loss t a + loss t b + loss t c + loss t e := by
  rcases le_total b 0 with hb | hb
  · rcases le_total c 0 with hc | hc
    · have h := pair_loss t a c (2*d) (by linarith) (by linarith) (Or.inl hc)
      nlinarith only [h, loss_nonneg t b, loss_nonneg t e, sq_nonneg d]
    · linarith only [pair_loss t a b d hd hab (Or.inl hb),
        pair_loss t c e d hd hce (Or.inr hc)]
  · have h := pair_loss t b e (2*d) (by linarith) (by linarith) (Or.inr hb)
    nlinarith only [h, loss_nonneg t a, loss_nonneg t c, sq_nonneg d]

theorem chain_five (t d a b c e f : ℝ) (hd : 0 ≤ d)
    (hab : 2*d ≤ b-a) (hbc : 2*d ≤ c-b) (hce : 2*d ≤ e-c) (hef : 2*d ≤ f-e) :
    10*d^2 ≤ loss t a + loss t b + loss t c + loss t e + loss t f := by
  rcases le_total c 0 with hc | hc
  · rcases le_total e 0 with he | he
    · have h := pair_loss t a e (3*d) (by linarith) (by linarith) (Or.inl he)
      nlinarith only [h, loss_nonneg t b, loss_nonneg t c, loss_nonneg t f, sq_nonneg d]
    · have h := pair_loss t a c (2*d) (by linarith) (by linarith) (Or.inl hc)
      nlinarith only [h, pair_loss t e f d hd hef (Or.inr he), loss_nonneg t b]
  · rcases le_total b 0 with hb | hb
    · have h := pair_loss t c f (2*d) (by linarith) (by linarith) (Or.inr hc)
      nlinarith only [h, pair_loss t a b d hd hab (Or.inl hb), loss_nonneg t e]
    · have h := pair_loss t b f (3*d) (by linarith) (by linarith) (Or.inr hb)
      nlinarith only [h, loss_nonneg t a, loss_nonneg t c, loss_nonneg t e, sq_nonneg d]

/-- Every oriented edge raises `F` by at least `2*d`. The chains with
vertex masks 0-1-3-7-15, 2-6-14, 4-5-13, 8-9-11, 10, 12 partition the cube.
The five-chain pays `10*d²` and each three-chain pays `2*d²`. -/
theorem four_cube_loss (F : Bool → Bool → Bool → Bool → ℝ) (t d : ℝ) (hd : 0 ≤ d)
    (h₁ : ∀ j k l, 2*d ≤ F true j k l - F false j k l)
    (h₂ : ∀ i k l, 2*d ≤ F i true k l - F i false k l)
    (h₃ : ∀ i j l, 2*d ≤ F i j true l - F i j false l)
    (h₄ : ∀ i j k, 2*d ≤ F i j k true - F i j k false) :
    16*d^2 ≤ ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool, loss t (F i j k l) := by
  have H := chain_five t d _ _ _ _ _ hd (h₁ false false false) (h₂ true false false)
    (h₃ true true false) (h₄ true true true)
  have J := chain_three t d _ _ _ hd (h₃ false true false) (h₄ false true true)
  have K := chain_three t d _ _ _ hd (h₁ false true false) (h₄ true false true)
  have L := chain_three t d _ _ _ hd (h₁ false false true) (h₂ true false true)
  simp only [Fintype.sum_bool]
  linarith only [H, J, K, L, loss_nonneg t (F false true false true),
    loss_nonneg t (F false false true true)]

/-- On an independent four-sign block the shift and the two target levels
are arbitrary. Thus the bound survives conditioning on all outside signs. -/
theorem independent_four_loss (z a b c e t d : ℝ) (hd : 0 ≤ d)
    (ha : d ≤ a) (hb : d ≤ b) (hc : d ≤ c) (he : d ≤ e) :
    16*d^2 ≤ ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, ∑ l : Bool,
      loss t (z - a*sign i - b*sign j - c*sign k - e*sign l) := by
  apply four_cube_loss _ t d hd <;> intros <;> simp [sign] <;> linarith

end SwitchedChain
```
