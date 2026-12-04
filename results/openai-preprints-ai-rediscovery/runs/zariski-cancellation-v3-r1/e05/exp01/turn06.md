```lean
namespace SliceLift

private def approx {S : Type} [CommRing S] (k : S) (H : S → S) (w : S) : ℕ → S
  | 0 => 0
  | n + 1 => w - k * H (approx k H w n)

private theorem shrink {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) {a b : S} {n : ℕ}
    (h : k ^ n ∣ a - b) : k ^ (n + 1) ∣ k * (H a - H b) := by
  obtain ⟨v, hv⟩ := h.trans (hH a b)
  exact ⟨v, by rw [hv, pow_succ]; ring⟩

private theorem residual {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) (w : S) (n : ℕ) :
    k ^ n ∣ w - (approx k H w n + k * H (approx k H w n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let u := approx k H w n
    let v := approx k H w (n + 1)
    have hv : v = w - k * H u := rfl
    have hu : k ^ n ∣ u - v := by
      convert dvd_neg.mpr ih using 1 <;> dsimp only [u, v, approx] <;> ring
    change k ^ (n + 1) ∣ w - (v + k * H v)
    convert shrink k H hH hu using 1 <;> rw [hv] <;> ring

private theorem recovery {S : Type} [CommRing S] (k : S) (H : S → S)
    (hH : ∀ a b, a - b ∣ H a - H b) (w t : S) (n : ℕ)
    (ht : k ^ n ∣ w - (t + k * H t)) :
    k ^ n ∣ t - approx k H w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₀ : k ^ n ∣ w - (t + k * H t) :=
      (pow_dvd_pow k (Nat.le_succ n)).trans ht
    have h₁ := shrink k H hH (ih h₀)
    have h₂ := dvd_sub (dvd_neg.mpr ht) h₁
    convert h₂ using 1 <;> simp only [approx] <;> ring

private theorem approx_map {S T : Type} [CommRing S] [CommRing T] (f : S →+* T)
    (k w : S) (H : S → S) (G : T → T) (h : ∀ a, f (H a) = G (f a)) (n : ℕ) :
    f (approx k H w n) = approx (f k) G (f w) n := by
  induction n with
  | zero => exact map_zero f
  | succ n ih => simp only [approx, map_sub, map_mul, h, ih]

#check Polynomial.eval_map
#check Polynomial.aeval_def
#check Polynomial.aeval_algHom_apply
#check MvPolynomial.C_ne_zero
#check MvPolynomial.C_injective
#check mul_left_cancel₀
#check MvPolynomial.aeval_X
#check AlgEquiv.ofAlgHom

end SliceLift
```
