/-
Pending (December 19, 2026): coding-theory questions from arXiv:2612.21407 (sporadic versus Gold [243, 12, 144] ternary codes; not equivalent) and arXiv:2612.19093 (Conjecture 10, block-length law, odd m ≥ 7). Compiled on lean-sandbox.yml (SporadicGold run 50548885448, BlockLaw run 50544626809, standard axioms; planted defects fail). NOT YET a result: independent review under way. By Claude Opus 5.5.
-/
/-
Xianmang He, "Self-Dual Binary Cyclic Codes Beyond the Hartmann–Tzeng Bound: Odd-Shift Blocks and Roos Certificates",
arXiv:2612.19093v1, Section IV-B, Conjecture 10 (as displayed):

  "Let m ≥ 7 be odd and δ = u − 1. For every 0 ≤ l ≤ 2^{h−2} − 1 and ℓ ∈ {2l, 2l + 1} with ℓu < n, the head interval
   of the block B_ℓ satisfies [ℓu, ℓu + L] ⊆ T(C^⊥_{u−1}), L ≥ u/2^{t'(l)+1} − 1."

Setup (Section II): m = 2h − 1 odd, h = (m+1)/2, n = 2^m − 1, u = 2^h, block B_ℓ = [ℓu, ℓu + u − 2]. A nonzero
residue c lies in T(C_δ^⊥) iff CL(n − c) ≥ δ (eq. (2)), where CL(x) is the least element of {x·2^k mod n : k ≥ 0};
0 ∈ T(C_δ^⊥) always. Since 2^m ≡ 1 (mod n), CL(n − c) ≥ δ iff δ ≤ (2^k·(n − c)) mod n for every k < m: this is the
predicate `inT` below. t'(l) = number of leading zeros of 2^{h−2} − 1 − l within h − 2 bits
= (h − 2) − Nat.size (2^{h−2} − 1 − l), where `Nat.size` is the bit length.

The off-by-one: read literally, [ℓu, ℓu + L] with L = u/2^{t'(l)+1} − 1 has L + 1 points, and that statement is
false for every odd m ≥ 7 (see `BlockLawLiteralFalse.lean`: l = 0, ℓ = 1, a = u/2 − 1). Remark 11 and Lemma 7
(which covers a ≤ u/2 − 2, i.e. u/2 − 1 points, the case t'(l) = 0) show the intended meaning is a head of at least
u/2^{t'(l)+1} − 1 points: ℓu + a ∈ T(C^⊥_{u−1}) for all 0 ≤ a ≤ u/2^{t'(l)+1} − 2, i.e. a + 2 ≤ u/2^{t'(l)+1}.
This file proves that intended statement for every odd m ≥ 7 (`block_law_odd`), via the h-form `block_law`.

Proof outline (Claude Opus 5.5). Put l' = 2^{h−2} − 1 − l, s = Nat.size l' (so u/2^{t'+1} = 2^{s+1}), b = ℓ − 2l,
a' = u − 1 − a. Then d = n − c = ℓ'·u + a' with ℓ' = 2l' + 1 − b. For k < m and j = m − k,
(2^k·d) mod n = (d mod 2^j)·2^k + ⌊d/2^j⌋ (cyclic rotation, `rot_mod`). Three cases on k give a value ≥ u − 1:
k = 0 (value d); 1 ≤ k ≤ h − 1 (d mod 2^j ≥ a' ≥ 2^{h−1} + 1); k ≥ h (either d mod 2^j ≥ 1, or 2^j ∣ a + 1 < 2^{s+1},
so j ≤ s, ℓ' ≥ 2^s and ⌊d/2^j⌋ ≥ u). The bound a + 2 ≤ 2^{s+1} is needed in the k = 0 subcase ℓ' = 0 (it forces a = 0)
and in the case k ≥ h (it gives j ≤ s); the middle case uses it too, though a + 1 ≤ 2^{s+1} would suffice there.
-/
import Mathlib

namespace BlockLaw

/-- Membership of the residue `c` (`0 ≤ c < 2^m - 1`) in the defining set `T(C_δ^⊥)`, eq. (2) of the paper. -/
def inT (m δ c : ℕ) : Prop := c = 0 ∨ ∀ k < m, δ ≤ (2 ^ k * (2 ^ m - 1 - c)) % (2 ^ m - 1)

/-- `t'(l)`: the number of leading zeros of `2^(h-2) - 1 - l` written with `h - 2` bits. -/
def tp (h l : ℕ) : ℕ := (h - 2) - Nat.size (2 ^ (h - 2) - 1 - l)

/-- Multiplication by `A` modulo `A·B − 1` is a cyclic rotation. -/
theorem rot_core (A B d : ℕ) (hA : 0 < A) (hB : 0 < B) (hd : d < A * B - 1) :
    (A * d) % (A * B - 1) = (d % B) * A + d / B := by
  obtain ⟨N, hN⟩ : ∃ N, A * B = N + 1 := ⟨A * B - 1, by have := Nat.mul_pos hA hB; omega⟩
  have hN' : A * B - 1 = N := by omega
  rw [hN'] at hd ⊢
  have hdqr : B * (d / B) + d % B = d := Nat.div_add_mod d B
  have hrB : d % B < B := Nat.mod_lt d hB
  generalize d / B = q at *
  generalize d % B = r at *
  subst hdqr
  have hqA : q < A := by
    by_contra hc
    have hc : A ≤ q := not_lt.mp hc
    have : B * A ≤ B * q := Nat.mul_le_mul (le_refl B) hc
    nlinarith
  have key : A * (B * q + r) = N * q + (r * A + q) := by
    have h1 : A * B * q = (N + 1) * q := by rw [hN]
    nlinarith [h1]
  have hlt : r * A + q < N := by
    rcases Nat.lt_or_ge (r + 1) B with h1 | h1
    · have h2 : (r + 2) * A ≤ B * A := Nat.mul_le_mul (by omega) (le_refl A)
      nlinarith
    · have hr : B = r + 1 := by omega
      subst hr
      have hq1 : q + 1 < A := by
        by_contra hc
        have hc : A ≤ q + 1 := not_lt.mp hc
        have : (r + 1) * A ≤ (r + 1) * (q + 1) := Nat.mul_le_mul (le_refl _) hc
        nlinarith
      nlinarith
  rw [key, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- The rotation identity with powers of two: for `d < 2^(k+j) − 1`,
`(2^k·d) mod (2^(k+j) − 1) = (d mod 2^j)·2^k + ⌊d / 2^j⌋`. -/
theorem rot_mod (k j d : ℕ) (hd : d < 2 ^ (k + j) - 1) :
    (2 ^ k * d) % (2 ^ (k + j) - 1) = (d % 2 ^ j) * 2 ^ k + d / 2 ^ j := by
  rw [pow_add] at hd ⊢
  exact rot_core (2 ^ k) (2 ^ j) d (Nat.two_pow_pos k) (Nat.two_pow_pos j) hd

/-- Core estimate, in terms of the complement data. -/
theorem core (h s l' b a a' c d : ℕ) (hh : 4 ≤ h) (hs : s ≤ h - 2)
    (hl's : 1 ≤ s → 2 ^ (s - 1) ≤ l') (hb : b ≤ 1) (ha : a + 2 ≤ 2 ^ (s + 1)) (haa : a + 1 + a' = 2 ^ h)
    (hcd : c + d + 1 = 2 ^ (2 * h - 1)) (hd : d = (2 * l' + 1 - b) * 2 ^ h + a') (hc : 0 < c) :
    ∀ k < 2 * h - 1, 2 ^ h - 1 ≤ (2 ^ k * (2 ^ (2 * h - 1) - 1 - c)) % (2 ^ (2 * h - 1) - 1) := by
  intro k hk
  have e : 2 ^ (2 * h - 1) - 1 - c = d := by omega
  have hdlt : d < 2 ^ (2 * h - 1) - 1 := by omega
  rw [e]
  obtain ⟨j, hj⟩ : ∃ j, k + j = 2 * h - 1 := ⟨2 * h - 1 - k, by omega⟩
  rw [← hj] at hdlt ⊢
  rw [rot_mod k j d hdlt]
  -- general facts
  have hU : 2 ^ h = 2 * 2 ^ (h - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hsh : 2 ^ (s + 1) ≤ 2 ^ (h - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ha'big : 2 ^ (h - 1) + 1 ≤ a' := by omega
  have ha'lt : a' < 2 ^ h := by omega
  have hdmod : d % 2 ^ h = a' := by
    rw [hd, Nat.add_comm ((2 * l' + 1 - b) * 2 ^ h) a', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha'lt]
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · -- k = 0: the value is d itself
    subst hk0
    have hj' : j = 2 * h - 1 := by omega
    have hdj : d < 2 ^ j := by
      have : 2 ^ (0 + j) = 2 ^ j := by rw [Nat.zero_add]
      omega
    rw [Nat.mod_eq_of_lt hdj, pow_zero, Nat.mul_one]
    rcases Nat.eq_zero_or_pos (2 * l' + 1 - b) with hl0 | hl0
    · -- ℓ' = 0 forces l' = 0, b = 1, s = 0, a = 0
      have hl'0 : l' = 0 := by omega
      have hs0 : s = 0 := by
        by_contra hs0
        have := hl's (by omega)
        have := Nat.two_pow_pos (s - 1)
        omega
      subst hs0
      have h21 : 2 ^ (0 + 1) = 2 := by norm_num
      have ha0 : a = 0 := by omega
      rw [hl0, Nat.zero_mul, Nat.zero_add] at hd
      generalize d / 2 ^ j = Q at *
      omega
    · have : 1 * 2 ^ h ≤ (2 * l' + 1 - b) * 2 ^ h := Nat.mul_le_mul hl0 (le_refl _)
      generalize d / 2 ^ j = Q at *
      omega
  · rcases Nat.lt_or_ge k h with hkh | hkh
    · -- 1 ≤ k ≤ h − 1, so j ≥ h
      have hjh : h ≤ j := by omega
      have hdvd : 2 ^ h ∣ 2 ^ j := Nat.pow_dvd_pow 2 hjh
      have h1 : (d % 2 ^ j) % 2 ^ h = a' := by rw [Nat.mod_mod_of_dvd d hdvd, hdmod]
      have h2 : (d % 2 ^ j) % 2 ^ h ≤ d % 2 ^ j := Nat.mod_le _ _
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk0
      have h3 : (d % 2 ^ j) * 2 ≤ (d % 2 ^ j) * 2 ^ k := Nat.mul_le_mul (le_refl _) h2k
      rw [h1] at h2
      generalize (d % 2 ^ j) * 2 ^ k = X at h3 ⊢
      generalize d % 2 ^ j = R at h2 h3
      generalize d / 2 ^ j = Q at *
      omega
    · -- k ≥ h, so 1 ≤ j ≤ h − 1
      have hjh : j ≤ h - 1 := by omega
      have hj1 : 1 ≤ j := by omega
      have hkpow : 2 ^ h ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hkh
      rcases Nat.eq_zero_or_pos (d % 2 ^ j) with hr0 | hr0
      · -- 2^j ∣ d
        have hdvd : 2 ^ j ∣ d := Nat.dvd_of_mod_eq_zero hr0
        have hjU : 2 ^ j ∣ 2 ^ h := Nat.pow_dvd_pow 2 (by omega)
        have hjL : 2 ^ j ∣ (2 * l' + 1 - b) * 2 ^ h := Dvd.dvd.mul_left hjU _
        have hja' : 2 ^ j ∣ a' := by
          rw [hd] at hdvd
          exact (Nat.dvd_add_right hjL).mp hdvd
        have hja1 : 2 ^ j ∣ a + 1 := by
          have := Nat.dvd_sub hjU hja'
          rwa [show 2 ^ h - a' = a + 1 by omega] at this
        have hjle : 2 ^ j ≤ a + 1 := Nat.le_of_dvd (by omega) hja1
        have hjs : j ≤ s := by
          by_contra hjs
          have : 2 ^ (s + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have hl' := hl's (by omega)
        have hs2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hjs2 : 2 ^ j ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hjs
        have hL : 2 ^ j ≤ 2 * l' + 1 - b := by omega
        have h4 : 2 ^ j * 2 ^ h ≤ (2 * l' + 1 - b) * 2 ^ h := Nat.mul_le_mul hL (le_refl _)
        have h5 : 2 ^ h * 2 ^ j ≤ d := by rw [Nat.mul_comm]; omega
        have h6 : 2 ^ h ≤ d / 2 ^ j := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).2 h5
        omega
      · have : 1 * 2 ^ k ≤ (d % 2 ^ j) * 2 ^ k := Nat.mul_le_mul hr0 (le_refl _)
        generalize d / 2 ^ j = Q at *
        omega

/-- `ℓu < n` holds automatically for `ℓ ≤ 2l + 1`, `l < 2^(h−2)`. -/
theorem block_start_lt (h l ℓ : ℕ) (hh : 4 ≤ h) (hl : l < 2 ^ (h - 2)) (hℓ : ℓ = 2 * l ∨ ℓ = 2 * l + 1) :
    ℓ * 2 ^ h < 2 ^ (2 * h - 1) - 1 := by
  have h2m : 2 ^ (2 * h - 1) = 2 * 2 ^ (h - 2) * 2 ^ h := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hℓ' : ℓ + 1 ≤ 2 * 2 ^ (h - 2) := by omega
  have h1 : (ℓ + 1) * 2 ^ h ≤ 2 * 2 ^ (h - 2) * 2 ^ h := Nat.mul_le_mul hℓ' (le_refl _)
  have h16 : 16 ≤ 2 ^ h := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
  rw [Nat.add_mul, Nat.one_mul] at h1
  rw [h2m]
  omega

/-- **Main theorem (File B), h-form.** For `h ≥ 4` (`m = 2h − 1`), every `l < 2^(h−2)`, `ℓ ∈ {2l, 2l+1}` and every
`a` with `a + 2 ≤ u / 2^(t'(l)+1)` (i.e. `0 ≤ a ≤ u/2^(t'(l)+1) − 2`), the point `ℓu + a` lies in `T(C^⊥_{u−1})`. -/
theorem block_law (h : ℕ) (hh : 4 ≤ h) (l : ℕ) (hl : l < 2 ^ (h - 2)) (ℓ : ℕ) (hℓ : ℓ = 2 * l ∨ ℓ = 2 * l + 1)
    (a : ℕ) (ha : a + 2 ≤ 2 ^ h / 2 ^ (tp h l + 1)) :
    inT (2 * h - 1) (2 ^ h - 1) (ℓ * 2 ^ h + a) := by
  obtain ⟨l', hl'def⟩ : ∃ l', 2 ^ (h - 2) - 1 - l = l' := ⟨_, rfl⟩
  have hl'sum : l + 1 + l' = 2 ^ (h - 2) := by omega
  unfold tp at ha
  rw [hl'def] at ha
  obtain ⟨s, hsdef⟩ : ∃ s, Nat.size l' = s := ⟨_, rfl⟩
  have hs : s ≤ h - 2 := by rw [← hsdef]; exact Nat.size_le.2 (by omega)
  have hl's : 1 ≤ s → 2 ^ (s - 1) ≤ l' := fun h1 => Nat.lt_size.1 (by omega)
  rw [hsdef, Nat.pow_div (x := 2) (m := h) (n := h - 2 - s + 1) (by omega) (by norm_num)] at ha
  rw [show h - (h - 2 - s + 1) = s + 1 by omega] at ha
  obtain ⟨b, hb, rfl⟩ : ∃ b, b ≤ 1 ∧ ℓ = 2 * l + b := by
    rcases hℓ with rfl | rfl
    · exact ⟨0, by omega, by ring⟩
    · exact ⟨1, le_refl 1, rfl⟩
  have hsh : 2 ^ (s + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨a', haa⟩ : ∃ a', a + 1 + a' = 2 ^ h := ⟨2 ^ h - 1 - a, by omega⟩
  have h2m : 2 ^ (2 * h - 1) = 2 * 2 ^ (h - 2) * 2 ^ h := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hsum : (2 * l + b) + (2 * l' + 1 - b) + 1 = 2 * 2 ^ (h - 2) := by omega
  have hprod : ((2 * l + b) + (2 * l' + 1 - b) + 1) * 2 ^ h = 2 * 2 ^ (h - 2) * 2 ^ h := by rw [hsum]
  have hcd : (2 * l + b) * 2 ^ h + a + ((2 * l' + 1 - b) * 2 ^ h + a') + 1 = 2 ^ (2 * h - 1) := by
    rw [h2m, ← hprod]
    generalize 2 * l' + 1 - b = L' at *
    generalize 2 * l + b = L at *
    nlinarith [haa]
  unfold inT
  by_cases hc0 : (2 * l + b) * 2 ^ h + a = 0
  · exact Or.inl hc0
  · exact Or.inr (core h s l' b a a' _ _ hh hs hl's hb ha haa hcd rfl (by omega))

/-- **Main theorem (File B), odd-m form.** For every odd `m ≥ 7`, with `h = (m+1)/2` and `u = 2^h`, every
`l < 2^(h−2)`, `ℓ ∈ {2l, 2l+1}` and every `0 ≤ a ≤ u/2^(t'(l)+1) − 2`, `ℓu + a ∈ T(C^⊥_{u−1})`. -/
theorem block_law_odd (m : ℕ) (hm : Odd m) (hm7 : 7 ≤ m) (l : ℕ) (hl : l < 2 ^ ((m + 1) / 2 - 2)) (ℓ : ℕ)
    (hℓ : ℓ = 2 * l ∨ ℓ = 2 * l + 1) (a : ℕ) (ha : a + 2 ≤ 2 ^ ((m + 1) / 2) / 2 ^ (tp ((m + 1) / 2) l + 1)) :
    inT m (2 ^ ((m + 1) / 2) - 1) (ℓ * 2 ^ ((m + 1) / 2) + a) := by
  obtain ⟨r, rfl⟩ := hm
  have e : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  rw [e] at hl ha ⊢
  have := block_law (r + 1) (by omega) l hl ℓ hℓ a ha
  rwa [show 2 * (r + 1) - 1 = 2 * r + 1 by omega] at this

/-- Sanity checks at m = 7 (h = 4, u = 16, n = 127): the intended head of block ℓ = 1 is [16, 22]. -/
example : ∀ a < 7, inT 7 15 (16 + a) := by unfold inT; decide
example : ¬ inT 7 15 (16 + 7) := by unfold inT; decide

end BlockLaw

#print axioms BlockLaw.block_law
#print axioms BlockLaw.block_law_odd
#print axioms BlockLaw.rot_mod
