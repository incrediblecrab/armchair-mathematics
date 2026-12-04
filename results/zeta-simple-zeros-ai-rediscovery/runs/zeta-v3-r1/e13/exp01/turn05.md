```lean
namespace MollifierDiagonal.LocalDiagonal

noncomputable section

def bit : Bool → ℕ
  | false => 0
  | true => 1

@[ext] structure Entry where
  h : Bool
  k : Bool
  m : ℕ
  n : ℕ
  balance : bit h + m = bit k + n

def entry (a b : Bool) (j : ℕ) : Entry :=
  ⟨a, b, j + (bit b - bit a), j + (bit a - bit b), by
    cases a <;> cases b <;> simp [bit] <;> omega⟩

abbrev Branch := (ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)

def decode : Branch → Entry
  | .inl (.inl j) => entry false false j
  | .inl (.inr j) => entry true false j
  | .inr (.inl j) => entry false true j
  | .inr (.inr j) => entry true true j

def encode (e : Entry) : Branch :=
  match e.h, e.k with
  | false, false => .inl (.inl (min e.m e.n))
  | true, false => .inl (.inr (min e.m e.n))
  | false, true => .inr (.inl (min e.m e.n))
  | true, true => .inr (.inr (min e.m e.n))

def enumeration : Branch ≃ Entry where
  toFun := decode
  invFun := encode
  left_inv := by
    intro t
    rcases t with t | t <;> rcases t with j | j <;>
      simp [encode, decode, entry, bit] <;> omega
  right_inv := by
    rintro ⟨a, b, m, n, h⟩
    have hm : min m n + (bit b - bit a) = m := by
      cases a <;> cases b <;> simp [bit] at h ⊢ <;> omega
    have hn : min m n + (bit a - bit b) = n := by
      cases a <;> cases b <;> simp [bit] at h ⊢ <;> omega
    have he : entry a b (min m n) = (⟨a, b, m, n, h⟩ : Entry) := by
      apply Entry.ext <;> first | rfl | exact hm | exact hn
    cases a <;> cases b <;> exact he

def weight (H K M N : ℂ) (e : Entry) : ℂ :=
  (if e.h then -H else 1) * (if e.k then -K else 1) * M^e.m * N^e.n

def values (W X Y Z : ℂ) : Branch → ℂ :=
  Sum.elim (Sum.elim (fun j : ℕ => W^j) (fun j : ℕ => (-X) * W^j))
    (Sum.elim (fun j : ℕ => (-Y) * W^j) (fun j : ℕ => Z * W^j))

theorem weight_enumeration (H K M N : ℂ) :
    (fun j => weight H K M N (enumeration j)) =
      values (M*N) (H*N) (K*M) (H*K) := by
  funext j
  change weight H K M N (decode j) = _
  rcases j with j | j <;> rcases j with l | l <;>
    simp [decode, entry, bit, weight, values, mul_pow, pow_succ] <;> ring

private theorem pairSum {ι τ : Type} {f : ι → ℂ} {g : τ → ℂ} {a b : ℂ}
    (hf : HasSum f a) (hg : HasSum g b) : HasSum (Sum.elim f g) (a+b) := by
  first | exact hf.sum_elim hg | exact?

theorem branch_sum {W : ℂ} (hW : ‖W‖ < 1) (X Y Z : ℂ) :
    HasSum (values W X Y Z) ((1-X-Y+Z)/(1-W)) := by
  let a := (1-W)⁻¹
  have h : HasSum (fun j : ℕ => W^j) a := hasSum_geometric_of_norm_lt_one hW
  rw [show (1-X-Y+Z)/(1-W) = (a + (-X)*a) + ((-Y)*a + Z*a) by
    dsimp [a]; ring]
  exact pairSum (pairSum h (h.mul_left (-X))) (pairSum (h.mul_left (-Y)) (h.mul_left Z))

theorem entries_sum (H K M N : ℂ) (hW : ‖M*N‖ < 1) :
    HasSum (weight H K M N) ((1-H*N-K*M+H*K)/(1-M*N)) := by
  have hs : HasSum (fun j => weight H K M N (enumeration j))
      ((1-H*N-K*M+H*K)/(1-M*N)) := by
    rw [weight_enumeration]
    exact branch_sum hW _ _ _
  first | exact enumeration.hasSum_iff.mp hs | exact enumeration.hasSum_iff.mpr hs

def halfWeight (p : ℝ) (x : ℂ) : ℂ := (p : ℂ) ^ (-(1/2 : ℂ) - x)

def twistWeight (p : ℝ) (x y : ℂ) : ℂ := (p : ℂ) ^ (-1-x-y)

theorem halfWeight_mul {p : ℝ} (hp : 0 < p) (x y : ℂ) :
    halfWeight p x * halfWeight p y = twistWeight p x y := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [halfWeight, twistWeight, Complex.cpow_def_of_ne_zero hp']
  rw [← Complex.exp_add]
  congr 1 <;> ring

theorem shifted_local_sum {p : ℝ} (hp : 1 < p) (u v α β : ℂ)
    (hαβ : -1 < α.re + β.re) :
    HasSum (weight (halfWeight p u) (halfWeight p v) (halfWeight p α) (halfWeight p β))
      ((1 - twistWeight p u β - twistWeight p v α + twistWeight p u v) /
        (1 - twistWeight p α β)) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hw : ‖twistWeight p α β‖ < 1 := by
    rw [twistWeight, Complex.norm_cpow_eq_rpow_re_of_pos hp₀, Real.rpow_def_of_pos hp₀]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr
      (mul_neg_of_pos_of_neg (Real.log_pos hp) (show -1 - α.re - β.re < 0 by linarith))
  have hg : ‖halfWeight p α * halfWeight p β‖ < 1 := by rwa [halfWeight_mul hp₀]
  simpa only [halfWeight_mul hp₀] using
    entries_sum (halfWeight p u) (halfWeight p v) (halfWeight p α) (halfWeight p β) hg

end
end MollifierDiagonal.LocalDiagonal

namespace MollifierDiagonal

theorem answer (κ : ℝ) (hκ : κ = 0) : SimpleCriticalLowerDensityAtLeast κ :=
  density_of_nonpos (le_of_eq hκ)

end MollifierDiagonal
```
