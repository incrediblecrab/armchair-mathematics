```lean
import Mathlib

noncomputable section

open scoped BigOperators Classical

namespace CFHBridge

abbrev A := Polynomial ℤ
abbrev Row (P : Type*) := P → A
local notation "X₀" => (Polynomial.X : A)

variable {P : Type*} [Fintype P] [PartialOrder P]

def below (t : P) : Finset P := Finset.univ.filter (· < t)

-- Right incidence convolution with a unit-diagonal kernel whose strict
-- entry on [p,t] is w (r t - r p).
def act (r : P → ℕ) (w : ℕ → A) (f : Row P) (t : P) : A :=
  f t + ∑ p ∈ below t, w (r t - r p) * f p

def revWeight (d : ℕ) : A := (-X₀) ^ d
def signWeight (d : ℕ) : A := (-1) ^ d

-- The sign-twisted reverse of χ = ζ⁻¹ ζ.rev is Z(-X)⁻¹ Z(-1).
def signedReverse (r : P → ℕ) (f : Row P) : Row P :=
  act r signWeight (Function.invFun (act r revWeight) f)

private def quotient (v : A) : A :=
  Function.invFun (fun u : A => (1 - X₀) * u) v

-- (1-X)(-κ̄) = κ - Xδ, including on the diagonal.
def negativeReduced (r : P → ℕ) (f : Row P) (t : P) : A :=
  quotient (signedReverse r f t - X₀ * f t)

def delta (s : P) (t : P) : A := if t = s then 1 else 0

def paperDualChow (r : P → ℕ) (s t : P) : A :=
  Function.invFun (negativeReduced r) (delta s) t

private def solve (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (b : Row P) (t : P) : A :=
  b t - ∑ p : P, if _h : p < t then
    w (r t - r p) * solve r hr w b p else 0
termination_by r t
decreasing_by apply hr; assumption

private theorem solve_entry (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (b : Row P) (t : P) :
    solve r hr w b t =
      b t - ∑ p ∈ below t, w (r t - r p) * solve r hr w b p := by
  rw [solve]
  simp [below, Finset.sum_filter]

private theorem solve_act (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A)
    (f : Row P) : solve r hr w (act r w f) = f := by
  suffices h : ∀ n : ℕ, ∀ t : P, r t = n → solve r hr w (act r w f) t = f t by
    funext t
    exact h _ t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have hs :
        (∑ p ∈ below t, w (r t - r p) * solve r hr w (act r w f) p) =
          ∑ p ∈ below t, w (r t - r p) * f p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hpt : p < t := (Finset.mem_filter.mp hp).2
      have hlt := hr hpt
      rw [ih (r p) (by omega) p rfl]
    rw [solve_entry, hs]
    unfold act
    abel

private def tri (r : P → ℕ) (hr : StrictMono r) (w : ℕ → A) :
    Row P ≃ Row P where
  toFun := act r w
  invFun := solve r hr w
  left_inv := solve_act r hr w
  right_inv := by
    intro b
    funext t
    change solve r hr w b t + _ = b t
    rw [solve_entry]
    abel

private theorem kernel_on_rev (r : P → ℕ) (hr : StrictMono r) (f : Row P) :
    signedReverse r (act r revWeight f) = act r signWeight f := by
  have hi : Function.Injective (act r revWeight) := (tri r hr revWeight).injective
  exact congrArg (act r signWeight) (Function.leftInverse_invFun hi f)

private theorem quotient_mul (u : A) : quotient ((1 - X₀) * u) = u := by
  have hn : (1 - X₀ : A) ≠ 0 := by
    intro h
    have e := congrArg (fun p : A => p.eval 0) h
    simpa using e
  exact Function.leftInverse_invFun
    (show Function.Injective (fun p : A => (1 - X₀) * p) from
      fun _ _ h => mul_left_cancel₀ hn h) u

private def G : ℕ → A
  | 0 => 1
  | n + 1 => revWeight (n + 1) - G n

private theorem G_reduce (n : ℕ) :
    (1 - X₀) * G n = signWeight n - X₀ * revWeight n := by
  induction n with
  | zero => simp [G, revWeight, signWeight]
  | succ n ih =>
    change (1 - X₀) * (revWeight (n + 1) - G n) = _
    rw [mul_sub, ih]
    simp only [revWeight, signWeight, pow_succ]
    ring

private theorem G_act (r : P → ℕ) (f : Row P) (t : P) :
    (1 - X₀) * act r G f t = act r signWeight f t - X₀ * act r revWeight f t := by
  simp only [act, mul_add, Finset.mul_sum, ← mul_assoc, G_reduce]
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib]
  abel

private theorem reduced_on_rev (r : P → ℕ) (hr : StrictMono r) (f : Row P) :
    negativeReduced r (act r revWeight f) = act r G f := by
  funext t
  unfold negativeReduced
  rw [kernel_on_rev r hr, ← G_act, quotient_mul]

theorem negativeReduced_bijective (r : P → ℕ) (hr : StrictMono r) :
    Function.Bijective (negativeReduced r) := by
  have h : negativeReduced r = ⇑((tri r hr revWeight).symm.trans (tri r hr G)) := by
    funext f
    obtain ⟨u, hu⟩ := (tri r hr revWeight).surjective f
    subst f
    exact (reduced_on_rev r hr u).trans
      (congrArg (act r G) ((tri r hr revWeight).symm_apply_apply u).symm)
  rw [h]
  exact ((tri r hr revWeight).symm.trans (tri r hr G)).bijective

def pick (r : P → ℕ) (i : ℕ) (f : Row P) (t : P) : A :=
  ∑ p ∈ Finset.univ.filter (fun p : P => r p = i ∧ p ≤ t), f p

private def diag (r : P → ℕ) (f : ℕ → Row P) (t : P) : A := f (r t) t

private def history (r : P → ℕ) (c : A) (f : ℕ → Row P) : ℕ → Row P
  | 0 => 0
  | n + 1 => fun t => c * (history r c f n t + pick r n (f n) t)

private theorem history_sum (r : P → ℕ) (c : A) (f : ℕ → Row P) (n : ℕ) (t : P) :
    history r c f n t =
      ∑ p : P, if r p < n ∧ p ≤ t then c ^ (n - r p) * f (r p) p else 0 := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history, ih, pick, Finset.sum_filter, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : r p < n
    · have hs : n + 1 - r p = (n - r p) + 1 := by omega
      have hn : r p ≠ n := by omega
      by_cases ht : p ≤ t <;>
        simp [hp, hn, ht, Nat.lt_succ_of_lt hp, hs, pow_succ] <;> ring
    · by_cases he : r p = n
      · by_cases ht : p ≤ t <;> simp [he, ht]
      · have hn : ¬ r p < n + 1 := by omega
        simp [hp, he, hn]

private theorem act_diag (r : P → ℕ) (hr : StrictMono r) (c : A)
    (f : ℕ → Row P) (t : P) :
    act r (fun d => c ^ d) (diag r f) t =
      diag r f t + history r c f (r t) t := by
  rw [act, below, Finset.sum_filter, history_sum]
  apply congrArg (fun v : A => diag r f t + v)
  apply Finset.sum_congr rfl
  intro p _
  have h : (r p < r t ∧ p ≤ t) ↔ p < t :=
    ⟨fun ⟨hl, he⟩ => lt_of_le_of_ne he (fun e => hl.ne (congrArg r e)),
     fun hl => ⟨hr hl, hl.le⟩⟩
  simp only [h, diag]

-- These are the two registers of the stage-four computation.
def write (r : P → ℕ) (b : ℕ → Row P) : ℕ → Row P × Row P
  | 0 => (0, 0)
  | n + 1 =>
    let s := write r b n
    let v := s.1 + pick r n (b n + s.2 - s.1)
    ((-X₀) • v, v - s.2)

def output (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) : Row P :=
  b n + (write r b n).2

private def aug (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) : Row P :=
  output r b n - (write r b n).1

private theorem histories (r : P → ℕ) (b : ℕ → Row P) (n : ℕ) (t : P) :
    history r (-X₀) (aug r b) n t = (write r b n).1 t ∧
    history r (-1) (aug r b) n t =
      (write r b n).1 t + (X₀ - 1) * (write r b n).2 t := by
  induction n with
  | zero => simp [history, write]
  | succ n ih =>
    let s := write r b n
    let v := pick r n (aug r b n) t
    change
      (-X₀) * (history r (-X₀) (aug r b) n t + v) = (-X₀) * (s.1 t + v) ∧
      (-1 : A) * (history r (-1) (aug r b) n t + v) =
        (-X₀) * (s.1 t + v) + (X₀ - 1) * ((s.1 t + v) - s.2 t)
    rw [ih.1, ih.2]
    constructor <;> dsimp only [s] <;> ring

private theorem reduced_output (r : P → ℕ) (hr : StrictMono r) (b : ℕ → Row P) :
    negativeReduced r (diag r (output r b)) = diag r b := by
  have he : act r revWeight (diag r (aug r b)) = diag r (output r b) := by
    funext t
    change act r (fun d => (-X₀) ^ d) (diag r (aug r b)) t = _
    rw [act_diag r hr, (histories r b (r t) t).1]
    change (output r b (r t) t - (write r b (r t)).1 t) + (write r b (r t)).1 t = _
    exact sub_add_cancel _ _
  have hk : signedReverse r (diag r (output r b)) =
      act r signWeight (diag r (aug r b)) := by
    rw [← he, kernel_on_rev r hr]
  funext t
  unfold negativeReduced
  rw [hk]
  change quotient
    (act r (fun d => (-1 : A) ^ d) (diag r (aug r b)) t -
      X₀ * diag r (output r b) t) = _
  rw [act_diag r hr, (histories r b (r t) t).2]
  apply Eq.trans _ (quotient_mul (diag r b t))
  apply congrArg quotient
  simp only [diag, aug, output, Pi.sub_apply, Pi.add_apply]
  ring

def seed (s : P) : ℕ → Row P
  | 0 => delta s
  | _ + 1 => 0

theorem paper_eq_register (r : P → ℕ) (hr : StrictMono r) (s t : P) (hs : r s = 0) :
    paperDualChow r s t = output r (seed s) (r t) t := by
  have hd : diag r (seed s) = delta s := by
    funext p
    by_cases h : p = s
    · subst p
      simp [diag, hs, seed]
    · cases he : r p <;> simp [diag, seed, delta, he, h]
  have h := Function.leftInverse_invFun (negativeReduced_bijective r hr).1
    (diag r (output r (seed s)))
  rw [reduced_output r hr, hd] at h
  exact congrFun h t

abbrev Flats {E : Type*} (M : Matroid E) := {S : Set E // M.IsFlat S}

private noncomputable instance flatEnumeration {E : Type*} [Finite E] (M : Matroid E) :
    Fintype (Flats M) := Fintype.ofFinite _

theorem flat_root_transfer {E : Type*} [Finite E] (M : Matroid E)
    (r : Flats M → ℕ) (hr : StrictMono r) (s t : Flats M) (hs : r s = 0)
    (h : ∃ z : ℂ, z.im ≠ 0 ∧
      (output r (seed s) (r t) t).eval₂ (Int.castRingHom ℂ) z = 0) :
    ∃ z : ℂ, z.im ≠ 0 ∧ (paperDualChow r s t).eval₂ (Int.castRingHom ℂ) z = 0 := by
  rwa [paper_eq_register r hr s t hs]

end CFHBridge

#print axioms CFHBridge.negativeReduced_bijective
#print axioms CFHBridge.paper_eq_register
#print axioms CFHBridge.flat_root_transfer
```

This gives the incidence-to-register identity and conditional root transfer on Mathlib matroid flats, **not** `caiolo_ferroni_hoster_7_3_false`: the supplied stage files stop midway through `s4-flags-a1.lean` and include neither `s6-roots-a5.lean` nor an `s6-definition` file.
