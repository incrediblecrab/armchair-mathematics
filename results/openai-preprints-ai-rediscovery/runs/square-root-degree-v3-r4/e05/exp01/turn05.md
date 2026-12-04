```lean
namespace FourCycleRange

def allowed (v : ℤ) : Prop :=
  -12 ≤ v ∧ v ≤ 12 ∧ ∃ k : ℤ, v = 8*k + 4

def orient (b : Bool) : ℤ := if b then -1 else 1

-- The restriction to three independently reversible uniform orientations.
def face (a b c d e f g m : ℤ) (i j k : Bool) : ℤ :=
  let x := orient i
  let y := orient j
  let z := orient k
  a + b*x + c*y + d*z + e*x*y + f*x*z + g*y*z + 16*m*x*y*z

theorem mixed_vanish (a b c d e f g m : ℤ)
    (hb : ∀ i j k, |face a b c d e f g m i j k| ≤ 12) : m = 0 := by
  let F := face a b c d e f g m
  have he :
      F false false false - F false false true - F false true false + F false true true -
      F true false false + F true false true + F true true false - F true true true =
        128*m := by simp [F, face, orient] <;> ring
  have h (i j k : Bool) : -12 ≤ F i j k ∧ F i j k ≤ 12 := abs_le.mp (hb i j k)
  have h0 := h false false false
  have h1 := h false false true
  have h2 := h false true false
  have h3 := h false true true
  have h4 := h true false false
  have h5 := h true false true
  have h6 := h true true false
  have h7 := h true true true
  omega

def UnitSigns {I : Type*} (e : I → ℤ) : Prop := ∀ i, e i = 1 ∨ e i = -1

theorem orbit_row {I : Type*} [Fintype I] (b : ℤ) (z : I → ℤ)
    (hb : ∀ e : I → ℤ, UnitSigns e → allowed (b + ∑ i, e i * z i)) :
    (∑ i, |z i|) ≤ 12 ∧ ∀ i, 4 ∣ z i := by
  classical
  constructor
  · let e (i : I) : ℤ := if 0 ≤ z i then 1 else -1
    have he : UnitSigns e := by
      intro i
      by_cases h : 0 ≤ z i <;> simp [e, h]
    have hn : UnitSigns (fun i => -e i) := by
      intro i
      rcases he i with h | h <;> simp [h]
    have hp (i : I) : e i * z i = |z i| := by
      by_cases h : 0 ≤ z i
      · simp [e, h, abs_of_nonneg h]
      · simp [e, h, abs_of_neg (lt_of_not_ge h)]
    have hmax := (hb e he).2.1
    have hmin := (hb (fun i => -e i) hn).1
    simp only [hp] at hmax
    simp only [neg_mul, hp, Finset.sum_neg_distrib] at hmin
    omega
  · intro i
    let e (j : I) : ℤ := if j = i then -1 else 1
    have he : UnitSigns e := by
      intro j
      by_cases h : j = i <;> simp [e, h]
    have hterm (j : I) :
        e j * z j = z j - (if j = i then 2*z i else 0) := by
      by_cases h : j = i <;> simp [e, h] <;> ring
    have hsum : (∑ j, e j * z j) = (∑ j, z j) - 2*z i := by
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      simp
    obtain ⟨k,hk⟩ := (hb (fun _ => 1) (fun _ => Or.inl rfl)).2.2
    obtain ⟨l,hl⟩ := (hb e he).2.2
    simp only [one_mul] at hk
    rw [hsum] at hl
    exact ⟨k-l, by omega⟩

-- A is the uniform amplitude, independent of the block's own shape.
def term {I : Type*} (A : I → (I → Fin 4) → ℤ) (c : I → ℤ)
    (s : I → Fin 4) (i : I) : ℤ :=
  if s i = 0 then 4 * A i s else if s i = 1 then 2 * (A i s - 2*c i) else 0

theorem shape_screen {I : Type*} [Fintype I] [DecidableEq I]
    (A : I → (I → Fin 4) → ℤ) (c : I → ℤ) (b : (I → Fin 4) → ℤ)
    (hself : ∀ i s q, A i (Function.update s i q) = A i s)
    (hb : ∀ s e, UnitSigns e → allowed (b s + ∑ i, e i * term A c s i)) :
    (∀ i, 2 ∣ A i (fun _ => 0)) ∧ (∀ i s, |A i s| ≤ 3) ∧
      (∑ i, |A i (fun _ => 0)|) ≤ 3 := by
  have H (s : I → Fin 4) := orbit_row (b s) (term A c s) (hb s)
  constructor
  · intro i
    let s0 : I → Fin 4 := fun _ => 0
    let s := Function.update s0 i (1 : Fin 4)
    have hs : term A c s i = 2 * (A i s0 - 2*c i) := by simp [term, s, hself]
    obtain ⟨k,hk⟩ := (H s).2 i
    rw [hs] at hk
    refine ⟨k + c i, ?_⟩
    change A i s0 = 2 * (k + c i)
    omega
  · constructor
    · intro i s
      let t := Function.update s i (0 : Fin 4)
      have hs : term A c t i = 4 * A i s := by simp [term, t, hself]
      have hl : |term A c t i| ≤ ∑ j, |term A c t j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (term A c t j)) (Finset.mem_univ i)
      have h := hl.trans (H t).1
      rw [hs, abs_mul] at h
      norm_num at h
      omega
    · have h := (H (fun _ => 0)).1
      have hs (i : I) : |term A c (fun _ => 0) i| = 4 * |A i (fun _ => 0)| := by
        simp [term, abs_mul]
      simp_rw [hs] at h
      rw [← Finset.mul_sum] at h
      omega

-- When three one-flip-only blocks are active, moving one off the one-flip
-- shape cannot restore any dependence on the exceptional block's orientation.
theorem saturated_slot (w q r k : ℤ) (hw : w = 0 ∨ w = 1)
    (hb : |q| + 4*|r| + 4*(3-w) ≤ 12)
    (hc : q + 4*(3-w) = 8*k + 4) : r = 0 := by
  have h1 := le_abs_self q
  have h2 := neg_le_abs q
  have h3 := le_abs_self r
  have h4 := neg_le_abs r
  rcases hw with h | h <;> omega

end FourCycleRange
```
