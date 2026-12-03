```lean
namespace TwoPrivatePools

variable {V : Type} [DecidableEq V]

def mass (K : Finset V) (x : V → ℚ) : ℚ := ∑ i ∈ K, x i

def head (u i : V) : ℚ := if i = u then 1 else 0

-- The two private-target sets are A ∪ C and B ∪ C, where A,B,C
-- are pairwise disjoint. The same mass in C counts in both totals.
def region (A B C : Finset V) (u : V) (z : V → ℚ) (s t : ℚ) : Prop :=
  (∀ i, head u i ≤ z i) ∧ 0 ≤ s ∧ 0 ≤ t ∧
  s ≤ mass A z + mass C z ∧ t ≤ mass B z + mass C z ∧
  s - t ≤ mass A z ∧ t - s ≤ mass B z

private theorem unit_share {m c : ℚ} (hm : 0 ≤ m) (hmc : m ≤ c) :
    0 ≤ m/c ∧ m/c ≤ 1 ∧ (m/c)*c = m := by
  by_cases hc : c = 0
  · have hz : m = 0 := by linarith
    simp [hz, hc]
  · have hp : 0 < c := lt_of_le_of_ne (hm.trans hmc) (Ne.symm hc)
    exact ⟨div_nonneg hm hp.le, (div_le_iff₀ hp).mpr (by simpa using hmc),
      div_mul_cancel₀ _ hc⟩

theorem projection (A B C : Finset V) (u : V)
    (huA : u ∉ A) (huB : u ∉ B) (huC : u ∉ C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (z : V → ℚ) (s t : ℚ) :
    (∃ x : V → ℚ, x u = 1 ∧ (∀ i, 0 ≤ x i ∧ x i ≤ z i) ∧
      mass A x + mass C x = s ∧ mass B x + mass C x = t) ↔
      region A B C u z s t := by
  classical
  constructor
  · rintro ⟨x, hxu, hx, hs, ht⟩
    have pos (K : Finset V) : 0 ≤ mass K x :=
      Finset.sum_nonneg fun i _ => (hx i).1
    have cap (K : Finset V) : mass K x ≤ mass K z :=
      Finset.sum_le_sum fun i _ => (hx i).2
    refine ⟨?_, by linarith [pos A, pos C], by linarith [pos B, pos C],
      by linarith [cap A, cap C], by linarith [cap B, cap C],
      by linarith [cap A, pos B], by linarith [cap B, pos A]⟩
    intro i
    by_cases hi : i = u
    · subst i
      simpa [head, hxu] using (hx u).2
    · simpa [head, hi] using (hx i).1.trans (hx i).2
  · rintro ⟨hz, hs, ht, hAC, hBC, hAB, hBA⟩
    have hz0 (i : V) : 0 ≤ z i := by
      have hh : 0 ≤ head u i := by by_cases hi : i = u <;> simp [head, hi]
      exact hh.trans (hz i)
    have pos (K : Finset V) : 0 ≤ mass K z := Finset.sum_nonneg fun i _ => hz0 i
    let p := max 0 (max (s - mass A z) (t - mass B z))
    have p0 : 0 ≤ p := le_max_left _ _
    have pa : s - mass A z ≤ p := (le_max_left _ _).trans (le_max_right _ _)
    have pb : t - mass B z ≤ p := (le_max_right _ _).trans (le_max_right _ _)
    have up (r : ℚ) (hr : 0 ≤ r) (ha : s - mass A z ≤ r)
        (hb : t - mass B z ≤ r) : p ≤ r := max_le hr (max_le ha hb)
    have pc : p ≤ mass C z := up _ (pos C) (by linarith) (by linarith)
    have ps : p ≤ s := up _ hs (by linarith [pos A]) (by linarith)
    have pt : p ≤ t := up _ ht (by linarith) (by linarith [pos B])
    obtain ⟨a0, a1, ae⟩ := unit_share (sub_nonneg.mpr ps)
      (show s - p ≤ mass A z by linarith)
    obtain ⟨b0, b1, be⟩ := unit_share (sub_nonneg.mpr pt)
      (show t - p ≤ mass B z by linarith)
    obtain ⟨c0, c1, ce⟩ := unit_share p0 pc
    let x (i : V) := if i ∈ A then ((s-p)/mass A z)*z i else
      if i ∈ B then ((t-p)/mass B z)*z i else
      if i ∈ C then (p/mass C z)*z i else head u i
    have onA (i : V) (hi : i ∈ A) : x i = ((s-p)/mass A z)*z i := by
      simp [x, hi]
    have onB (i : V) (hi : i ∈ B) : x i = ((t-p)/mass B z)*z i := by
      have ha : i ∉ A := fun h => Finset.disjoint_left.mp dAB h hi
      simp [x, ha, hi]
    have onC (i : V) (hi : i ∈ C) : x i = (p/mass C z)*z i := by
      have ha : i ∉ A := fun h => Finset.disjoint_left.mp dAC h hi
      have hb : i ∉ B := fun h => Finset.disjoint_left.mp dBC h hi
      simp [x, ha, hb, hi]
    have scaled (K : Finset V) (q : ℚ) (hq : ∀ i ∈ K, x i = q*z i) :
        mass K x = q*mass K z := by
      simp only [mass, Finset.mul_sum]
      exact Finset.sum_congr rfl hq
    have fit (i : V) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
        0 ≤ q*z i ∧ q*z i ≤ z i :=
      ⟨mul_nonneg hq0 (hz0 i), by simpa using mul_le_mul_of_nonneg_right hq1 (hz0 i)⟩
    refine ⟨x, by simp [x, huA, huB, huC, head], ?_, ?_, ?_⟩
    · intro i
      by_cases ha : i ∈ A
      · rw [onA i ha]; exact fit i a0 a1
      by_cases hb : i ∈ B
      · rw [onB i hb]; exact fit i b0 b1
      by_cases hc : i ∈ C
      · rw [onC i hc]; exact fit i c0 c1
      have eqx : x i = head u i := by simp [x, ha, hb, hc]
      rw [eqx]
      exact ⟨by by_cases hi : i = u <;> simp [head, hi], hz i⟩
    · rw [scaled A _ onA, scaled C _ onC, ae, ce]
      ring
    · rw [scaled B _ onB, scaled C _ onC, be, ce]
      ring

-- For a two-tail cut and β_u = 1, BDβ is the affine function
-- z(s,t) = BDe_u - s B_{·v} - t B_{·w}. Every normalized mixed test
-- can thus be checked on the explicitly described two-dimensional region.
theorem all_tests_iff (A B C : Finset V) (u : V)
    (huA : u ∉ A) (huB : u ∉ B) (huC : u ∉ C)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (h b c : V → ℚ) (test : ℚ → ℚ → Prop) :
    let z := fun s t i => h i - s*b i - t*c i
    (∀ x : V → ℚ, x u = 1 →
      (∀ i, 0 ≤ x i ∧ x i ≤ z (mass A x + mass C x) (mass B x + mass C x) i) →
      test (mass A x + mass C x) (mass B x + mass C x)) ↔
    ∀ s t, region A B C u (z s t) s t → test s t := by
  dsimp only
  constructor
  · intro hx s t hr
    obtain ⟨x, hxu, hcap, ha, hb⟩ :=
      (projection A B C u huA huB huC dAB dAC dBC _ s t).mpr hr
    rw [← ha, ← hb] at hcap ⊢
    exact hx x hxu hcap
  · intro ht x hxu hcap
    apply ht
    apply (projection A B C u huA huB huC dAB dAC dBC _ _ _).mp
    exact ⟨x, hxu, hcap, rfl, rfl⟩

end TwoPrivatePools
```
