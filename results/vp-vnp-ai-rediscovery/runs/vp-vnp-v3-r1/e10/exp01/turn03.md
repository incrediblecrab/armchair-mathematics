```lean
namespace LBAdjoint

def bump {A : Type} [CommRing A] (c : ℕ → A) (i : ℕ) (x : A) (j : ℕ) : A :=
  c j + if j = i then x else 0

theorem dot_bump {A : Type} [CommRing A] {t i : ℕ} (hi : i < t)
    (c : ℕ → A) (x : A) (w : ℕ → A) :
    (∑ j ∈ Finset.range t, bump c i x j * w j) =
      (∑ j ∈ Finset.range t, c j * w j) + x * w i := by
  classical
  calc
    _ = ∑ j ∈ Finset.range t, (c j * w j + if j = i then x * w i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [bump, h, add_mul]
    _ = _ := by simp [Finset.sum_add_distrib, hi]

theorem bump_mem {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (T : Submodule K A) {c : ℕ → A} {i j : ℕ} {x : A}
    (hc : c j ∈ T) (hx : x ∈ T) : bump c i x j ∈ T := by
  unfold bump
  exact T.add_mem hc (by split <;> first | exact hx | exact T.zero_mem)

theorem reverseSweep {K A I : Type} [Field K] [CommRing A] [Algebra K A]
    (Reach : ℕ → Submodule K A → Prop)
    (idle : ∀ {m W}, Reach m W → Reach (m+1) W)
    (prod : ∀ {m W} {x y : A}, Reach m W → x ∈ W → y ∈ W →
      ∃ T, Reach (m+1) T ∧ W ≤ T ∧ x*y ∈ T)
    (v : ℕ → A) (w : ℕ → I → A) {N o m₀ : ℕ} (ho : o < N)
    (gates : ∀ t < N,
      (∀ u, w t u = 0 ∨ w t u = 1) ∨
      (∃ i < t, ∃ j < t, ∀ u, w t u = w i u + w j u) ∨
      (∃ i < t, ∃ j < t, ∀ u, w t u = v j * w i u + v i * w j u))
    (W₀ : Submodule K A) (h₀ : Reach m₀ W₀) (hOne : (1 : A) ∈ W₀)
    (hVal : ∀ i < N, v i ∈ W₀) :
    ∃ Z, Reach (m₀ + 2*N) Z ∧ ∀ u, w o u ∈ Z := by
  classical
  have go : ∀ t ≤ N, ∀ (m : ℕ) (W : Submodule K A) (c : ℕ → A) (r : I → A),
      Reach m W → (∀ i < t, v i ∈ W) → (∀ i < t, c i ∈ W) →
      (∀ u, r u ∈ W) →
      (∀ u, w o u = r u + ∑ j ∈ Finset.range t, c j * w j u) →
      ∃ Z, Reach (m + 2*t) Z ∧ ∀ u, w o u ∈ Z := by
    intro t
    induction t with
    | zero =>
      intro _ m W c r hW _ _ hr he
      refine ⟨W, by simpa using hW, fun u => ?_⟩
      rw [he u]
      simpa using hr u
    | succ t ih =>
      intro ht m W c r hW hv hc hr he
      have advance (T : Submodule K A) (hWT : W ≤ T) (hT : Reach (m+2) T)
          (c' : ℕ → A) (r' : I → A) (hc' : ∀ i < t, c' i ∈ T)
          (hr' : ∀ u, r' u ∈ T)
          (he' : ∀ u, w o u = r' u + ∑ j ∈ Finset.range t, c' j * w j u) :
          ∃ Z, Reach (m + 2*(t+1)) Z ∧ ∀ u, w o u ∈ Z := by
        rw [show m + 2*(t+1) = m+2+2*t by omega]
        exact ih (by omega) (m+2) T c' r' hT
          (fun i hi => hWT (hv i (by omega))) hc' hr' he'
      have edges (T : Submodule K A) (hWT : W ≤ T) (hT : Reach (m+2) T)
          (i j : ℕ) (hi : i < t) (hj : j < t) (x y : A) (hx : x ∈ T) (hy : y ∈ T)
          (hxy : ∀ u, c t * w t u = x * w i u + y * w j u) :
          ∃ Z, Reach (m + 2*(t+1)) Z ∧ ∀ u, w o u ∈ Z := by
        apply advance T hWT hT (bump (bump c i x) j y) r
        · intro a ha
          exact bump_mem T (bump_mem T (hWT (hc a (by omega))) hx) hy
        · exact fun u => hWT (hr u)
        · intro u
          rw [he u, Finset.sum_range_succ, hxy u, dot_bump hj, dot_bump hi]
          ring
      have hct := hc t (Nat.lt_succ_self t)
      rcases gates t (by omega) with leaf | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · apply advance W le_rfl (idle (idle hW)) c (fun u => r u + c t * w t u)
        · exact fun i hi => hc i (by omega)
        · intro u
          apply W.add_mem (hr u)
          rcases leaf u with hz | hu
          · simpa [hz] using W.zero_mem
          · simpa [hu] using hct
        · intro u
          rw [he u, Finset.sum_range_succ]
          ring
      · apply edges W le_rfl (idle (idle hW)) i j hi hj (c t) (c t) hct hct
        intro u
        rw [hadd u, mul_add]
      · obtain ⟨T, hT, hWT, hx⟩ := prod hW hct (hv j (by omega))
        obtain ⟨Z, hZ, hTZ, hy⟩ := prod hT (hWT hct) (hWT (hv i (by omega)))
        apply edges Z (hWT.trans hTZ) hZ i j hi hj _ _ (hTZ hx) hy
        intro u
        rw [hmul u]
        ring
  apply go N le_rfl m₀ W₀ (bump (fun _ => 0) o 1) (fun _ => 0) h₀ hVal
  · intro i _
    exact bump_mem W₀ W₀.zero_mem hOne
  · exact fun _ => W₀.zero_mem
  · intro u
    rw [dot_bump ho]
    simp

end LBAdjoint

#check MvPolynomial.pderiv
#check MvPolynomial.pderiv_X
#check MvPolynomial.pderiv_C
#check Derivation.leibniz
#check MvPolynomial.aeval_X
#check MvPolynomial.aeval_C
#check Submodule.smul_mem
#check Algebra.smul_def
```
