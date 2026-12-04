```lean
inductive LBPath {K A : Type} [Field K] [CommRing A] [Algebra K A] :
    ℕ → Submodule K A → Submodule K A → Prop where
  | nil (U : Submodule K A) : LBPath 0 U U
  | skip {n : ℕ} {U W : Submodule K A} (p : LBPath n U W) :
      LBPath (n + 1) U W
  | prod {n : ℕ} {U W : Submodule K A} (p : LBPath n U W)
      {x y : A} (hx : x ∈ W) (hy : y ∈ W) :
      LBPath (n + 1) U (W ⊔ Submodule.span K ({x * y} : Set A))

theorem lbPath_le {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {n : ℕ} {U W : Submodule K A} (p : LBPath n U W) : U ≤ W := by
  induction p with
  | nil => exact le_rfl
  | skip _ ih => exact ih
  | prod _ _ _ ih => exact ih.trans le_sup_left

theorem lbPath_append {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {a b : ℕ} {U W Z : Submodule K A} (p : LBPath a U W)
    (q : LBPath b W Z) : LBPath (a + b) U Z := by
  induction q with
  | nil => exact p
  | skip _ ih => exact LBPath.skip (by first | exact ih | exact ih p)
  | prod _ hx hy ih =>
    exact LBPath.prod (by first | exact ih | exact ih p) hx hy

theorem lbOneProd {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (U : Submodule K A) {x y : A} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ W : Submodule K A, LBPath 1 U W ∧ x * y ∈ W := by
  refine ⟨U ⊔ Submodule.span K ({x * y} : Set A),
    LBPath.prod (.nil U) hx hy, ?_⟩
  apply (le_sup_right : Submodule.span K ({x * y} : Set A) ≤
    U ⊔ Submodule.span K ({x * y} : Set A))
  exact Submodule.subset_span (by simp)

theorem lbForward {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (v : ℕ → A) (U : Submodule K A) (N : ℕ)
    (hg : ∀ t < N, v t ∈ U ∨
      (∃ i < t, ∃ j < t, v t = v i + v j) ∨
      (∃ i < t, ∃ j < t, v t = v i * v j)) :
    ∃ W : Submodule K A, LBPath N U W ∧ ∀ i < N, v i ∈ W := by
  have go : ∀ b ≤ N, ∃ W : Submodule K A,
      LBPath b U W ∧ ∀ i < b, v i ∈ W := by
    intro b
    induction b with
    | zero =>
      intro _
      exact ⟨U, .nil U, by simp⟩
    | succ b ih =>
      intro hb
      obtain ⟨W, p, hm⟩ := ih (by omega)
      have finish (Z : Submodule K A) (hW : W ≤ Z)
          (q : LBPath (b+1) U Z) (hnew : v b ∈ Z) :
          ∃ T : Submodule K A, LBPath (b+1) U T ∧ ∀ i < b+1, v i ∈ T := by
        refine ⟨Z, q, fun i hi => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
        · exact hW (hm i h)
        · exact hnew
      rcases hg b (by omega) with h | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · exact finish W le_rfl (.skip p) (lbPath_le p h)
      · exact finish W le_rfl (.skip p) (he ▸ W.add_mem (hm i hi) (hm j hj))
      · obtain ⟨Z, q, hxy⟩ := lbOneProd W (hm i hi) (hm j hj)
        exact finish Z (lbPath_le q) (lbPath_append p q) (he ▸ hxy)
  exact go N le_rfl

def lbBump {A : Type} [AddZeroClass A] (c : ℕ → A) (i : ℕ) (x : A)
    (j : ℕ) : A := c j + if j = i then x else 0

theorem lbBump_dot {A : Type} [CommRing A] (c : ℕ → A)
    {t i : ℕ} (hi : i < t) (x : A) (w : ℕ → A) :
    (∑ j ∈ Finset.range t, lbBump c i x j * w j) =
      (∑ j ∈ Finset.range t, c j * w j) + x * w i := by
  classical
  calc
    _ = ∑ j ∈ Finset.range t, (c j * w j + if j = i then x * w i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [lbBump, h, add_mul]
    _ = _ := by simp [Finset.sum_add_distrib, hi]

theorem lbBump_mem {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (U : Submodule K A) {c : ℕ → A} {x : A} {i j : ℕ}
    (hc : c j ∈ U) (hx : x ∈ U) : lbBump c i x j ∈ U := by
  unfold lbBump
  exact U.add_mem hc (by split <;> first | exact hx | exact U.zero_mem)
```
