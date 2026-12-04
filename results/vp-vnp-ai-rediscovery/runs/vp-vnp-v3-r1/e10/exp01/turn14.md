```lean
namespace LBTri

structure Form (K B : Type) where
  input : B → K
  aux : ℕ → K

def val {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]
    (f : Form K B) (b : B → A) (z : ℕ → A) (m : ℕ) : A :=
  (∑ i, f.input i • b i) + ∑ j ∈ Finset.range m, f.aux j • z j

variable {K B A : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]

def layer (b : B → A) (z : ℕ → A) (m : ℕ) : Submodule K A where
  carrier := {x | ∃ f : Form K B, val f b z m = x}
  zero_mem' := ⟨⟨fun _ => 0, fun _ => 0⟩, by simp [val]⟩
  add_mem' := by
    rintro x y ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨⟨fun i => f.input i + g.input i, fun j => f.aux j + g.aux j⟩, ?_⟩
    simp only [val, add_smul, Finset.sum_add_distrib]
    abel
  smul_mem' := by
    rintro a x ⟨f, rfl⟩
    refine ⟨⟨fun i => a * f.input i, fun j => a * f.aux j⟩, ?_⟩
    simp only [val, mul_smul, smul_add, Finset.smul_sum]

theorem input_mem (b : B → A) (z : ℕ → A) (m : ℕ) (i : B) :
    b i ∈ layer (K := K) b z m := by
  classical
  refine ⟨⟨fun j => if j = i then 1 else 0, fun _ => 0⟩, ?_⟩
  simp [val, ite_smul]

theorem val_update (f : Form K B) (b : B → A) (z : ℕ → A) {m t : ℕ}
    (ht : t ≤ m) (x : A) : val f b (Function.update z m x) t = val f b z t := by
  unfold val
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Nat.ne_of_lt ((Finset.mem_range.mp hj).trans_le ht))]

def Reach (b : B → A) (m : ℕ) (W : Submodule K A) : Prop :=
  ∃ (z : ℕ → A) (L R : ℕ → Form K B),
    (∀ t < m, z t = val (L t) b z t * val (R t) b z t) ∧ W ≤ layer b z m

theorem start (b : B → A) : Reach b 0 (layer (K := K) b (fun _ => 0) 0) := by
  let f : Form K B := ⟨fun _ => 0, fun _ => 0⟩
  exact ⟨fun _ => 0, fun _ => f, fun _ => f, by simp, le_rfl⟩

theorem product {b : B → A} {m : ℕ} {W : Submodule K A} {x y : A}
    (hW : Reach b m W) (hx : x ∈ W) (hy : y ∈ W) :
    ∃ T : Submodule K A, Reach b (m+1) T ∧ W ≤ T ∧ x*y ∈ T := by
  classical
  obtain ⟨z, L, R, he, hrep⟩ := hW
  obtain ⟨f, hf⟩ := hrep hx
  obtain ⟨g, hg⟩ := hrep hy
  let z' := Function.update z m (x*y)
  let T := layer (K := K) b z' (m+1)
  refine ⟨T, ⟨z', Function.update L m f, Function.update R m g, ?_, le_rfl⟩, ?_, ?_⟩
  · intro t ht
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
    · simpa only [z', Function.update_of_ne h.ne, val_update _ _ _ h.le] using he t h
    · simp [z', val_update _ _ _ le_rfl, hf, hg]
  · intro a ha
    obtain ⟨u, hu⟩ := hrep ha
    let u' : Form K B := ⟨u.input, Function.update u.aux m 0⟩
    refine ⟨u', ?_⟩
    calc
      val u' b z' (m+1) = val u' b z' m := by simp [val, Finset.sum_range_succ, u']
      _ = val u' b z m := val_update _ _ _ le_rfl _
      _ = val u b z m := by
        unfold val
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [u', Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp hj))]
      _ = a := hu
  · refine ⟨⟨fun _ => 0, fun j => if j = m then 1 else 0⟩, ?_⟩
    simp [val, ite_smul, z']

theorem idle {b : B → A} {m : ℕ} {W : Submodule K A} (hW : Reach b m W) :
    Reach b (m+1) W := by
  obtain ⟨T, ⟨z, L, R, hz, hT⟩, hWT, _⟩ := product hW W.zero_mem W.zero_mem
  exact ⟨z, L, R, hz, hWT.trans hT⟩

end LBTri

namespace LBJoined

section Sweep

variable {K B A I : Type} [Field K] [Fintype B] [CommRing A] [Algebra K A]

theorem forward (b : B → A) (U : Submodule K A) (hU : LBTri.Reach b 0 U)
    (v : ℕ → A) (N : ℕ)
    (hg : ∀ t < N, v t ∈ U ∨
      (∃ i < t, ∃ j < t, v t = v i + v j) ∨
      (∃ i < t, ∃ j < t, v t = v i * v j)) :
    ∃ W : Submodule K A, LBTri.Reach b N W ∧ U ≤ W ∧ ∀ t < N, v t ∈ W := by
  have go : ∀ m ≤ N, ∃ W : Submodule K A, LBTri.Reach b m W ∧ U ≤ W ∧
      ∀ t < m, v t ∈ W := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨U, hU, le_rfl, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨W, hW, hUW, hv⟩ := ih (by omega)
      have finish (T : Submodule K A) (hT : LBTri.Reach b (m+1) T)
          (hWT : W ≤ T) (hnew : v m ∈ T) :
          ∃ T : Submodule K A, LBTri.Reach b (m+1) T ∧ U ≤ T ∧ ∀ t < m+1, v t ∈ T := by
        refine ⟨T, hT, hUW.trans hWT, fun t ht => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
        · exact hWT (hv t h)
        · exact hnew
      rcases hg m (by omega) with hx | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
      · exact finish W (LBTri.idle hW) le_rfl (hUW hx)
      · exact finish W (LBTri.idle hW) le_rfl (he ▸ W.add_mem (hv i hi) (hv j hj))
      · obtain ⟨T, hT, hWT, hxy⟩ := LBTri.product hW (hv i hi) (hv j hj)
        exact finish T hT hWT (he ▸ hxy)
  exact go N le_rfl

def bump (c : ℕ → A) (i : ℕ) (x : A) (j : ℕ) : A :=
  c j + if j = i then x else 0

theorem dot_bump {t i : ℕ} (hi : i < t) (c : ℕ → A) (x : A) (w : ℕ → A) :
    (∑ j ∈ Finset.range t, bump c i x j * w j) =
      (∑ j ∈ Finset.range t, c j * w j) + x * w i := by
  classical
  calc
    _ = ∑ j ∈ Finset.range t, (c j * w j + if j = i then x * w i else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i <;> simp [bump, h, add_mul]
    _ = _ := by simp [Finset.sum_add_distrib, hi]

theorem bump_mem (T : Submodule K A) {c : ℕ → A} {i j : ℕ} {x : A}
    (hc : c j ∈ T) (hx : x ∈ T) : bump c i x j ∈ T := by
  unfold bump
  exact T.add_mem hc (by split <;> first | exact hx | exact T.zero_mem)

theorem reverseSweep (b : B → A)
    (v : ℕ → A) (w : ℕ → I → A) {N o m₀ : ℕ} (ho : o < N)
    (gates : ∀ t < N,
      (∀ u, w t u = 0 ∨ w t u = 1) ∨
      (∃ i < t, ∃ j < t, ∀ u, w t u = w i u + w j u) ∨
      (∃ i < t, ∃ j < t, ∀ u, w t u = v j * w i u + v i * w j u))
    (W₀ : Submodule K A) (h₀ : LBTri.Reach b m₀ W₀) (hOne : (1 : A) ∈ W₀)
    (hVal : ∀ i < N, v i ∈ W₀) :
    ∃ Z : Submodule K A, LBTri.Reach b (m₀ + 2*N) Z ∧ ∀ u, w o u ∈ Z := by
  classical
  have go : ∀ t ≤ N, ∀ (m : ℕ) (W : Submodule K A) (c : ℕ → A) (r : I → A),
      LBTri.Reach b m W → (∀ i < t, v i ∈ W) → (∀ i < t, c i ∈ W) →
      (∀ u, r u ∈ W) → (∀ u, w o u = r u + ∑ j ∈ Finset.range t, c j * w j u) →
      ∃ Z : Submodule K A, LBTri.Reach b (m + 2*t) Z ∧ ∀ u, w o u ∈ Z := by
    intro t
    induction t with
    | zero =>
      intro _ m W c r hW _ _ hr he
      refine ⟨W, by simpa using hW, fun u => ?_⟩
      rw [he u]
      simpa using hr u
    | succ t ih =>
      intro ht m W c r hW hv hc hr he
      have advance (T : Submodule K A) (hWT : W ≤ T) (hT : LBTri.Reach b (m+2) T)
          (c' : ℕ → A) (r' : I → A) (hc' : ∀ i < t, c' i ∈ T)
          (hr' : ∀ u, r' u ∈ T)
          (he' : ∀ u, w o u = r' u + ∑ j ∈ Finset.range t, c' j * w j u) :
          ∃ Z : Submodule K A, LBTri.Reach b (m + 2*(t+1)) Z ∧ ∀ u, w o u ∈ Z := by
        rw [show m + 2*(t+1) = m+2+2*t by omega]
        exact ih (by omega) (m+2) T c' r' hT
          (fun i hi => hWT (hv i (by omega))) hc' hr' he'
      have edges (T : Submodule K A) (hWT : W ≤ T) (hT : LBTri.Reach b (m+2) T)
          (i j : ℕ) (hi : i < t) (hj : j < t) (x y : A) (hx : x ∈ T) (hy : y ∈ T)
          (hxy : ∀ u, c t * w t u = x * w i u + y * w j u) :
          ∃ Z : Submodule K A, LBTri.Reach b (m + 2*(t+1)) Z ∧ ∀ u, w o u ∈ Z := by
        apply advance T hWT hT (bump (bump c i x) j y) r
        · intro a ha
          exact bump_mem T (bump_mem T (hWT (hc a (by omega))) hx) hy
        · exact fun u => hWT (hr u)
        · intro u
          rw [he u, Finset.sum_range_succ, hxy u, dot_bump hj, dot_bump hi]
          ring
      have hct := hc t (Nat.lt_succ_self t)
      rcases gates t (by omega) with leaf | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · apply advance W le_rfl (LBTri.idle (LBTri.idle hW)) c (fun u => r u + c t * w t u)
        · exact fun i hi => hc i (by omega)
        · intro u
          apply W.add_mem (hr u)
          rcases leaf u with hz | hu
          · simp [hz]
          · simpa [hu] using hct
        · intro u
          rw [he u, Finset.sum_range_succ]
          ring
      · apply edges W le_rfl (LBTri.idle (LBTri.idle hW)) i j hi hj (c t) (c t) hct hct
        intro u
        rw [hadd u, mul_add]
      · obtain ⟨T, hT, hWT, hx⟩ := LBTri.product hW hct (hv j (by omega))
        obtain ⟨Z, hZ, hTZ, hy⟩ := LBTri.product hT (hWT hct) (hWT (hv i (by omega)))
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

end Sweep

noncomputable def zeroY {K J I : Type} [Field K] :
    MvPolynomial (J ⊕ I) K →ₐ[K] MvPolynomial J K :=
  aeval (Sum.elim X fun _ => 0)

theorem readDerivative {K J I : Type} [Field K] [Fintype I]
    (g : I → MvPolynomial (J ⊕ I) K) (u : I) :
    zeroY (pderiv (Sum.inr u) (∑ i, X (Sum.inr i) * g i)) = zeroY (g u) := by
  classical
  have term (i : I) : zeroY (pderiv (Sum.inr u) (X (Sum.inr i) * g i)) =
      if i = u then zeroY (g u) else 0 := by
    by_cases h : i = u
    · subst i
      simp [zeroY, Derivation.leibniz, smul_eq_mul, pderiv_X]
    · simp [zeroY, Derivation.leibniz, smul_eq_mul, pderiv_X, h]
  calc
    _ = ∑ i, zeroY (pderiv (Sum.inr u) (X (Sum.inr i) * g i)) := by simp only [map_sum]
    _ = ∑ i : I, (if i = u then zeroY (g u) else 0) := Finset.sum_congr rfl fun i _ => term i
    _ = _ := by simp

noncomputable def base {K I : Type} [Field K] : Option I → MvPolynomial I K
  | none => 1
  | some i => X i

noncomputable def target (K I : Type) [Field K] [Fintype I] (n : ℕ) :
    MvPolynomial (I ⊕ I) K := ∑ i : I, X (Sum.inr i) * X (Sum.inl i)^n

theorem triangularPowers {K I : Type} [Field K] [Fintype I] {s n : ℕ}
    (h : Computes (target K I n) s) :
    ∃ (z : ℕ → MvPolynomial I K) (L R : ℕ → LBTri.Form K (Option I)),
      (∀ t < 3*s, z t = LBTri.val (L t) base z t * LBTri.val (R t) base z t) ∧
      ∀ i : I, ∃ a : LBTri.Form K (Option I), LBTri.val a base z (3*s) = X i ^ n := by
  classical
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let b := base (K := K) (I := I)
  let U := LBTri.layer (K := K) b (fun _ => 0) 0
  let v (t : ℕ) : MvPolynomial I K := zeroY (l t)
  let w (t : ℕ) (i : I) : MvPolynomial I K := zeroY (pderiv (Sum.inr i) (l t))
  have hOne : (1 : MvPolynomial I K) ∈ U := LBTri.input_mem b _ 0 none
  have hX (i : I) : (X i : MvPolynomial I K) ∈ U := LBTri.input_mem b _ 0 (some i)
  have hC (a : K) : (C a : MvPolynomial I K) ∈ U := by
    simpa only [Algebra.smul_def, algebraMap_eq, mul_one] using U.smul_mem a hOne
  obtain ⟨W, hW, hUW, hv⟩ := forward b U (LBTri.start b) v s (by
    intro t ht
    rcases hl t ht with ⟨j, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hp⟩
    · left
      cases j with
      | inl i => simpa [v, hx, zeroY] using hX i
      | inr i => simp [v, hx, zeroY]
    · exact Or.inl (by simpa [v, ha, zeroY] using hC a)
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, by simp only [v, ha, map_add]⟩)
    · exact Or.inr (Or.inr ⟨i, hi, j, hj, by simp only [v, hp, map_mul]⟩))
  obtain ⟨Z, hZ, hw⟩ := reverseSweep (K := K) b v w ho (by
    intro t ht
    rcases hl t ht with ⟨j, hx⟩ | ⟨a, ha⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hp⟩
    · left
      intro u
      by_cases he : j = Sum.inr u
      · right
        simp [w, hx, he, pderiv_X]
      · left
        simp [w, hx, pderiv_X, Pi.single_eq_of_ne he]
    · exact Or.inl fun u => Or.inl (by simp [w, ha])
    · exact Or.inr (Or.inl ⟨i, hi, j, hj, fun u => by simp only [w, ha, map_add]⟩)
    · refine Or.inr (Or.inr ⟨i, hi, j, hj, fun u => ?_⟩)
      simp only [w, v, hp, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      exact add_comm _ _) W hW (hUW hOne) hv
  rw [show s + 2*s = 3*s by omega] at hZ
  obtain ⟨z, L, R, he, hrep⟩ := hZ
  refine ⟨z, L, R, he, fun i => ?_⟩
  have hread : w o i = (X i : MvPolynomial I K)^n := by
    change zeroY (pderiv (Sum.inr i) (l o)) = _
    rw [hout]
    simpa [target, zeroY] using readDerivative
      (fun j : I => (X (Sum.inl j) : MvPolynomial (I ⊕ I) K)^n) i
  rw [← hread]
  exact hrep (hw i)

end LBJoined

namespace LBFinite

structure Aff (K H : Type) where
  bias : K
  wt : H → K

noncomputable def realize {K H I : Type} [Field K] [Fintype H] (a : Aff K H)
    (Y : H → MvPolynomial I K) : MvPolynomial I K :=
  C a.bias + ∑ h, C (a.wt h) * Y h

structure Tape (K I : Type) [Field K] [Fintype I] (q : ℕ)
    (f : I → MvPolynomial I K) where
  z : Fin q → MvPolynomial I K
  L : Fin q → Aff K (I ⊕ Fin q)
  R : Fin q → Aff K (I ⊕ Fin q)
  O : I → Aff K (I ⊕ Fin q)
  earlier : ∀ t j, t ≤ j → (L t).wt (.inr j) = 0 ∧ (R t).wt (.inr j) = 0
  gate : ∀ t, z t = realize (L t) (Sum.elim X z) * realize (R t) (Sum.elim X z)
  output : ∀ i, realize (O i) (Sum.elim X z) = f i

def extendForm {K I : Type} [Field K] (q t : ℕ) (f : LBTri.Form K (Option I)) :
    Aff K (I ⊕ Fin q) :=
  ⟨f.input none, Sum.elim (fun i => f.input (some i))
    (fun j => if j.val < t then f.aux j.val else 0)⟩

theorem truncateSum {A : Type} [AddCommMonoid A] (f : ℕ → A) {m q : ℕ} (hm : m ≤ q) :
    (∑ j : Fin q, if j.val < m then f j.val else 0) = ∑ j ∈ Finset.range m, f j := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < m then f j else 0)]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem realize_extend {K I : Type} [Field K] [Fintype I] {q t : ℕ} (ht : t ≤ q)
    (f : LBTri.Form K (Option I)) (z : ℕ → MvPolynomial I K) :
    realize (extendForm q t f) (Sum.elim X (fun j : Fin q => z j.val)) =
      LBTri.val f LBJoined.base z t := by
  classical
  unfold realize LBTri.val
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [extendForm, Sum.elim_inl, Sum.elim_inr, LBJoined.base, Algebra.smul_def,
    algebraMap_eq, mul_one]
  have aux : (∑ j : Fin q, C (if j.val < t then f.aux j.val else 0) * z j.val) =
      ∑ j ∈ Finset.range t, C (f.aux j) * z j := by
    convert truncateSum (fun j => C (f.aux j) * z j) ht using 1
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp_all
  rw [aux]
  abel

theorem compile {K I : Type} [Field K] [Fintype I] {q : ℕ} (f : I → MvPolynomial I K)
    (z : ℕ → MvPolynomial I K) (L R : ℕ → LBTri.Form K (Option I))
    (hg : ∀ t < q, z t = LBTri.val (L t) LBJoined.base z t *
      LBTri.val (R t) LBJoined.base z t)
    (ho : ∀ i, ∃ o : LBTri.Form K (Option I), LBTri.val o LBJoined.base z q = f i) :
    Nonempty (Tape K I q f) := by
  classical
  choose o hout using ho
  refine ⟨⟨fun j => z j.val, fun t => extendForm q t.val (L t.val),
    fun t => extendForm q t.val (R t.val), fun i => extendForm q q (o i), ?_, ?_, ?_⟩⟩
  · intro t j ht
    have hn : ¬ j.val < t.val := Nat.not_lt_of_ge ht
    simp only [extendForm, Sum.elim_inr, if_neg hn, and_self]
  · intro t
    exact (hg t.val t.isLt).trans (congrArg₂ (· * ·)
      (realize_extend t.isLt.le (L t.val) z).symm
      (realize_extend t.isLt.le (R t.val) z).symm)
  · intro i
    exact (realize_extend (q := q) le_rfl (o i) z).trans (hout i)

theorem tapeOfComputes {K I : Type} [Field K] [Fintype I] {s n : ℕ}
    (h : Computes (LBJoined.target K I n) s) :
    Nonempty (Tape K I (3*s) (fun i => (X i)^n)) := by
  obtain ⟨z, L, R, hg, ho⟩ := LBJoined.triangularPowers h
  exact compile _ z L R hg ho

end LBFinite
```
