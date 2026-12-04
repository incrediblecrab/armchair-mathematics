```lean
noncomputable section PackingGates

variable {R W V : Type} [CommSemiring R]

private inductive pgLegal (S : Set (MvPolynomial W R)) : MvPolynomial W R → Prop
  | var (w : W) : pgLegal S (X w)
  | scalar (a : R) : pgLegal S (C a)
  | add {x y} : x ∈ S → y ∈ S → pgLegal S (x + y)
  | mul {x y} : x ∈ S → y ∈ S → pgLegal S (x * y)

private theorem pgMono {S T : Set (MvPolynomial W R)} {x} (hst : S ⊆ T)
    (hx : pgLegal S x) : pgLegal T x := by
  cases hx with
  | var w => exact .var w
  | scalar a => exact .scalar a
  | add h k => exact .add (hst h) (hst k)
  | mul h k => exact .mul (hst h) (hst k)

private inductive pgBuilt : ℕ → Set (MvPolynomial W R) → Prop
  | start : pgBuilt 0 ∅
  | step {n S x} : pgBuilt n S → pgLegal S x → pgBuilt (n+1) (insert x S)

private def pgPred (l : ℕ → MvPolynomial W R) (n : ℕ) : Set (MvPolynomial W R) :=
  {x | ∃ i < n, l i = x}

private theorem pgTrace {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S) :
    ∃ l : ℕ → MvPolynomial W R, (∀ i < n, pgLegal (pgPred l i) (l i)) ∧ S ⊆ pgPred l n := by
  induction hb with
  | start => exact ⟨fun _ => 0, by simp, by simp⟩
  | @step n S x _ hx ih =>
    obtain ⟨l, hl, hs⟩ := ih
    let m (i : ℕ) := if i = n then x else l i
    have same {i} (hi : i < n) : m i = l i := if_neg (Nat.ne_of_lt hi)
    have sub {i j} (hi : i ≤ n) (hj : i ≤ j) : pgPred l i ⊆ pgPred m j := by
      rintro q ⟨k, hk, hq⟩
      exact ⟨k, lt_of_lt_of_le hk hj, (same (lt_of_lt_of_le hk hi)).trans hq⟩
    refine ⟨m, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · subst i
        simp only [m, if_pos rfl]
        exact pgMono (hs.trans (sub le_rfl le_rfl)) hx
      · have hlt : i < n := by omega
        rw [same hlt]
        exact pgMono (sub hlt.le le_rfl) (hl i hlt)
    · intro q hq
      rcases Set.mem_insert_iff.mp hq with rfl | hq
      · exact ⟨n, by omega, by simp [m]⟩
      · exact sub le_rfl (by omega : n ≤ n+1) (hs hq)

private theorem pgComputes {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    {x} (hx : x ∈ S) : Computes x n := by
  obtain ⟨l, hl, hs⟩ := pgTrace hb
  refine ⟨l, ?_, hs hx⟩
  intro k hk
  generalize he : l k = p
  have hp := hl k hk
  rw [he] at hp
  cases hp with
  | var w => exact Or.inl ⟨w, rfl⟩
  | scalar a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | add hi hj =>
    obtain ⟨i, hi, rfl⟩ := hi
    obtain ⟨j, hj, rfl⟩ := hj
    exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, rfl⟩))
  | mul hi hj =>
    obtain ⟨i, hi, rfl⟩ := hi
    obtain ⟨j, hj, rfl⟩ := hj
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, rfl⟩))

private def pgGeo {A : Type} [CommSemiring A] (z : A) (b : ℕ) :=
  ∏ j ∈ Finset.range b, (1 + z^(2^j))

private theorem pgInner {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) {z} (hz : z ∈ S) (b : ℕ) :
    ∃ T, pgBuilt (n+4*b) T ∧ S ⊆ T ∧ z^(2^b) ∈ T ∧
      pgGeo z b ∈ T ∧ z^(2^b-1) ∈ T := by
  induction b with
  | zero => exact ⟨S, by simpa using hb, Set.Subset.rfl, by simpa using hz,
      by simpa [pgGeo] using h1, by simpa using h1⟩
  | succ b ih =>
    obtain ⟨T, ht, hs, hq, hu, hv⟩ := ih
    have h₁ := pgBuilt.step ht (pgLegal.add (hs h1) hq)
    have h₂ := pgBuilt.step h₁ (pgLegal.add (hs h1) hq |> fun _ =>
      pgLegal.mul (Set.mem_insert_of_mem _ hu) (Set.mem_insert _ _))
    have h₃ := pgBuilt.step h₂ (pgLegal.mul
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hv))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq)))
    have h₄ := pgBuilt.step h₃ (pgLegal.mul
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq)))
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hq))))
    refine ⟨_, ?_, ?_, ?_, ?_, ?_⟩
    · convert h₄ using 1 <;> omega
    · intro p hp
      simp [hs hp]
    · rw [pow_succ (2:ℕ), pow_mul, pow_two]
      simp
    · simp [pgGeo, Finset.prod_range_succ]
    · have hpos : 0 < 2 ^ b := pow_pos (by decide) _
      rw [show 2^(b+1)-1 = (2^b-1)+2^b by rw [pow_succ]; omega, pow_add]
      simp

private def pgY {A : Type} [CommSemiring A] (t : A) (b i : ℕ) := t ^ ((2^b)^i)

private def pgMask {A : Type} [CommSemiring A] (t : A) (b r : ℕ) :=
  ∏ i ∈ Finset.range r, (pgGeo (pgY t b i) b + (pgY t b i)^(2^b-1))

private theorem pgOuter {n} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) {t} (ht : t ∈ S) (b r : ℕ) :
    ∃ T, pgBuilt (n+(4*b+2)*r) T ∧ S ⊆ T ∧
      (∀ i ≤ r, pgY t b i ∈ T) ∧ pgMask t b r ∈ T := by
  induction r with
  | zero =>
    refine ⟨S, by simpa using hb, Set.Subset.rfl, ?_, by simpa [pgMask] using h1⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa [pgY] using ht
  | succ r ih =>
    obtain ⟨T, hT, hs, hY, hM⟩ := ih
    obtain ⟨U, hU, htu, hq, hu, hv⟩ := pgInner hT (hs h1) (hY r le_rfl) b
    have h₂ := pgBuilt.step (pgBuilt.step hU (pgLegal.add hu hv))
      (pgLegal.mul (Set.mem_insert_of_mem _ (htu hM)) (Set.mem_insert _ _))
    refine ⟨_, ?_, ?_, ?_, ?_⟩
    · convert h₂ using 1 <;> rw [Nat.mul_succ] <;> omega
    · intro p hp
      simp [htu (hs hp)]
    · intro i hi
      by_cases h : i ≤ r
      · simp [htu (hY i h)]
      · obtain rfl : i = r+1 := by omega
        have hnext : pgY t b (r+1) = pgY t b r ^ (2^b) := by
          simp only [pgY, pow_succ ((2:ℕ)^b), pow_mul]
        rw [hnext]
        simp [hq]
    · simp [pgMask, Finset.prod_range_succ]

private theorem pgSim {n s r} {S : Set (MvPolynomial W R)} (hb : pgBuilt n S)
    (h1 : 1 ∈ S) (x : V → W) (y : Fin r → MvPolynomial W R) (hy : ∀ i, y i ∈ S)
    (g : MvPolynomial (V ⊕ Fin r) R) (hg : Computes g s) :
    ∃ T, pgBuilt (n+s) T ∧ S ⊆ T ∧ eval₂ C (Sum.elim (fun v => X (x v)) y) g ∈ T := by
  classical
  let φ := eval₂Hom (C : R →+* MvPolynomial W R) (Sum.elim (fun v => X (x v)) y)
  obtain ⟨l, hl, k, hk, hout⟩ := hg
  have run (j : ℕ) (hj : j ≤ s) : ∃ T, pgBuilt (n+j) T ∧ S ⊆ T ∧ ∀ i < j, φ (l i) ∈ T := by
    induction j with
    | zero => exact ⟨S, by simpa using hb, Set.Subset.rfl, by simp⟩
    | succ j ih =>
      obtain ⟨T,hT,hs,hh⟩ := ih (by omega)
      have hgate : pgLegal T (φ (l j)) := by
        rcases hl j (by omega) with ⟨v,h⟩ | ⟨a,h⟩ | ⟨i,hi,k,hk,h⟩ | ⟨i,hi,k,hk,h⟩
        · rcases v with v | v
          · simpa [φ,h] using (pgLegal.var (S := T) (x v))
          · simpa [φ,h] using (pgLegal.mul (hs (hy v)) (hs h1))
        · simpa [φ,h] using (pgLegal.scalar (S := T) a)
        · rw [h,map_add]
          exact .add (hh i hi) (hh k hk)
        · rw [h,map_mul]
          exact .mul (hh i hi) (hh k hk)
      refine ⟨_, pgBuilt.step hT hgate, fun p hp => Set.mem_insert_of_mem _ (hs hp), ?_⟩
      intro i hi
      by_cases he : i = j
      · subst i
        exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hh i (by omega))
  obtain ⟨T,hT,hs,hh⟩ := run s le_rfl
  exact ⟨T, hT, hs, hout ▸ hh k hk⟩

theorem packed_gate_bound {s r} (b : ℕ) (x : V → W) (t : W)
    (g : MvPolynomial (V ⊕ Fin r) R) (hg : Computes g s) :
    Computes ((eval₂ C (Sum.elim (fun v => X (x v)) (fun i : Fin r => pgY (X t) b i.val)) g) *
      pgMask (X t) b r) (s + (4*b+2)*r + 3) := by
  have h₀ := pgBuilt.step (pgBuilt.step (pgBuilt.start (W := W) (R := R)) (pgLegal.scalar 1))
    (pgLegal.var t)
  obtain ⟨T,hT,hs,hy,hm⟩ := pgOuter h₀ (by simp) (t := X t) (by simp) b r
  obtain ⟨U,hU,htu,hg'⟩ := pgSim hT (hs (by simp)) x (fun i : Fin r => pgY (X t) b i.val)
    (fun i => hy i.val i.isLt.le) g hg
  have hf := pgBuilt.step hU (pgLegal.mul hg' (htu hm))
  convert pgComputes hf (Set.mem_insert _ _) using 1 <;> omega

end PackingGates
```
