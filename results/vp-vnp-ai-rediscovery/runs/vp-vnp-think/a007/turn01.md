```lean
set_option maxHeartbeats 1500000 in
theorem booleanInterpolant_mem_vnp {F : Type} [Field F]
    {V : ℕ → Type} [∀ n, Fintype (V n)] {r : ℕ → ℕ}
    (g : ∀ n, MvPolynomial (V n ⊕ Fin (r n)) F)
    (hg : ({ vars := fun n => V n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F) :
    ({ vars := fun n => V n ⊕ Fin (r n)
       poly := fun n => ∑ e : Fin (r n) → Bool,
         aeval (Sum.elim (fun v => (X (Sum.inl v) : MvPolynomial (V n ⊕ Fin (r n)) F))
           (fun i => if e i then 1 else 0)) (g n) *
         ∏ i : Fin (r n), if e i then X (Sum.inr i) else 1 - X (Sum.inr i) } :
      Family F) ∈ VNP F := by
  classical
  let Gate {W : Type} (l : ℕ → MvPolynomial W F) (k : ℕ) : Prop :=
    (∃ v : W, l k = X v) ∨ (∃ c : F, l k = C c) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)
  have copyGate {W : Type} {l L : ℕ → MvPolynomial W F} {s k : ℕ}
      (φ : ℕ → ℕ) (hφ : StrictMono φ) (hL : ∀ j < s, L (φ j) = l j)
      (hk : k < s) (h : Gate l k) : Gate L (φ k) := by
    rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
    · exact Or.inl ⟨v, (hL k hk).trans hv⟩
    · exact Or.inr (Or.inl ⟨c, (hL k hk).trans hc⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨φ i, hφ hi, φ j, hφ hj, by
        rw [hL k hk, hL i (hi.trans hk), hL j (hj.trans hk), he]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ i, hφ hi, φ j, hφ hj, by
        rw [hL k hk, hL i (hi.trans hk), hL j (hj.trans hk), he]⟩))
  have pad {W : Type} {p : MvPolynomial W F} {s t : ℕ}
      (h : Computes p s) (hst : s ≤ t) : Computes p t := by
    obtain ⟨l, hl, k, hk, he⟩ := h
    let L (i : ℕ) := if i < s then l i else C (0 : F)
    have hL (i : ℕ) (hi : i < s) : L i = l i := if_pos hi
    refine ⟨L, ?_, k, hk.trans_le hst, (hL k hk).trans he⟩
    intro i _
    by_cases hi : i < s
    · exact copyGate (l := l) (L := L) id strictMono_id hL hi (hl i hi)
    · exact Or.inr (Or.inl ⟨0, if_neg hi⟩)
  have joinGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) (b : Bool) :
      Computes (if b then p * q else p + q) (s + t + 1) := by
    obtain ⟨l, hl, i, hi, he⟩ := hp
    obtain ⟨m, hm, j, hj, hf⟩ := hq
    let L (k : ℕ) := if k < s then l k else if k < s + t then m (k - s)
      else if b then p * q else p + q
    have hleft (k : ℕ) (hk : k < s) : L k = l k := if_pos hk
    have hright (k : ℕ) (hk : k < t) : L (s + k) = m k := by
      have h₀ : ¬ s + k < s := by omega
      have h₁ : s + k < s + t := by omega
      simp [L, h₀, h₁]
    have hlast : L (s + t) = (if b then p * q else p + q) := by
      have h₀ : ¬ s + t < s := by omega
      simp [L, h₀]
    refine ⟨L, ?_, s + t, by omega, hlast⟩
    intro k hk
    by_cases hs : k < s
    · exact copyGate (l := l) (L := L) id strictMono_id hleft hs (hl k hs)
    · by_cases ht : k < s + t
      · obtain ⟨u, rfl⟩ : ∃ u, k = s + u := ⟨k - s, by omega⟩
        have hu : u < t := by omega
        exact copyGate (l := m) (L := L) (fun a => s + a)
          (by intro a b hab; exact Nat.add_lt_add_left hab s) hright hu (hm u hu)
      · have h : k = s + t := by omega
        subst k
        have hi' : L i = p := (hleft i hi).trans he
        have hj' : L (s + j) = q := (hright j hj).trans hf
        by_cases hb : b = true
        · exact Or.inr (Or.inr (Or.inr ⟨i, by omega, s + j, by omega, by
            simp [hlast, hi', hj', hb]⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨i, by omega, s + j, by omega, by
            simp [hlast, hi', hj', hb]⟩))
  have addGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) :
      Computes (p + q) (s + t + 1) := joinGate hp hq false
  have mulGate {W : Type} {p q : MvPolynomial W F} {s t : ℕ}
      (hp : Computes p s) (hq : Computes q t) :
      Computes (p * q) (s + t + 1) := joinGate hp hq true
  have varGate {W : Type} (w : W) : Computes (X w : MvPolynomial W F) 1 :=
    ⟨fun _ => X w, fun _ _ => Or.inl ⟨w, rfl⟩, 0, by decide, rfl⟩
  have constGate {W : Type} (c : F) : Computes (C c : MvPolynomial W F) 1 :=
    ⟨fun _ => C c, fun _ _ => Or.inr (Or.inl ⟨c, rfl⟩), 0, by decide, rfl⟩
  have subGate {W : Type} (w : W) : Computes (1 - X w : MvPolynomial W F) 5 := by
    simpa [sub_eq_add_neg] using addGate (constGate (W := W) 1)
      (mulGate (constGate (W := W) (-1)) (varGate w))
  -- At a Boolean value of b, this selects either z or its complement.
  let K {W : Type} (z b : W) : MvPolynomial W F :=
    X z * X b + (1 - X z) * (1 - X b)
  have sizeK {W : Type} (z b : W) : Computes (K z b) 15 :=
    addGate (mulGate (varGate z) (varGate b)) (mulGate (subGate z) (subGate b))
  have degreeK {W : Type} (z b : W) : (K z b).totalDegree ≤ 2 := by
    have hs (w : W) : (1 - X w : MvPolynomial W F).totalDegree ≤ 1 := by
      calc
        _ = (1 + C (-1 : F) * X w : MvPolynomial W F).totalDegree := by
          simp [sub_eq_add_neg]
        _ ≤ max _ _ := MvPolynomial.totalDegree_add _ _
        _ ≤ 1 := max_le (by simp) ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp))
        ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hs z) (hs b))))
  have accumulate {I W : Type} (z b : I → W) (p : MvPolynomial W F) {s : ℕ}
      (hp : Computes p s) (t : Finset I) :
      Computes (p * ∏ i ∈ t, K (z i) (b i)) (s + 16 * t.card) ∧
      (p * ∏ i ∈ t, K (z i) (b i)).totalDegree ≤ p.totalDegree + 2 * t.card := by
    induction t using Finset.induction_on with
    | empty => simpa using And.intro hp (Nat.le_refl p.totalDegree)
    | @insert i t hi ih =>
      have hprod : p * ∏ j ∈ insert i t, K (z j) (b j) =
          (p * ∏ j ∈ t, K (z j) (b j)) * K (z i) (b i) := by
        rw [Finset.prod_insert hi]
        ac_rfl
      have hcard : (insert i t).card = t.card + 1 := by simp [hi]
      rw [hprod, hcard]
      obtain ⟨hc, hd⟩ := ih
      constructor
      · convert mulGate hc (sizeK (z i) (b i)) using 1 <;> omega
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by
          have := degreeK (z i) (b i)
          omega)
  obtain ⟨a, ha⟩ := hg
  let A := a + 5 + 17 * (a + 1)
  have budget (n : ℕ) : 17 * (n ^ a + a) ≤ n ^ A + A := by
    by_cases hn : n ≤ 1
    · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hn a
      dsimp [A]
      omega
    · have hpow : 17 ≤ n ^ 5 := calc
        17 ≤ 2 ^ 5 := by decide
        _ ≤ n ^ 5 := Nat.pow_le_pow_left (by omega) _
      have hmain : n ^ a * 17 ≤ n ^ A := calc
        _ ≤ n ^ a * n ^ 5 := Nat.mul_le_mul_left _ hpow
        _ = n ^ (a + 5) := (pow_add n a 5).symm
        _ ≤ n ^ A := Nat.pow_le_pow_right (by omega) (by dsimp [A]; omega)
      dsimp [A] at hmain ⊢
      omega
  let embed (n : ℕ) : V n ⊕ Fin (r n) → (V n ⊕ Fin (r n)) ⊕ Fin (r n) :=
    Sum.elim (fun v => Sum.inl (Sum.inl v)) Sum.inr
  let z (n : ℕ) (i : Fin (r n)) : (V n ⊕ Fin (r n)) ⊕ Fin (r n) := .inl (.inr i)
  let b (n : ℕ) (i : Fin (r n)) : (V n ⊕ Fin (r n)) ⊕ Fin (r n) := .inr i
  let G (n : ℕ) := rename (embed n) (g n) * ∏ i : Fin (r n), K (z n i) (b n i)
  refine ⟨r, G, ⟨A, ?_⟩, ?_⟩
  · intro n
    obtain ⟨hv, hd, hs⟩ := ha n
    change Fintype.card (V n ⊕ Fin (r n)) ≤ n ^ a + a at hv
    have hcount : Fintype.card (V n) + r n ≤ n ^ a + a := by simpa using hv
    have hren : (rename (embed n) (g n)).totalDegree ≤ n ^ a + a :=
      (MvPolynomial.totalDegree_rename_le _ _).trans hd
    obtain ⟨hgate, hdeg⟩ := accumulate (z n) (b n) (rename (embed n) (g n))
      (computes_rename (embed n) hs) Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hgate hdeg
    have hbig := budget n
    refine ⟨?_, hdeg.trans (by omega), pad hgate (by omega)⟩
    change Fintype.card ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) ≤ n ^ A + A
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · intro n
    apply Finset.sum_congr rfl
    intro e _
    let E : MvPolynomial ((V n ⊕ Fin (r n)) ⊕ Fin (r n)) F →ₐ[F]
        MvPolynomial (V n ⊕ Fin (r n)) F :=
      aeval (Sum.elim X fun i => if e i then 1 else 0)
    let E₀ : MvPolynomial (V n ⊕ Fin (r n)) F →ₐ[F] MvPolynomial (V n ⊕ Fin (r n)) F :=
      aeval (Sum.elim (fun v => X (Sum.inl v)) fun i => if e i then 1 else 0)
    have evalRename (p : MvPolynomial (V n ⊕ Fin (r n)) F) :
        E (rename (embed n) p) = E₀ p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp [E, E₀]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v ih =>
        simp only [map_mul, MvPolynomial.rename_X, ih]
        cases v <;> simp [E, E₀, embed]
    change E₀ (g n) * (∏ i : Fin (r n), if e i then X (Sum.inr i) else 1 - X (Sum.inr i)) =
      E (G n)
    simp only [G, map_mul, map_prod, evalRename]
    apply congrArg (fun q => E₀ (g n) * q)
    apply Finset.prod_congr rfl
    intro i _
    cases he : e i <;> simp [K, E, z, b, he]
```
