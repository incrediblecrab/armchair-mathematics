```lean
private def wfStep {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem wfStep_copy {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {idx : ℕ → ℕ} {s k : ℕ}
    (hidx : StrictMono idx) (hu : ∀ i < s, u (idx i) = l i)
    (hk : k < s) (h : wfStep l k) : wfStep u (idx k) := by
  unfold wfStep at *
  rw [hu k hk]
  rcases h with hx | hc | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hx
  · exact Or.inr (.inl hc)
  · exact Or.inr (.inr (.inl ⟨idx i, hidx hi, idx j, hidx hj, by
      rwa [hu i (hi.trans hk), hu j (hj.trans hk)]⟩))
  · exact Or.inr (.inr (.inr ⟨idx i, hidx hi, idx j, hidx hj, by
      rwa [hu i (hi.trans hk), hu j (hj.trans hk)]⟩))

theorem wf_computes_mono {R V : Type} [CommSemiring R]
    {p : MvPolynomial V R} {s t : ℕ} (hst : s ≤ t) (hp : Computes p s) :
    Computes p t := by
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  let u : ℕ → MvPolynomial V R := fun i => if i < s then l i else C 0
  have hu (i : ℕ) (hi : i < s) : u i = l i := by simp [u, hi]
  refine ⟨u, ?_, k, hk.trans_le hst, (hu k hk).trans hout⟩
  intro i _
  by_cases hi : i < s
  · exact wfStep_copy (idx := id) strictMono_id hu hi (hl i hi)
  · exact Or.inr (.inl ⟨0, by simp [u, hi]⟩)

theorem wf_computes_add {R V : Type} [CommSemiring R]
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, a, ha, houta⟩ := hp
  obtain ⟨v, hv, b, hb, houtb⟩ := hq
  let u : ℕ → MvPolynomial V R := fun i =>
    if i < s then l i else if i < s + t then v (i - s) else p + q
  have hL (i : ℕ) (hi : i < s) : u i = l i := by simp [u, hi]
  have hR (i : ℕ) (hi : i < t) : u (s + i) = v i := by
    have hn : ¬s + i < s := by omega
    have hy : s + i < s + t := by omega
    simp [u, hn, hy]
  have hlast : u (s + t) = p + q := by
    have hn : ¬s + t < s := by omega
    simp [u, hn]
  refine ⟨u, ?_, s + t, by omega, hlast⟩
  intro k hk
  change wfStep u k
  by_cases hks : k < s
  · exact wfStep_copy (idx := id) strictMono_id hL hks (hl k hks)
  · by_cases hkt : k < s + t
    · have hsub : k - s < t := by omega
      have hshift : StrictMono (fun i : ℕ => s + i) := by
        intro i j hij
        omega
      have h := wfStep_copy hshift hR hsub (hv (k - s) hsub)
      exact (show s + (k - s) = k by omega) ▸ h
    · have heq : k = s + t := by omega
      subst k
      exact Or.inr (.inr (.inl ⟨a, by omega, s + b, by omega, by
        rw [hlast, hL a ha, hR b hb, houta, houtb]⟩))

theorem wf_computes_plug {R V : Type} [CommSemiring R] {r m : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) (e : Fin r → Bool) (hp : Computes p m) :
    Computes (aeval (Sum.elim (X : V → MvPolynomial V R)
      (fun i => if e i then 1 else 0)) p) m := by
  let φ : MvPolynomial (V ⊕ Fin r) R →ₐ[R] MvPolynomial V R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0)
  change Computes (φ p) m
  obtain ⟨l, hl, k, hk, hout⟩ := hp
  refine ⟨fun i => φ (l i), ?_, k, hk, congrArg (fun z => φ z) hout⟩
  intro t ht
  rcases hl t ht with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, φ]⟩
    | inr i =>
      refine Or.inr (.inl ⟨if e i then (1 : R) else 0, ?_⟩)
      cases h : e i <;> simp [hv, φ, h]
  · exact Or.inr (.inl ⟨c, by simp [hc, φ]⟩)
  · exact Or.inr (.inr (.inl ⟨i, hi, j, hj, by simp [he]⟩))
  · exact Or.inr (.inr (.inr ⟨i, hi, j, hj, by simp [he]⟩))

theorem wf_computes_sum {R V I : Type} [CommSemiring R]
    (p : I → MvPolynomial V R) (S : Finset I) {m : ℕ}
    (hp : ∀ i ∈ S, Computes (p i) m) (hne : S.Nonempty) :
    Computes (∑ i ∈ S, p i) (S.card * (m + 1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hne
  | @insert a S ha ih =>
    have hpa : Computes (p a) m := hp a (by simp)
    by_cases hS : S.Nonempty
    · have hs := ih (fun i hi => hp i (by simp [hi])) hS
      have hb : m + S.card * (m + 1) + 1 = (insert a S).card * (m + 1) := by
        simp [ha, Nat.add_mul, Nat.succ_mul] <;> omega
      rw [Finset.sum_insert ha, ← hb]
      exact wf_computes_add hpa hs
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simpa using wf_computes_mono (Nat.le_succ m) hpa

theorem wf_computes_bits {R V : Type} [CommSemiring R] {r m : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) (hp : Computes p m) :
    Computes (∑ e : Fin r → Bool, aeval (Sum.elim (X : V → MvPolynomial V R)
      (fun i => if e i then 1 else 0)) p) (2 ^ r * (m + 1)) := by
  classical
  let v (e : Fin r → Bool) : MvPolynomial V R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0) p
  have h := wf_computes_sum v Finset.univ (m := m)
    (fun e _ => wf_computes_plug p e hp) Finset.univ_nonempty
  simpa [v, Fintype.card_fun] using h
```
