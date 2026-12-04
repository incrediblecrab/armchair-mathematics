```lean
private def wfStep {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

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
      have hshift : StrictMono (fun i : ℕ => s + i) :=
        fun _ _ hij => Nat.add_lt_add_left hij s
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
        simp [ha, Nat.succ_mul]; omega
      rw [Finset.sum_insert ha, ← hb]
      exact wf_computes_add hpa hs
    · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst S
      simpa using wf_computes_mono (Nat.le_succ m) hpa

noncomputable def wfBitSum {R V : Type} [CommSemiring R] {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) : MvPolynomial V R :=
  ∑ e : Fin r → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) p

theorem wf_computes_bits {R V : Type} [CommSemiring R] {r m : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) R) (hp : Computes p m) :
    Computes (wfBitSum p) (2 ^ r * (m + 1)) := by
  classical
  let v (e : Fin r → Bool) : MvPolynomial V R :=
    aeval (Sum.elim X fun i => if e i then 1 else 0) p
  have h := wf_computes_sum v Finset.univ (m := m)
    (fun e _ => wf_computes_plug p e hp) Finset.univ_nonempty
  simpa [v, wfBitSum, Fintype.card_fun] using h

structure WFVerifier (F : Type) [Field F] (m : ℕ) where
  v : ℕ
  r : ℕ
  p : MvPolynomial (Fin v ⊕ Fin r) F
  vars_le : v + r ≤ m
  deg_le : p.totalDegree ≤ m
  comp : Computes p m

def WFGood (F : Type) [Field F] (m s : ℕ) : Prop :=
  ∀ c : WFVerifier F m, Computes (wfBitSum c.p) s

theorem wf_good_some (F : Type) [Field F] (m : ℕ) : ∃ s, WFGood F m s := by
  refine ⟨2 ^ m * (m + 1), fun c => ?_⟩
  have hv := c.vars_le
  have hr : c.r ≤ m := by omega
  apply wf_computes_mono _ (wf_computes_bits c.p c.comp)
  gcongr

noncomputable def W (F : Type) [Field F] (m : ℕ) : ℕ := by
  classical
  exact Nat.find (wf_good_some F m)

theorem wf_W_le_iff (F : Type) [Field F] (m s : ℕ) :
    W F m ≤ s ↔ WFGood F m s := by
  classical
  constructor
  · intro hs c
    have h : WFGood F m (W F m) := Nat.find_spec (wf_good_some F m)
    exact wf_computes_mono hs (h c)
  · exact Nat.find_min' (wf_good_some F m)

theorem wf_W_empty (F : Type) [Field F] (m : ℕ) (he : ¬ Nonempty (WFVerifier F m)) :
    W F m = 0 := by
  have h := (wf_W_le_iff F m 0).2 (fun c => (he ⟨c⟩).elim)
  omega

theorem wf_W_attained (F : Type) [Field F] (m : ℕ) (hn : Nonempty (WFVerifier F m)) :
    ∃ c : WFVerifier F m, ∀ s, Computes (wfBitSum c.p) s → W F m ≤ s := by
  classical
  by_cases hz : W F m = 0
  · exact ⟨Classical.choice hn, fun s _ => hz ▸ Nat.zero_le s⟩
  have hfail : ¬ WFGood F m (W F m - 1) := by
    intro h
    have := (wf_W_le_iff F m _).2 h
    omega
  unfold WFGood at hfail
  obtain ⟨c, hc⟩ := Classical.not_forall.mp hfail
  refine ⟨c, fun s hs => ?_⟩
  by_contra h
  exact hc (wf_computes_mono (by omega) hs)

private noncomputable def wfDummy (F : Type) [Field F] (n : ℕ) :
    WFVerifier F (n + 1) where
  v := 0
  r := 0
  p := 0
  vars_le := by omega
  deg_le := by simp
  comp := by
    exact ⟨fun _ => 0, fun _ _ => Or.inr (.inl ⟨0, by simp⟩), 0, by omega, rfl⟩

theorem wf_profile_of_collapse (F : Type) [Field F] (hcoll : VNP F ⊆ VP F) :
    ∃ a : ℕ, ∀ m, W F m ≤ m ^ a + a := by
  classical
  have ha (n : ℕ) := wf_W_attained F (n + 1) ⟨wfDummy F n⟩
  choose c hc using ha
  let f : Family F :=
    { vars := fun n => Fin (c n).v, poly := fun n => wfBitSum (c n).p }
  have hf : f ∈ VNP F := by
    refine ⟨fun n => (c n).r, fun n => (c n).p, ?_, fun _ => rfl⟩
    refine ⟨1, fun n => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (Fin (c n).v ⊕ Fin (c n).r) ≤ n ^ 1 + 1
      simpa only [Fintype.card_sum, Fintype.card_fin, pow_one] using (c n).vars_le
    · simpa only [pow_one] using (c n).deg_le
    · simpa only [pow_one] using (c n).comp
  obtain ⟨a, hh⟩ := hcoll hf
  refine ⟨a, fun m => ?_⟩
  cases m with
  | zero =>
    have hz : ¬ Nonempty (WFVerifier F 0) := by
      rintro ⟨d⟩
      obtain ⟨_, _, k, hk, _⟩ := d.comp
      exact Nat.not_lt_zero k hk
    rw [wf_W_empty F 0 hz]
    exact Nat.zero_le _
  | succ n =>
    calc
      W F (n + 1) ≤ n ^ a + a := hc n _ (hh n).2.2
      _ ≤ (n + 1) ^ a + a := by gcongr <;> omega

#check MvPolynomial.totalDegree_sum
#check MvPolynomial.totalDegree_finsetSum
#check MvPolynomial.totalDegree_aeval
#check MvPolynomial.totalDegree_prod
#check MvPolynomial.totalDegree_pow
#check MvPolynomial.totalDegree_monomial
#check MvPolynomial.aeval_monomial
#check MvPolynomial.as_sum
#check MvPolynomial.rename_rename
#check Nat.lt_two_pow_self
```
