```lean
namespace FiberParity

abbrev K := ZMod 2
abbrev Bits (r : ℕ) := Fin r → Bool

noncomputable def parity {r k : ℕ} (h : Bits r → Bits k) (b : Bits k) : K := by
  classical
  exact ∑ e : Bits r, if b = h e then 1 else 0

noncomputable def oddImage {r k : ℕ} (h : Bits r → Bits k) : Finset (Bits k) := by
  classical
  exact Finset.univ.filter (fun b => parity h b = 1)

theorem dichotomy (z : K) : z = 0 ∨ z = 1 := by
  fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem compress {r k : ℕ} {A : Type} [AddCommMonoid A] [Module K A]
    (h : Bits r → Bits k) (v : Bits k → A) :
    ∑ e : Bits r, v (h e) = ∑ b ∈ oddImage h, v b := by
  classical
  calc
    _ = ∑ e : Bits r, ∑ b : Bits k, (if b = h e then (1 : K) else 0) • v b := by
      simp [ite_smul]
    _ = ∑ b : Bits k, parity h b • v b := by
      rw [Finset.sum_comm]
      simp only [parity, Finset.sum_smul]
    _ = _ := by
      rw [oddImage, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      rcases dichotomy (parity h b) with hz | hz <;> simp [hz]

private def Gate {V R : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R) (k : ℕ) :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyGate {V R : Type} [CommSemiring R] {l L : ℕ → MvPolynomial V R}
    (d : ℕ) {k : ℕ} (hg : Gate l k) (hc : ∀ i ≤ k, L (d + i) = l i) :
    Gate L (d + k) := by
  unfold Gate
  rw [hc k le_rfl]
  rcases hg with hv | ha | ⟨i, hi, j, hj, he⟩ | ⟨i, hi, j, hj, he⟩
  · exact Or.inl hv
  · exact Or.inr (Or.inl ha)
  · exact Or.inr (Or.inr (Or.inl ⟨d+i, by omega, d+j, by omega, by
      rw [hc i hi.le, hc j hj.le]; exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d+i, by omega, d+j, by omega, by
      rw [hc i hi.le, hc j hj.le]; exact he⟩))

theorem computes_add_cut {V R : Type} [CommSemiring R] {p q : MvPolynomial V R}
    {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  obtain ⟨u, hu, j, hj, jout⟩ := hq
  let L (n : ℕ) := if n < s then l n else if n < s+t then u (n-s) else p+q
  refine ⟨L, ?_, s+t, by omega, by simp [L]⟩
  intro n hn
  change Gate L n
  by_cases hn₁ : n < s
  · have hh : Gate L (0+n) := copyGate 0 (l := l) (hl n hn₁) (by
      intro z hz
      simp [L, show z < s by omega])
    simpa using hh
  · by_cases hn₂ : n < s+t
    · have hh : Gate L (s+(n-s)) := copyGate s (l := u) (hu (n-s) (by omega)) (by
        intro z hz
        simp [L, show s+z < s+t by omega, show ¬ s+z < s by omega])
      simpa only [show s+(n-s) = n by omega] using hh
    · have he : n = s+t := by omega
      subst n
      refine Or.inr (Or.inr (Or.inl ⟨i, by omega, s+j, by omega, ?_⟩))
      simp [L, hi, hj, hout, jout, show ¬ s+j < s by omega, show s+j < s+t by omega]

theorem computes_finset_cut {V R I : Type} [CommSemiring R] (p : I → MvPolynomial V R)
    {s : ℕ} (hp : ∀ i, Computes (p i) s) (T : Finset I) :
    Computes (∑ i ∈ T, p i) (1 + T.card * (s+1)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    convert computes_add_cut (hp a) ih using 1 <;> ring

theorem computes_plug {V : Type} {k s : ℕ} (b : Bits k)
    {q : MvPolynomial (V ⊕ Fin k) K} (hq : Computes q s) : Computes (plugBits b q) s := by
  obtain ⟨l, hl, i, hi, he⟩ := hq
  refine ⟨fun j => plugBits b (l j), ?_, i, hi, congrArg (plugBits b) he⟩
  intro n hn
  rcases hl n hn with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, plugBits]⟩
    | inr j =>
      refine Or.inr (Or.inl ⟨if b j then 1 else 0, ?_⟩)
      cases hb : b j <;> simp [hv, plugBits, hb]
  · exact Or.inr (Or.inl ⟨c, by simp [hc, plugBits]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by simp [hmul]⟩))

theorem computes_odd_cut {V : Type} {r k s : ℕ} (h : Bits r → Bits k)
    {q : MvPolynomial (V ⊕ Fin k) K} (hq : Computes q s) :
    Computes (∑ e : Bits r, plugBits (h e) q) (1 + (oddImage h).card * (s+1)) := by
  rw [compress h (fun b => plugBits b q)]
  exact computes_finset_cut _ (fun b => computes_plug b hq) _

theorem missingFactor {r : ℕ} (d : Fin r →₀ ℕ) (i : Fin r) (hi : d i = 0) :
    (∏ j : Fin r, if d j = 0 then (0 : K) else 1) = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [hi]

end FiberParity
```
