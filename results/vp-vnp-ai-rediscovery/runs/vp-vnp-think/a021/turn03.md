```lean
namespace OddFiber

private abbrev Step {R V : Type} [CommSemiring R]
    (l : ℕ → MvPolynomial V R) (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ c : R, l k = C c) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem copyStep {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {b s : ℕ}
    (hl : ∀ j < s, Step l j) (hu : ∀ j < s, u (b + j) = l j)
    (j : ℕ) (hj : j < s) : Step u (b + j) := by
  rcases hl j hj with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, k, hk, ha⟩ | ⟨i, hi, k, hk, hm⟩
  · exact Or.inl ⟨v, (hu j hj).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (hu j hj).trans hc⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨b + i, by omega, b + k, by omega, ?_⟩))
    simpa only [hu j hj, hu i (hi.trans hj), hu k (hk.trans hj)] using ha
  · refine Or.inr (Or.inr (Or.inr ⟨b + i, by omega, b + k, by omega, ?_⟩))
    simpa only [hu j hj, hu i (hi.trans hj), hu k (hk.trans hj)] using hm

private theorem joinAdd {R V : Type} [CommSemiring R]
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (p + q) (s + t + 1) := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  obtain ⟨m, hm, j, hj, mout⟩ := hq
  let u : ℕ → MvPolynomial V R := fun k =>
    if k < s then l k else if k < s + t then m (k - s) else p + q
  have left (a : ℕ) (ha : a < s) : u a = l a := by simp [u, ha]
  have right (a : ℕ) (ha : a < t) : u (s + a) = m a := by
    simp [u, show ¬ s + a < s by omega, show s + a < s + t by omega]
  have last : u (s + t) = p + q := by simp [u, show ¬ s + t < s by omega]
  refine ⟨u, ?_, s + t, by omega, last⟩
  intro k hk
  by_cases h₁ : k < s
  · have h₀ (a : ℕ) (ha : a < s) : u (0 + a) = l a := by simpa using left a ha
    simpa only [Nat.zero_add] using copyStep hl h₀ k h₁
  by_cases h₂ : k < s + t
  · have he : s + (k - s) = k := by omega
    simpa only [he] using copyStep hm right (k - s) (by omega)
  have he : k = s + t := by omega
  subst k
  refine Or.inr (Or.inr (Or.inl ⟨i, by omega, s + j, by omega, ?_⟩))
  rw [last, left i hi, right j hj, hout, mout]

private theorem sumTapes {R V I : Type} [CommSemiring R] (p : I → MvPolynomial V R)
    (s : ℕ) (t : Finset I) :
    (∀ i ∈ t, Computes (p i) s) →
      Computes (∑ i ∈ t, p i) (1 + t.card * (s + 1)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty, Finset.card_empty, Nat.zero_mul, Nat.add_zero]
    exact ⟨fun _ => 0, fun _ _ => Or.inr (Or.inl ⟨0, by simp⟩), 0, by decide, rfl⟩
  | @insert a t ha ih =>
    intro hg
    have h := joinAdd (hg a (Finset.mem_insert_self _ _))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hb : 1 + (t.card + 1) * (s + 1) = s + (1 + t.card * (s + 1)) + 1 := by ring
    simpa [ha, hb] using h

private theorem plugTape {V : Type} {r s : ℕ}
    {p : MvPolynomial (V ⊕ Fin r) (ZMod 2)} (hp : Computes p s) (e : Fin r → Bool) :
    Computes (plugBits e p) s := by
  obtain ⟨l, hl, i, hi, hout⟩ := hp
  refine ⟨fun k => plugBits e (l k), ?_, i, hi, congrArg (plugBits e) hout⟩
  intro k hk
  rcases hl k hk with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨a, ha, b, hb, hadd⟩ | ⟨a, ha, b, hb, hmul⟩
  · cases v with
    | inl v => exact Or.inl ⟨v, by simp [hv, plugBits]⟩
    | inr j =>
      refine Or.inr (Or.inl ⟨if e j then 1 else 0, ?_⟩)
      cases he : e j <;> simp [hv, plugBits, he]
  · exact Or.inr (Or.inl ⟨c, by simp [hc, plugBits]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simp [hadd]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simp [hmul]⟩))

noncomputable def oddValues {V : Type} {r : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) : Finset (MvPolynomial V (ZMod 2)) := by
  classical
  let w := fun e : Fin r → Bool => plugBits e p
  exact (Finset.univ.image w).filter fun z =>
    (Finset.univ.filter fun e => w e = z).card % 2 = 1

theorem computes_of_odd_fibers {V : Type} {r s : ℕ}
    (p : MvPolynomial (V ⊕ Fin r) (ZMod 2)) (hp : Computes p s) :
    Computes (∑ e : Fin r → Bool, plugBits e p) (1 + (oddValues p).card * (s + 1)) := by
  classical
  let E := Fin r → Bool
  let w : E → MvPolynomial V (ZMod 2) := fun e => plugBits e p
  let t := Finset.univ.image w
  have ht (e : E) : w e ∈ t := Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩
  have parity (z : MvPolynomial V (ZMod 2)) (n : ℕ) :
      n • z = if n % 2 = 1 then z else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, ih]
      by_cases h : n % 2 = 1
      · simp [h, show (n + 1) % 2 ≠ 1 by omega, CharTwo.add_self_eq_zero]
      · simp [h, show (n + 1) % 2 = 1 by omega]
  have hsum : (∑ e : E, w e) = ∑ z ∈ oddValues p, z := by
    calc
      _ = ∑ e : E, ∑ z ∈ t, if w e = z then z else 0 := by
        apply Finset.sum_congr rfl
        intro e _
        symm
        calc
          _ = (if w e = w e then w e else 0) :=
            Finset.sum_eq_single (w e)
              (fun z _ hz => by simp [Ne.symm hz]) (fun h => (h (ht e)).elim)
          _ = _ := by simp
      _ = ∑ z ∈ t, ∑ e : E, if w e = z then z else 0 := Finset.sum_comm
      _ = ∑ z ∈ t, if (Finset.univ.filter fun e => w e = z).card % 2 = 1 then z else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        rw [← Finset.sum_filter, Finset.sum_const, parity]
      _ = _ := by unfold oddValues; rw [Finset.sum_filter]
  change Computes (∑ e : E, w e) _
  rw [hsum]
  apply sumTapes (fun z => z)
  intro z hz
  change z ∈ t.filter (fun v => (Finset.univ.filter fun e => w e = v).card % 2 = 1) at hz
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
  exact he ▸ plugTape hp e

end OddFiber
```
