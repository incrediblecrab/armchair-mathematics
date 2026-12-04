```lean
namespace DenseOutput

private def Legal {R V : Type} [CommSemiring R] (l : ℕ → MvPolynomial V R)
    (k : ℕ) : Prop :=
  (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
    (∃ i < k, ∃ j < k, l k = l i + l j) ∨
    (∃ i < k, ∃ j < k, l k = l i * l j)

private theorem shifted {R V : Type} [CommSemiring R]
    {l u : ℕ → MvPolynomial V R} {k : ℕ} (a : ℕ) (h : Legal l k)
    (he : ∀ i ≤ k, u (a + i) = l i) : Legal u (a + k) := by
  rcases h with ⟨v, hv⟩ | ⟨c, hc⟩ | ⟨i, hi, j, hj, ha⟩ | ⟨i, hi, j, hj, hm⟩
  · exact Or.inl ⟨v, (he k le_rfl).trans hv⟩
  · exact Or.inr (Or.inl ⟨c, (he k le_rfl).trans hc⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a + i, by omega, a + j, by omega, by
      simpa only [he k le_rfl, he i hi.le, he j hj.le] using ha⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a + i, by omega, a + j, by omega, by
      simpa only [he k le_rfl, he i hi.le, he j hj.le] using hm⟩))

private theorem weaken {R V : Type} [CommSemiring R] {p : MvPolynomial V R}
    {s t : ℕ} (h : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := h
  let u : ℕ → MvPolynomial V R := fun i => if i < s then l i else C 0
  refine ⟨u, ?_, o, by omega, by simpa [u, ho] using hout⟩
  intro k _
  by_cases hk : k < s
  · have hh := shifted (u := u) 0 (show Legal l k from hl k hk) (by
      intro i hi
      simp [u, show i < s by omega])
    simpa only [Nat.zero_add] using hh
  · exact Or.inr (Or.inl ⟨0, by simp [u, hk]⟩)

private def op {R V : Type} [CommSemiring R] (b : Bool)
    (p q : MvPolynomial V R) := if b then p * q else p + q

private theorem joinGates {R V : Type} [CommSemiring R] (b : Bool)
    {p q : MvPolynomial V R} {s t : ℕ} (hp : Computes p s) (hq : Computes q t) :
    Computes (op b p q) (s + t + 1) := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  obtain ⟨m, hm, z, hz, hzout⟩ := hq
  let u : ℕ → MvPolynomial V R := fun i =>
    if i < s then l i else if i < s + t then m (i - s) else op b p q
  have hend : u (s + t) = op b p q := by
    simp [u, show ¬ s + t < s by omega]
  refine ⟨u, ?_, s + t, by omega, hend⟩
  intro k hk
  by_cases h₁ : k < s
  · have hh := shifted (u := u) 0 (show Legal l k from hl k h₁) (by
      intro i hi
      simp [u, show i < s by omega])
    simpa only [Nat.zero_add] using hh
  · by_cases h₂ : k < s + t
    · have hh := shifted (u := u) s (show Legal m (k - s) from hm _ (by omega)) (by
        intro i hi
        simp [u, show ¬ s + i < s by omega, show s + i < s + t by omega])
      simpa only [show s + (k - s) = k by omega] using hh
    · have he : k = s + t := by omega
      subst k
      have hp' : u o = p := by simpa [u, ho] using hout
      have hq' : u (s + z) = q := by
        simpa [u, show ¬ s + z < s by omega, show s + z < s + t by omega] using hzout
      cases b with
      | false =>
        exact Or.inr (Or.inr (Or.inl ⟨o, by omega, s + z, by omega, by
          simp [hend, hp', hq', op]⟩))
      | true =>
        exact Or.inr (Or.inr (Or.inr ⟨o, by omega, s + z, by omega, by
          simp [hend, hp', hq', op]⟩))

private theorem constGate {R V : Type} [CommSemiring R] (a : R) :
    Computes (C a : MvPolynomial V R) 1 :=
  ⟨fun _ => C a, fun _ _ => Or.inr (Or.inl ⟨a, rfl⟩), 0, by decide, rfl⟩

private theorem varGate {R V : Type} [CommSemiring R] (i : V) :
    Computes (X i : MvPolynomial V R) 1 :=
  ⟨fun _ => X i, fun _ _ => Or.inl ⟨i, rfl⟩, 0, by decide, rfl⟩

private theorem sumGates {R V I : Type} [CommSemiring R] (t : Finset I)
    (q : I → MvPolynomial V R) (s : ℕ) (h : ∀ i ∈ t, Computes (q i) s) :
    Computes (∑ i ∈ t, q i) (1 + t.card * (s + 1)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using constGate (V := V) (0 : R)
  | @insert i t hi ih =>
    have hh : Computes (q i + ∑ j ∈ t, q j) (s + (1 + t.card * (s + 1)) + 1) :=
      joinGates false (h i (by simp)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [show s + (1 + t.card * (s + 1)) + 1 = 1 + (t.card + 1) * (s + 1) by ring] at hh
    simpa [hi] using hh

private noncomputable def letter {V : Type} : Option V → (V →₀ ℕ)
  | none => 0
  | some i => Finsupp.single i 1

private noncomputable def spell {V : Type} {k : ℕ} (w : Fin k → Option V) : V →₀ ℕ :=
  ∑ i, letter (w i)

private theorem word_exists {V : Type} [Fintype V] (k : ℕ) (d : V →₀ ℕ)
    (hb : (∑ i, d i) ≤ k) : ∃ w : Fin k → Option V, spell w = d := by
  classical
  induction k generalizing d with
  | zero =>
    have hz : d = 0 := by
      apply Finsupp.ext
      intro i
      change d i = 0
      have hi : d i ≤ ∑ j, d j :=
        Finset.single_le_sum (f := fun j => d j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ⟨fun _ => none, by simp [spell, letter, hz]⟩
  | succ k ih =>
    by_cases hz : d = 0
    · exact ⟨fun _ => none, by simp [spell, letter, hz]⟩
    · have hn : ∃ j, d j ≠ 0 := by
        by_contra h
        apply hz
        apply Finsupp.ext
        intro i
        change d i = 0
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hn
      let u : V →₀ ℕ := Finsupp.single j 1
      have hle : u ≤ d := by
        intro i
        by_cases hi : i = j
        · subst i
          simpa [u] using Nat.one_le_iff_ne_zero.mpr hj
        · simp [u, Finsupp.single_apply, hi, Ne.symm hi]
      let c := d - u
      have huc : u + c = d := by
        rw [add_comm]
        exact tsub_add_cancel_of_le hle
      have hsum : (∑ i, u i) + (∑ i, c i) = ∑ i, d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun a : V →₀ ℕ => a i) huc
      have hu : (∑ i, u i) = 1 := by simp [u, Finsupp.single_apply]
      obtain ⟨w, hw⟩ := ih c (by omega)
      refine ⟨Fin.cons (some j) w, ?_⟩
      rw [spell, Fin.sum_univ_succ]
      simpa only [Fin.cons_zero, Fin.cons_succ] using ((congrArg (u + ·) hw).trans huc)

private theorem monomialGates {R V : Type} [CommSemiring R] (a : R)
    {k : ℕ} (w : Fin k → Option V) :
    Computes (monomial (spell w) a) (2 * k + 1) := by
  induction k with
  | zero =>
    rw [show spell w = 0 by simp [spell]]
    exact constGate a
  | succ k ih =>
    let tail : Fin k → Option V := fun i => w i.succ
    have he : spell w = letter (w 0) + spell tail := by
      exact Fin.sum_univ_succ (fun i => letter (w i))
    have hl : Computes (monomial (letter (w 0)) (1 : R)) 1 := by
      cases h : w 0 with
      | none => exact constGate (V := V) (1 : R)
      | some v => exact varGate (R := R) v
    have hh : Computes (monomial (letter (w 0)) (1 : R) * monomial (spell tail) a)
        (1 + (2 * k + 1) + 1) := joinGates true hl (ih tail)
    have hmul : monomial (letter (w 0)) (1 : R) * monomial (spell tail) a =
        monomial (spell w) a := by
      rw [he]
      first
      | rw [MvPolynomial.monomial_mul, one_mul]
      | rw [MvPolynomial.monomial_mul_monomial, one_mul]
      | simp
    rw [hmul] at hh
    simpa only [show 1 + (2 * k + 1) + 1 = 2 * (k + 1) + 1 by omega] using hh

/-- In particular, bounded degree slack in the characteristic-two Boolean sum
gives polynomial gate cost in the number of free variables. -/
theorem computes_of_degree_le {R V : Type} [CommSemiring R] [Fintype V]
    (p : MvPolynomial V R) {k : ℕ} (hp : p.totalDegree ≤ k) :
    Computes p (1 + (Fintype.card V + 1) ^ k * (2 * k + 2)) := by
  classical
  have enc (d : V →₀ ℕ) (hd : d ∈ p.support) : ∃ w : Fin k → Option V, spell w = d := by
    apply word_exists
    calc
      (∑ i, d i) = d.sum (fun _ n => n) := by
        symm
        change (∑ i ∈ d.support, d i) = ∑ i, d i
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        by_contra h
        exact hi (Finsupp.mem_support_iff.mpr h)
      _ ≤ p.totalDegree := le_totalDegree hd
      _ ≤ k := hp
  have hsub : p.support ⊆ Finset.univ.image (spell (V := V) (k := k)) := by
    intro d hd
    obtain ⟨w, hw⟩ := enc d hd
    exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
  have hc : p.support.card ≤ (Fintype.card V + 1) ^ k := by
    calc
      _ ≤ (Finset.univ.image (spell (V := V) (k := k))).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k → Option V)).card := Finset.card_image_le
      _ = _ := by simp [Fintype.card_fun, Nat.add_comm]
  have hterm (d : V →₀ ℕ) (hd : d ∈ p.support) :
      Computes (monomial d (p.coeff d)) (2 * k + 1) := by
    obtain ⟨w, hw⟩ := enc d hd
    rw [← hw]
    exact monomialGates _ w
  have hs := sumGates p.support (fun d => monomial d (p.coeff d)) (2 * k + 1) hterm
  rw [← p.as_sum] at hs
  exact weaken hs (Nat.add_le_add_left (Nat.mul_le_mul_right (2 * k + 2) hc) 1)

end DenseOutput
```
