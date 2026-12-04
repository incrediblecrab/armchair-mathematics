```lean
namespace WitnessProfile

structure Test (F : Type) [CommSemiring F] where
  vars : Type
  [fin : Fintype vars]
  bits : ℕ
  verifier : MvPolynomial (vars ⊕ Fin bits) F

attribute [instance] Test.fin

noncomputable def Test.output {F : Type} [CommSemiring F] (v : Test F) :
    MvPolynomial v.vars F :=
  ∑ e : Fin v.bits → Bool,
    aeval (Sum.elim X fun i => if e i then 1 else 0) v.verifier

def Bounded {F V : Type} [CommSemiring F] [Fintype V]
    (p : MvPolynomial V F) (s : ℕ) : Prop :=
  Fintype.card V ≤ s ∧ p.totalDegree ≤ s ∧ Computes p s

def UniformProfile (F : Type) [CommSemiring F] : Prop :=
  ∃ a : ℕ, ∀ (m : ℕ) (v : Test F),
    Bounded v.verifier m → Bounded v.output (m ^ a + a)

private theorem pad {F V : Type} [CommSemiring F] {p : MvPolynomial V F}
    {s t : ℕ} (hp : Computes p s) (hst : s ≤ t) : Computes p t := by
  obtain ⟨l, hl, o, ho, hout⟩ := hp
  let u : ℕ → MvPolynomial V F := fun i => if i < s then l i else C 0
  refine ⟨u, ?_, o, lt_of_lt_of_le ho hst, ?_⟩
  · intro k hk
    by_cases hks : k < s
    · rcases hl k hks with ⟨v, hv⟩ | ⟨c, hc⟩ |
          ⟨i, hi, j, hj, hadd⟩ | ⟨i, hi, j, hj, hmul⟩
      · exact Or.inl ⟨v, by simpa [u, hks] using hv⟩
      · exact Or.inr (Or.inl ⟨c, by simpa [u, hks] using hc⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
          simpa [u, hks, lt_trans hi hks, lt_trans hj hks] using hadd⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
          simpa [u, hks, lt_trans hi hks, lt_trans hj hks] using hmul⟩))
    · exact Or.inr (Or.inl ⟨0, by simp [u, hks]⟩)
  · simpa [u, ho] using hout

private theorem bounded_mono {F V : Type} [CommSemiring F] [Fintype V]
    {p : MvPolynomial V F} {s t : ℕ} (hp : Bounded p s) (hst : s ≤ t) :
    Bounded p t :=
  ⟨hp.1.trans hst, hp.2.1.trans hst, pad hp.2.2 hst⟩

private noncomputable def emptyTest (F : Type) [CommSemiring F] : Test F where
  vars := Fin 0
  bits := 0
  verifier := C 0

private theorem empty_fits (F : Type) [CommSemiring F] (n : ℕ) :
    Bounded (emptyTest F).verifier (n + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [emptyTest, Fintype.card_sum]
  · simp [emptyTest]
  · refine ⟨fun _ => C 0, ?_, 0, by omega, rfl⟩
    intro k hk
    exact Or.inr (Or.inl ⟨0, rfl⟩)

-- Maximizing only up to a cutoff avoids assuming any uniform output bound.
private theorem capped_extremum (F : Type) [CommSemiring F] (n cap : ℕ) :
    ∃ u : Test F, Bounded u.verifier (n + 1) ∧
      ∀ s < cap, Bounded u.output s →
        ∀ v : Test F, Bounded v.verifier (n + 1) → Bounded v.output s := by
  classical
  induction cap with
  | zero =>
      exact ⟨emptyTest F, empty_fits F n, fun s hs => (Nat.not_lt_zero s hs).elim⟩
  | succ k ih =>
      by_cases h : ∃ v : Test F, Bounded v.verifier (n + 1) ∧ ¬ Bounded v.output k
      · obtain ⟨v, hv, hbad⟩ := h
        refine ⟨v, hv, ?_⟩
        intro s hs hvs
        exact (hbad (bounded_mono hvs (by omega))).elim
      · obtain ⟨u, hu, hprev⟩ := ih
        refine ⟨u, hu, ?_⟩
        intro s hs hus v hv
        by_cases he : s = k
        · subst s
          by_contra hbad
          exact h ⟨v, hv, hbad⟩
        · exact hprev s (by omega) hus v hv

private noncomputable def representative (F : Type) [CommSemiring F] (n : ℕ) : Test F :=
  Classical.choose (capped_extremum F n (n ^ n + n + 1))

private theorem representative_spec (F : Type) [CommSemiring F] (n : ℕ) :
    Bounded (representative F n).verifier (n + 1) ∧
      ∀ s < n ^ n + n + 1, Bounded (representative F n).output s →
        ∀ v : Test F, Bounded v.verifier (n + 1) → Bounded v.output s :=
  Classical.choose_spec (capped_extremum F n (n ^ n + n + 1))

noncomputable def criticalFamily (F : Type) [CommSemiring F] : Family F where
  vars := fun n => (representative F n).vars
  fin := fun n => (representative F n).fin
  poly := fun n => (representative F n).output

theorem criticalFamily_mem_VNP (F : Type) [CommSemiring F] :
    criticalFamily F ∈ VNP F := by
  refine ⟨fun n => (representative F n).bits,
    fun n => (representative F n).verifier, ?_, fun _ => rfl⟩
  refine ⟨1, fun n => ?_⟩
  change Bounded (representative F n).verifier (n ^ 1 + 1)
  simpa only [pow_one] using (representative_spec F n).1

private theorem absorb (a b : ℕ) :
    ∃ d : ℕ, ∀ n : ℕ, (max (n ^ b + b) (a + 1)) ^ a + a ≤ n ^ d + d := by
  let k := a + b + 1
  let d := (k ^ a + a) + k * a
  refine ⟨d, ?_⟩
  intro n
  by_cases hn : 2 ≤ n
  · have hnpos : 0 < n := by omega
    have grow (i : ℕ) : i + 1 ≤ n ^ i := by
      induction i with
      | zero => simp
      | succ i ih =>
          rw [pow_succ]
          calc
            i.succ + 1 ≤ (i + 1) * 2 := by omega
            _ ≤ n ^ i * n := Nat.mul_le_mul ih hn
    have hsum : n ^ b + b ≤ n ^ (b + 1) := by
      rw [pow_succ]
      have h₁ := grow b
      have h₂ := Nat.mul_le_mul_left (n ^ b) hn
      omega
    have hbk : n ^ (b + 1) ≤ n ^ k :=
      Nat.pow_le_pow_right hnpos (by dsimp only [k]; omega)
    have hak : n ^ a ≤ n ^ k :=
      Nat.pow_le_pow_right hnpos (by dsimp only [k]; omega)
    have hm : max (n ^ b + b) (a + 1) ≤ n ^ k :=
      max_le (hsum.trans hbk) ((grow a).trans hak)
    have hexp : k * a ≤ d := by dsimp only [d]; omega
    have hconst : a ≤ d := by dsimp only [d]; omega
    calc
      _ ≤ (n ^ k) ^ a + a :=
        Nat.add_le_add_right (Nat.pow_le_pow_left hm a) a
      _ = n ^ (k * a) + a := by rw [pow_mul]
      _ ≤ n ^ d + d := Nat.add_le_add (Nat.pow_le_pow_right hnpos hexp) hconst
  · have hn₁ : n ≤ 1 := by omega
    have hnb : n ^ b ≤ 1 := by
      simpa only [one_pow] using Nat.pow_le_pow_left hn₁ b
    have hm : max (n ^ b + b) (a + 1) ≤ k :=
      max_le (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    have hd : k ^ a + a ≤ d := by dsimp only [d]; omega
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left hm a) a).trans (by omega)

private theorem profile_of_critical {F : Type} [CommSemiring F]
    (h : criticalFamily F ∈ VP F) : UniformProfile F := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨d, hd⟩ := absorb a 1
  refine ⟨d, ?_⟩
  intro m v hv
  let t := max (m ^ 1 + 1) (a + 1)
  have ht : a + 1 ≤ t := le_max_right _ _
  have hm : m ≤ t + 1 := by
    have hle : m ^ 1 + 1 ≤ t := le_max_left _ _
    simp only [pow_one] at hle
    omega
  have hcut : t ^ a + a < t ^ t + t + 1 := by
    have hpow : t ^ a ≤ t ^ t := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hout : Bounded (representative F t).output (t ^ a + a) := ha t
  exact bounded_mono
    ((representative_spec F t).2 _ hcut hout v (bounded_mono hv hm)) (hd m)

private theorem collapse_of_profile {F : Type} [CommSemiring F]
    (hp : UniformProfile F) : VP F = VNP F := by
  obtain ⟨a, hc⟩ := hp
  refine Set.Subset.antisymm (vp_subset_vnp F) ?_
  rintro f ⟨r, g, ⟨b, hb⟩, hout⟩
  obtain ⟨d, hd⟩ := absorb a b
  refine ⟨d, fun n => ?_⟩
  let v : Test F := { vars := f.vars n, fin := f.fin n, bits := r n, verifier := g n }
  have hv : Bounded v.verifier (n ^ b + b) := hb n
  change Bounded (f.poly n) (n ^ d + d)
  rw [hout n]
  change Bounded v.output (n ^ d + d)
  apply bounded_mono (hc _ v hv)
  exact (Nat.add_le_add_right
    (Nat.pow_le_pow_left (le_max_left (n ^ b + b) (a + 1)) a) a).trans (hd n)

theorem notP_iff_uniformProfile :
    ¬ P ↔ ∃ (F : Type) (_ : Field F), UniformProfile F := by
  rw [notP_iff_field_eq]
  constructor
  · rintro ⟨F, inst, heq⟩
    letI : Field F := inst
    refine ⟨F, inst, profile_of_critical ?_⟩
    rw [heq]
    exact criticalFamily_mem_VNP F
  · rintro ⟨F, inst, hp⟩
    letI : Field F := inst
    exact ⟨F, inst, collapse_of_profile hp⟩

end WitnessProfile
```
