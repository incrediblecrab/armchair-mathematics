```lean
namespace UniversalVerifier

noncomputable def extendBits {J K : Type} (ι : J ↪ K) (b : J → Bool) (k : K) : Bool := by
  classical
  exact if h : ∃ j, ι j = k then b h.choose else false

@[simp] theorem extendBits_at {J K : Type} (ι : J ↪ K) (b : J → Bool) (j : J) :
    extendBits ι b (ι j) = b j := by
  classical
  have h : ∃ i, ι i = ι j := ⟨j, rfl⟩
  simp only [extendBits, dif_pos h]
  rw [ι.injective h.choose_spec]

theorem extendBits_characterization {J K : Type} (ι : J ↪ K) (e : K → Bool) (b : J → Bool) :
    e = extendBits ι b ↔ (∀ k, k ∉ Set.range ι → e k = false) ∧ (fun j => e (ι j)) = b := by
  classical
  constructor
  · rintro rfl
    refine ⟨fun k hk => ?_, funext (extendBits_at ι b)⟩
    exact dif_neg hk
  · rintro ⟨hpad, rfl⟩
    funext k
    by_cases hk : k ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := hk
      simp
    · have hnot : ¬∃ j, ι j = k := hk
      simp [extendBits, hnot, hpad k hk]

noncomputable def padCoeff {J K : Type} (A : Type) [Zero A] [One A] (ι : J ↪ K) (k : K) : A := by
  classical
  exact if k ∈ Set.range ι then 0 else 1

theorem masked_padding_sum {J K A : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    [CommRing A] (ι : J ↪ K) (f : (J → Bool) → A) :
    (∑ e : K → Bool, (∏ k : K, 1 -
      padCoeff A ι k * (if e k then 1 else 0)) * f (fun j => e (ι j))) =
        ∑ b : J → Bool, f b := by
  classical
  calc
    _ = ∑ e : K → Bool, ∑ b : J → Bool, if e = extendBits ι b then f b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases good : ∀ k, k ∉ Set.range ι → e k = false
      · have hm : (∏ k : K, 1 - padCoeff A ι k * (if e k then 1 else 0)) = 1 := by
          apply Finset.prod_eq_one
          intro k _
          by_cases h : k ∈ Set.range ι
          · simp [padCoeff, h]
          · simp [padCoeff, h, good k h]
        simp [hm, extendBits_characterization, good, Finset.sum_ite_eq]
      · obtain ⟨k, hk, hke⟩ : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          simpa only [not_forall, Classical.not_imp] using good
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, 1 - padCoeff A ι j * (if e j then 1 else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [padCoeff, hk, hkt])
        simp [hm, extendBits_characterization, good]
    _ = ∑ b : J → Bool, ∑ e : K → Bool, if e = extendBits ι b then f b else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite_eq']

noncomputable def plug {V J R : Type} [CommSemiring R] (e : J → Bool) :
    MvPolynomial (V ⊕ J) R →ₐ[R] MvPolynomial V R :=
  aeval (Sum.elim X fun j => if e j then 1 else 0)

noncomputable def bitSum {V J R : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (p : MvPolynomial (V ⊕ J) R) : MvPolynomial V R :=
  ∑ e : J → Bool, plug e p

noncomputable def liftFree {V W K R : Type} [CommSemiring R] (θ : V → MvPolynomial W R) :
    MvPolynomial (V ⊕ K) R →ₐ[R] MvPolynomial (W ⊕ K) R :=
  aeval (Sum.elim (fun v => rename Sum.inl (θ v)) (fun k => X (.inr k)))

@[simp] theorem plug_rename_inl {V K R : Type} [CommSemiring R]
    (e : K → Bool) (q : MvPolynomial V R) :
    plug e (rename (Sum.inl : V → V ⊕ K) q) = q := by
  induction q using MvPolynomial.induction_on <;> simp_all [plug]

theorem plug_liftFree {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (e : K → Bool) (q : MvPolynomial (V ⊕ K) R) :
    plug e (liftFree θ q) = aeval θ (plug e q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree, plug]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    cases i with
    | inl v => simp [liftFree, plug, ← plug_rename_inl e (θ v)]
    | inr k => cases h : e k <;> simp [liftFree, plug, h]

theorem bitSum_liftFree {V W K R : Type} [CommSemiring R] [Fintype K] [DecidableEq K]
    (θ : V → MvPolynomial W R) (q : MvPolynomial (V ⊕ K) R) :
    bitSum (liftFree θ q) = aeval θ (bitSum q) := by
  simp [bitSum, plug_liftFree, map_sum]

noncomputable def padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) :
    MvPolynomial (V ⊕ K) R :=
  ∏ k : K, 1 - C (padCoeff R ι k) * X (.inr k)

theorem plug_padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) (e : K → Bool) :
    plug e (padMask (V := V) (R := R) ι) =
      ∏ k : K, 1 - padCoeff (MvPolynomial V R) ι k * (if e k then 1 else 0) := by
  classical
  unfold padMask
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  by_cases hk : k ∈ Set.range ι <;> simp [plug, padCoeff, hk]

theorem plug_rename_bits {V J K R : Type} [CommSemiring R] (ι : J ↪ K)
    (e : K → Bool) (g : MvPolynomial (V ⊕ J) R) :
    plug e (rename (Sum.map id ι) g) = plug (fun j => e (ι j)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [plug]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases v <;> simp [plug]

theorem bitSum_padded {V J K R : Type} [CommRing R] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (ι : J ↪ K) (g : MvPolynomial (V ⊕ J) R) :
    bitSum (padMask ι * rename (Sum.map id ι) g) = bitSum g := by
  unfold bitSum
  simp only [map_mul, plug_padMask, plug_rename_bits]
  exact masked_padding_sum ι fun b => plug b g

theorem computes_projection {V W R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (hθ : ∀ v, (∃ w, θ v = X w) ∨ ∃ a, θ v = C a)
    {q : MvPolynomial V R} {s : ℕ} (hq : Computes q s) : Computes (aeval θ q) s := by
  obtain ⟨l, hl, o, ho, hout⟩ := hq
  refine ⟨fun i => aeval θ (l i), ?_, o, ho, congrArg (aeval θ) hout⟩
  intro i hi
  rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
  · rw [h, aeval_X]
    rcases hθ v with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inl ⟨a, by simp [h]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [h]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [h]⟩))

theorem padded_projection_transfers_budget {U V J K R : Type} [CommRing R] [Fintype J] [Fintype K]
    [DecidableEq J] [DecidableEq K] (ι : J ↪ K) (θ : U → MvPolynomial V R)
    (hθ : ∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a)
    (q : MvPolynomial (U ⊕ K) R) (g : MvPolynomial (V ⊕ J) R)
    (he : liftFree θ q = padMask ι * rename (Sum.map id ι) g) {s : ℕ}
    (hq : Computes (bitSum q) s) : Computes (bitSum g) s := by
  have h := computes_projection θ hθ hq
  rwa [← bitSum_liftFree, he, bitSum_padded] at h

end UniversalVerifier
```
