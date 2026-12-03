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
    (∑ e : K → Bool, ((∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) *
      f (fun j => e (ι j)))) = ∑ b : J → Bool, f b := by
  classical
  calc
    _ = ∑ e : K → Bool, ∑ b : J → Bool, if e = extendBits ι b then f b else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases good : ∀ k, k ∉ Set.range ι → e k = false
      · have hm : (∏ k : K, (1 - padCoeff A ι k * (if e k then 1 else 0))) = 1 := by
          apply Finset.prod_eq_one
          intro k _
          by_cases h : k ∈ Set.range ι
          · simp [padCoeff, h]
          · simp [padCoeff, h, good k h]
        simp [hm, extendBits_characterization, good, Finset.sum_ite_eq]
      · have bad : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          push Not at good
          exact good
        obtain ⟨k, hk, hke⟩ := bad
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, (1 - padCoeff A ι j * (if e j then 1 else 0))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp [padCoeff, hk, hkt]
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

@[simp] theorem plug_X_inl {V K R : Type} [CommSemiring R] (e : K → Bool) (v : V) :
    plug e (X (.inl v) : MvPolynomial (V ⊕ K) R) = X v := by simp [plug]

@[simp] theorem liftFree_X_inl {V W K R : Type} [CommSemiring R]
    (θ : V → MvPolynomial W R) (v : V) :
    liftFree θ (X (.inl v) : MvPolynomial (V ⊕ K) R) = rename Sum.inl (θ v) := by
  simp [liftFree]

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
    | inl v => simp
    | inr k => cases h : e k <;> simp [liftFree, plug, h]

theorem bitSum_liftFree {V W K R : Type} [CommSemiring R] [Fintype K] [DecidableEq K]
    (θ : V → MvPolynomial W R) (q : MvPolynomial (V ⊕ K) R) :
    bitSum (liftFree θ q) = aeval θ (bitSum q) := by
  simp [bitSum, plug_liftFree, map_sum]

noncomputable def padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) :
    MvPolynomial (V ⊕ K) R :=
  ∏ k : K, (1 - C (padCoeff R ι k) * X (.inr k))

theorem plug_padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) (e : K → Bool) :
    plug e (padMask (V := V) (R := R) ι) =
      ∏ k : K, (1 - padCoeff (MvPolynomial V R) ι k * (if e k then 1 else 0)) := by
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
  · rcases hθ v with ⟨w, hw⟩ | ⟨a, ha⟩
    · exact Or.inl ⟨w, by simp [h, hw]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [h, ha]⟩)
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

theorem computes_pad {R V : Type} [CommSemiring R] {p : MvPolynomial V R} {s b : ℕ}
    (hs : Computes p s) (hb : s ≤ b) : Computes p b := by
  obtain ⟨l, hl, k, hk, hout⟩ := hs
  refine ⟨fun i => if i < s then l i else C 0, ?_, k, hk.trans_le hb, by simp [hk, hout]⟩
  intro i _
  by_cases hi : i < s
  · rcases hl i hi with ⟨v, h⟩ | ⟨a, h⟩ | ⟨u, hu, z, hz, h⟩ | ⟨u, hu, z, hz, h⟩
    · exact Or.inl ⟨v, by simp [hi, h]⟩
    · exact Or.inr (Or.inl ⟨a, by simp [hi, h]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨u, hu, z, hz, by simp [hi, hu.trans hi, hz.trans hi, h]⟩))
  · exact Or.inr (Or.inl ⟨0, by simp [hi]⟩)

theorem reindex_budget (a b : ℕ) : ∃ c : ℕ, ∀ n, (n ^ a + a) ^ b + b ≤ n ^ c + c := by
  let c := (a + 1) * b + ((1 + a) ^ b + b)
  refine ⟨c, fun n => ?_⟩
  by_cases hsmall : n ≤ 1
  · have h : n ^ a ≤ 1 := by simpa using Nat.pow_le_pow_left hsmall a
    exact (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.add_le_add_right h a) b) b).trans
      (by dsimp [c]; omega)
  · have hn : 2 ≤ n := by omega
    have hdom (j : ℕ) : j ≤ n ^ j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ]
        have hp : 0 < n ^ j := pow_pos (by omega) _
        nlinarith [Nat.mul_le_mul_left (n ^ j) hn]
    have hm : n ^ a + a ≤ n ^ (a + 1) := by
      rw [pow_succ]
      nlinarith [hdom a, Nat.mul_le_mul_left (n ^ a) hn]
    calc
      _ ≤ (n ^ (a + 1)) ^ b + b := Nat.add_le_add_right (Nat.pow_le_pow_left hm b) b
      _ ≤ n ^ c + c := by
        rw [← pow_mul]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by dsimp [c]; omega))
          (by dsimp [c]; omega)

end UniversalVerifier
```
