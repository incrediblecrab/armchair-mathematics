```lean
namespace UniversalVerifier

abbrev Slots (m : ℕ) := Fin m ⊕ Fin m
abbrev Public (A : Type) (m : ℕ) := A ⊕ (Fin m ⊕ Fin m)

def wire {A : Type} {m : ℕ} : A ⊕ Slots m → Public A m ⊕ Fin m
  | .inl a => .inl (.inl a)
  | .inr (.inl v) => .inl (.inr (.inl v))
  | .inr (.inr j) => .inr j

noncomputable def masked {A F : Type} [CommRing F] {m : ℕ}
    (q : MvPolynomial (A ⊕ Slots m) F) : MvPolynomial (Public A m ⊕ Fin m) F :=
  (∏ j : Fin m, (1 - X (.inl (.inr (.inr j))) * X (.inr j))) * rename wire q

noncomputable def padCoeff {J K : Type} (A : Type) [Zero A] [One A] (ι : J ↪ K) (k : K) : A := by
  classical
  exact if k ∈ Set.range ι then 0 else 1

noncomputable def padMask {V J K R : Type} [CommRing R] [Fintype K] (ι : J ↪ K) :
    MvPolynomial (V ⊕ K) R :=
  ∏ k : K, (1 - C (padCoeff R ι k) * X (.inr k))

noncomputable def liftFree {V W K R : Type} [CommSemiring R] (θ : V → MvPolynomial W R) :
    MvPolynomial (V ⊕ K) R →ₐ[R] MvPolynomial (W ⊕ K) R :=
  aeval (Sum.elim (fun v => rename Sum.inl (θ v)) (fun k => X (.inr k)))

noncomputable def decode {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    MvPolynomial V F := by
  classical
  exact if h : ∃ v, ι v = k then X h.choose else C 0

@[simp] theorem decode_image {V K F : Type} [CommSemiring F] (ι : V ↪ K) (v : V) :
    decode (F := F) ι (ι v) = X v := by
  classical
  have hv : ∃ z, ι z = ι v := ⟨v, rfl⟩
  simp only [decode, dif_pos hv]
  rw [ι.injective hv.choose_spec]

theorem decode_leaf {V K F : Type} [CommSemiring F] (ι : V ↪ K) (k : K) :
    (∃ v, decode (F := F) ι k = X v) ∨ ∃ c, decode (F := F) ι k = C c := by
  classical
  unfold decode
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

noncomputable def routing {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) : Public A m → MvPolynomial V F
  | .inl a => C (c a)
  | .inr (.inl i) => decode ι i
  | .inr (.inr j) => C (padCoeff F κ j)

noncomputable def slotEval {V F : Type} [CommRing F] {m : ℕ} (ι : V ↪ Fin m) :
    Slots m → MvPolynomial (V ⊕ Fin m) F :=
  Sum.elim (fun v => rename Sum.inl (decode ι v)) (fun j => X (.inr j))

theorem slotEval_recovers {V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m) (g : MvPolynomial (V ⊕ J) F) :
    aeval (slotEval ι) (rename (Sum.map ι κ) g) = rename (Sum.map id κ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp]
    cases i <;> simp [slotEval]

theorem routed_core {A V J F : Type} [CommRing F] {m : ℕ}
    (c : A → F) (ι : V ↪ Fin m) (κ : J ↪ Fin m) (q : MvPolynomial (A ⊕ Slots m) F) :
    liftFree (routing c ι κ) (rename wire q) =
      aeval (slotEval ι) (aeval (Sum.elim (fun a => C (c a)) X) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [liftFree]
  | add p q hp hq => simp [hp, hq]
  | mul_X p z hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp]
    congr 1
    rcases z with a | (i | j) <;> simp [wire, routing, slotEval, liftFree]

-- Only the scalar-parameter realization for the renamed verifier is needed.
-- Free inputs outside the embedding may be set to zero, even when V is empty.
theorem masked_fixed_projection {A V J F : Type} [CommRing F] {m : ℕ}
    (ι : V ↪ Fin m) (κ : J ↪ Fin m)
    (q : MvPolynomial (A ⊕ Slots m) F) (g : MvPolynomial (V ⊕ J) F)
    (hr : ∃ c : A → F, aeval (Sum.elim (fun a => C (c a)) X) q = rename (Sum.map ι κ) g) :
    ∃ θ : Public A m → MvPolynomial V F,
      (∀ u, (∃ v, θ u = X v) ∨ ∃ a, θ u = C a) ∧
        liftFree θ (masked q) = padMask κ * rename (Sum.map id κ) g := by
  obtain ⟨c, hc⟩ := hr
  refine ⟨routing c ι κ, ?_, ?_⟩
  · rintro (a | (i | j))
    · exact Or.inr ⟨c a, rfl⟩
    · exact decode_leaf ι i
    · exact Or.inr ⟨padCoeff F κ j, rfl⟩
  · unfold masked
    rw [map_mul, routed_core, hc, slotEval_recovers]
    congr 1
    unfold padMask
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [liftFree, routing]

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
        rw [hm, one_mul]
        simp only [extendBits_characterization, good, true_and]
        simp
      · have bad : ∃ k, k ∉ Set.range ι ∧ e k ≠ false := by
          push Not at good
          exact good
        obtain ⟨k, hk, hke⟩ := bad
        have hkt : e k = true := by cases h : e k <;> simp_all
        have hm : (∏ j : K, (1 - padCoeff A ι j * (if e j then 1 else 0))) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ k)
          simp [padCoeff, hk, hkt]
        rw [hm, zero_mul]
        simp only [extendBits_characterization, good, false_and, if_false, Finset.sum_const_zero]
    _ = ∑ b : J → Bool, ∑ e : K → Bool, if e = extendBits ι b then f b else 0 :=
      Finset.sum_comm
    _ = _ := by simp [Finset.sum_ite_eq']

end UniversalVerifier
```
