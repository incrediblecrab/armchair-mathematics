```lean
namespace FilteredDivision

theorem adjoin_of_filtered_representatives
    {A : Type} [CommRing A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) (f : A) (d : A → ℕ)
    (hf : 0 < d f)
    (hmul : ∀ q : A, q ≠ 0 → d (f * q) = d f + d q)
    (hsub : ∀ a b : A, d (a - b) ≤ max (d a) (d b))
    (hrep : ∀ a : A, ∃ b ∈ B, d b ≤ d a ∧ f ∣ a - b) :
    B ⊔ Algebra.adjoin ℂ {f} = ⊤ := by
  let S := B ⊔ Algebra.adjoin ℂ {f}
  have hfS : f ∈ S := (show Algebra.adjoin ℂ {f} ≤ S from le_sup_right)
    (Algebra.subset_adjoin (Set.mem_singleton f))
  have aux (k : ℕ) : ∀ a : A, d a = k → a ∈ S := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a ha
      obtain ⟨b, hb, hba, q, he⟩ := hrep a
      have hbS : b ∈ S := (show B ≤ S from le_sup_left) hb
      by_cases hq : q = 0
      · subst q
        have hab : a = b := sub_eq_zero.mp (by simpa using he)
        exact hab ▸ hbS
      have hle := hsub a b
      rw [he, hmul q hq, max_eq_left hba] at hle
      have hqS := ih (d q) (by omega) q rfl
      rw [show a = b + f * q by linear_combination he]
      exact S.add_mem hbS (S.mul_mem hfS hqS)
  exact top_unique fun a _ => aux (d a) a rfl

private theorem hopfian {R : Type} [CommRing R] [IsNoetherianRing R]
    (L : R →+* R) (hs : Function.Surjective L) : Function.Injective L := by
  have hi : Function.Injective (Ideal.comap L) := by
    intro I J he
    ext x
    obtain ⟨y, rfl⟩ := hs x
    change y ∈ Ideal.comap L I ↔ y ∈ Ideal.comap L J
    rw [he]
  have hstrict {I J : Ideal R} (h : I < J) :
      Ideal.comap L I < Ideal.comap L J :=
    lt_of_le_of_ne (fun _ hx => h.le hx) (fun he => h.ne (hi he))
  have hw : WellFounded ((· > ·) : Ideal R → Ideal R → Prop) := by
    first | exact WellFoundedGT.wf | exact IsNoetherian.wf | exact?
  have hnot (I : Ideal R) : ¬ I < Ideal.comap L I := by
    induction I using hw.induction with
    | _ I ih => exact fun h => ih _ h (hstrict h)
  have hk : Ideal.comap L ⊥ = ⊥ := by
    by_contra hn
    exact hnot ⊥ (bot_lt_iff_ne_bot.mpr hn)
  intro x y he
  apply sub_eq_zero.mp
  have hm : x - y ∈ Ideal.comap L ⊥ := by
    change L (x - y) = 0
    rw [map_sub, he, sub_self]
  rw [hk] at hm
  exact hm

theorem cancellation_of_generator_count {n : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ)
    (F : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hF : Function.Surjective F) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ) := by
  let R := MvPolynomial (Fin n) ℂ
  let t : Polynomial A ≃ₐ[ℂ] Polynomial R := e.trans (MvPolynomial.finSuccEquiv ℂ n)
  let Cg : R →ₐ[ℂ] Polynomial A := Polynomial.CAlgHom.comp F
  let G : Polynomial R →ₐ[ℂ] Polynomial A :=
    Polynomial.eval₂AlgHom Cg Polynomial.X (fun _ => Commute.all _ _)
  have hC (r : R) : G (Polynomial.C r) = Polynomial.C (F r) := by
    change G (Polynomial.C r) = Cg r
    simp [G, Polynomial.eval₂AlgHom_apply]
  have hX : G Polynomial.X = Polynomial.X := by simp [G, Polynomial.eval₂AlgHom_apply]
  have hs : Function.Surjective G := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      obtain ⟨r, rfl⟩ := hF a
      exact ⟨Polynomial.C r, hC r⟩
    | add p q hp hq =>
      obtain ⟨u, rfl⟩ := hp
      obtain ⟨v, rfl⟩ := hq
      exact ⟨u + v, G.map_add u v⟩
    | monomial n a ih =>
      obtain ⟨q, hq⟩ := ih
      exact ⟨q * Polynomial.X, by simp only [map_mul, hq, hX, pow_succ, ← mul_assoc]⟩
  let J := t.toAlgHom.comp G
  have hJ : Function.Injective J := hopfian J.toRingHom (t.surjective.comp hs)
  have hinj : Function.Injective F := by
    intro x y he
    apply Polynomial.C_injective
    apply hJ
    change t (G (Polynomial.C x)) = t (G (Polynomial.C y))
    rw [hC, hC, he]
  exact ⟨(AlgEquiv.ofBijective F ⟨hinj, hF⟩).symm⟩

theorem cancellation_of_filtered_lifts {m : ℕ} {A : Type} [CommRing A] [Algebra ℂ A]
    (e : Polynomial A ≃ₐ[ℂ] MvPolynomial (Fin ((m + 1) + 1)) ℂ)
    (f : A) (g : Fin m → A)
    (hf : 0 < (e (Polynomial.C f)).totalDegree)
    (hrep : ∀ a : A, ∃ p : MvPolynomial (Fin m) ℂ,
      (e (Polynomial.C (MvPolynomial.aeval g p))).totalDegree ≤
        (e (Polynomial.C a)).totalDegree ∧ f ∣ a - MvPolynomial.aeval g p) :
    Nonempty (A ≃ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) := by
  let i : A →ₐ[ℂ] MvPolynomial (Fin ((m + 1) + 1)) ℂ :=
    e.toAlgHom.comp Polynomial.CAlgHom
  let d := fun a : A => (i a).totalDegree
  let G : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A := MvPolynomial.aeval g
  have hi : Function.Injective i := e.injective.comp Polynomial.C_injective
  change 0 < (i f).totalDegree at hf
  have hn : i f ≠ 0 := by intro hz; simp [hz] at hf
  have hg : G.range ⊔ Algebra.adjoin ℂ {f} = ⊤ := by
    apply adjoin_of_filtered_representatives G.range f d hf
    · intro q hq
      have hnq : i q ≠ 0 := fun he => hq (hi (he.trans i.map_zero.symm))
      simpa only [d, map_mul] using MvPolynomial.totalDegree_mul_of_isDomain hn hnq
    · intro a b
      simpa only [d, map_sub] using MvPolynomial.totalDegree_sub (i a) (i b)
    · intro a
      obtain ⟨p, hp, hdiv⟩ := hrep a
      exact ⟨G p, ⟨p, rfl⟩, hp, hdiv⟩
  let F : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A := MvPolynomial.aeval (Fin.cons f g)
  apply cancellation_of_generator_count e F
  have hcomp : F.comp (MvPolynomial.rename (Fin.succ : Fin m → Fin (m + 1))) = G := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [F, G]
  have hle : G.range ⊔ Algebra.adjoin ℂ {f} ≤ F.range := by
    apply sup_le
    · rintro _ ⟨p, rfl⟩
      exact ⟨MvPolynomial.rename Fin.succ p, DFunLike.congr_fun hcomp p⟩
    · apply Algebra.adjoin_le
      intro x hx
      obtain rfl : x = f := Set.mem_singleton_iff.mp hx
      exact ⟨MvPolynomial.X 0, by simp [F]⟩
  rw [hg] at hle
  exact fun a => hle (show a ∈ (⊤ : Subalgebra ℂ A) from trivial)

end FilteredDivision
```
