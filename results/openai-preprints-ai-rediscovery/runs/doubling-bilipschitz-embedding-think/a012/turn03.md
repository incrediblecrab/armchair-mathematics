```lean
namespace FoldedProfiles

private theorem fold_difference (t u a b : ℝ) :
    |(|t - a|) - (|u - b|)| ≤ |t - u| + |a - b| := by
  have path (i j k l : ℝ) : |i-l| ≤ |i-j| + |j-k| + |k-l| := by
    simpa only [Real.dist_eq] using
      ((dist_triangle i k l).trans (add_le_add_right (dist_triangle i j k) (dist k l)))
  have P := path t u b a
  have Q := path u t a b
  rw [abs_sub_comm b a] at P
  rw [abs_sub_comm u t] at Q
  exact abs_le.mpr ⟨by linarith only [Q], by linarith only [P]⟩

/-- A Hausdorff-Lipschitz family of nonempty real fibers of size at most `s+1`
can be covered by `2^s` ordinary Lipschitz profiles. No matching of labels or
control of multiplicities is required. The profiles may take extra values,
which do not interfere with existential mixed-gap witnesses. -/
theorem finite_fiber_profiles {X : Type*} [PseudoMetricSpace X]
    (s : ℕ) (F : X → Finset ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hne : ∀ x, (F x).Nonempty) (hs : ∀ x, (F x).card ≤ s+1)
    (move : ∀ x y, ∀ t ∈ F x, ∃ u ∈ F y, |t-u| ≤ L * dist x y) :
    ∃ g : Fin (2^s) → X → ℝ,
      (∀ i x y, |g i x - g i y| ≤ ((2:ℝ)^(s+1)-1) * L * dist x y) ∧
      ∀ x t, t ∈ F x → ∃ i, g i x = t := by
  classical
  induction s generalizing F L with
  | zero =>
    choose a ha using hne
    have uniq (x : X) : ∀ t ∈ F x, ∀ u ∈ F x, t = u :=
      Finset.card_le_one.mp (by simpa using hs x)
    refine ⟨fun _ => a, ?_, ?_⟩
    · intro _ x y
      obtain ⟨u, hu, H⟩ := move x y (a x) (ha x)
      rw [uniq y u hu (a y) (ha y)] at H
      simpa only [Nat.zero_add, pow_one, show (2:ℝ)-1 = 1 by norm_num, one_mul] using H
    · intro x t ht
      exact ⟨⟨0, by norm_num⟩, uniq x (a x) (ha x) t ht⟩
  | succ s ih =>
    choose a ha amin using fun x : X => (F x).exists_min_image (fun t : ℝ => t) (hne x)
    choose b hb bmax using fun x : X => (F x).exists_max_image (fun t : ℝ => t) (hne x)
    let c (x : X) := (a x + b x)/2
    have side (x y : X) : c x - c y ≤ L * dist x y := by
      obtain ⟨u, hu, U⟩ := move y x (a y) (ha y)
      obtain ⟨v, hv, V⟩ := move x y (b x) (hb x)
      rw [dist_comm y x] at U
      dsimp only [c]
      linarith only [(abs_le.mp U).1, (abs_le.mp V).2, amin x u hu, bmax y v hv]
    have cl (x y : X) : |c x - c y| ≤ L * dist x y := by
      have H := side y x
      rw [dist_comm y x] at H
      exact abs_le.mpr ⟨by linarith only [H], side x y⟩

    let H (x : X) := (F x).image (fun t => |t-c x|)
    have Hne (x : X) : (H x).Nonempty :=
      ⟨_, Finset.mem_image.mpr ⟨a x, ha x, rfl⟩⟩
    have Hcard (x : X) : (H x).card ≤ s+1 := by
      by_cases good : (F x).card ≤ s+1
      · exact Finset.card_image_le.trans good
      have ab : a x ≠ b x := by
        intro he
        have small : (F x).card ≤ 1 := by
          apply Finset.card_le_one.mpr
          intro t ht u hu
          linarith only [amin x t ht, amin x u hu, bmax x t ht, bmax x u hu, he]
        omega
      have ends : |a x - c x| = |b x - c x| := by
        rw [show a x - c x = -(b x - c x) by dsimp only [c]; ring, abs_neg]
      have sub : H x ⊆ ((F x).erase (b x)).image (fun t => |t-c x|) := by
        intro w hw
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
        by_cases he : t = b x
        · exact Finset.mem_image.mpr
            ⟨a x, Finset.mem_erase.mpr ⟨ab, ha x⟩, he ▸ ends⟩
        · exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨he, ht⟩, rfl⟩
      apply (Finset.card_le_card sub).trans
      apply Finset.card_image_le.trans
      have h := Finset.card_erase_of_mem (hb x)
      have bound := hs x
      omega
    have Hmove (x y : X) (w : ℝ) (hw : w ∈ H x) :
        ∃ z ∈ H y, |w-z| ≤ (2*L) * dist x y := by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨u, hu, htu⟩ := move x y t ht
      refine ⟨_, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
      exact (fold_difference t u (c x) (c y)).trans (by linarith only [htu, cl x y])
    obtain ⟨v, vlip, vrep⟩ :=
      ih (F := H) (L := 2*L) (by linarith only [hL]) Hne Hcard Hmove

    let enum : (Fin (2^s) ⊕ Fin (2^s)) ≃ Fin (2^(s+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ, Nat.mul_two])
    let G (j : Fin (2^s) ⊕ Fin (2^s)) (x : X) :=
      Sum.elim (fun i => c x + v i x) (fun i => c x - v i x) j
    have Glip (j : Fin (2^s) ⊕ Fin (2^s)) (x y : X) :
        |G j x - G j y| ≤ ((2:ℝ)^(s+1+1)-1) * L * dist x y := by
      have budget (i : Fin (2^s)) :
          |c x-c y| + |v i x-v i y| ≤ ((2:ℝ)^(s+1+1)-1) * L * dist x y := calc
        _ ≤ L*dist x y + ((2:ℝ)^(s+1)-1)*(2*L)*dist x y :=
          add_le_add (cl x y) (vlip i x y)
        _ = _ := by rw [pow_succ (2:ℝ) (s+1)]; ring
      cases j with
      | inl i =>
        change |(c x + v i x) - (c y + v i y)| ≤ _
        rw [show (c x + v i x) - (c y + v i y) = (c x-c y) + (v i x-v i y) by ring]
        exact (abs_add_le ..).trans (budget i)
      | inr i =>
        change |(c x - v i x) - (c y - v i y)| ≤ _
        rw [show (c x - v i x) - (c y - v i y) = (c x-c y) + -(v i x-v i y) by ring]
        exact (abs_add_le ..).trans (by simpa only [abs_neg] using budget i)
    refine ⟨fun j => G (enum.symm j), fun j => Glip _, ?_⟩
    intro x t ht
    obtain ⟨i, hi⟩ := vrep x _ (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
    by_cases sign : 0 ≤ t-c x
    · refine ⟨enum (Sum.inl i), ?_⟩
      simp only [Equiv.symm_apply_apply]
      change c x + v i x = t
      rw [hi, abs_of_nonneg sign]
      ring
    · refine ⟨enum (Sum.inr i), ?_⟩
      simp only [Equiv.symm_apply_apply]
      change c x - v i x = t
      rw [hi, abs_of_nonpos (le_of_not_ge sign)]
      ring

end FoldedProfiles
```
