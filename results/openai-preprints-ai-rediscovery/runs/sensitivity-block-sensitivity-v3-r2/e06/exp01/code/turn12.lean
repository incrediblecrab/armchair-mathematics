import Mathlib

open scoped Classical

namespace Problem

noncomputable def flip {I : Type} (x : I → Bool) (B : Finset I) : I → Bool :=
  fun i => if i ∈ B then !(x i) else x i

noncomputable def sensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  (Finset.univ.filter fun i => f (flip x {i}) ≠ f x).card

noncomputable def sensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (sensitivityAt f)

noncomputable def blockSensitivityAt {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) : ℕ :=
  Finset.univ.sup fun blocks : Finset (Finset I) =>
    if (∀ A ∈ blocks, ∀ B ∈ blocks, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ blocks, B.Nonempty ∧ f (flip x B) ≠ f x)
    then blocks.card else 0

noncomputable def blockSensitivity {I : Type} [Fintype I] (f : (I → Bool) → Bool) : ℕ :=
  Finset.univ.sup (blockSensitivityAt f)

def P : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ f : (Fin n → Bool) → Bool,
    (blockSensitivity f : ℝ) ≤ C * (sensitivity f : ℝ) ^ 2


-- from e01/library/l00
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

namespace FCMin

noncomputable section

variable {I : Type}

def delta (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) : Bool :=
  f (flip x B) != f x

def Active (f : (I → Bool) → Bool) (i : I) : Prop :=
  ∃ x, f (flip x {i}) ≠ f x

theorem twice (B : Finset I) (x : I → Bool) : flip (flip x B) B = x := by
  classical
  funext i
  by_cases hi : i ∈ B <;> simp [flip, hi]

theorem commute (A B : Finset I) (x : I → Bool) :
    flip (flip x A) B = flip (flip x B) A := by
  classical
  funext i
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [flip, ha, hb]

@[simp] theorem delta_true (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f x = true ↔ f (flip x B) ≠ f x := by simp [delta]

@[simp] theorem delta_own (B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta B f (flip x B) = delta B f x := by
  unfold delta
  rw [twice]
  cases f x <;> cases f (flip x B) <;> rfl

theorem delta_comm (A B : Finset I) (f : (I → Bool) → Bool) (x : I → Bool) :
    delta A (delta B f) x = delta B (delta A f) x := by
  unfold delta
  rw [commute A B x]
  cases f x <;> cases f (flip x A) <;> cases f (flip x B) <;>
    cases f (flip (flip x B) A) <;> rfl

def shiftEquiv (B : Finset I) : (I → Bool) ≃ (I → Bool) where
  toFun x := flip x B
  invFun x := flip x B
  left_inv := twice B
  right_inv := twice B

variable [Fintype I]

def star (f : (I → Bool) → Bool) (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

def nbr (f : (I → Bool) → Bool) (i : I) : Finset I :=
  Finset.univ.filter fun j => Active (delta {i} f) j

@[simp] theorem mem_star (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    i ∈ star f x ↔ delta {i} f x = true := by classical simp [star]

def mass (f : (I → Bool) → Bool) : ℕ := ∑ x, (f x).toNat

theorem sum_shift (B : Finset I) (u : (I → Bool) → ℕ) :
    (∑ x, u (flip x B)) = ∑ x, u x :=
  (shiftEquiv B).sum_comp u

private def both (g : (I → Bool) → Bool) (j : I) (x : I → Bool) : ℕ :=
  (delta {j} g x).toNat * (g x).toNat

private theorem split_mass (g : (I → Bool) → Bool) (j : I) :
    mass (delta {j} g) = 2 * ∑ x, both g j x := by
  classical
  have he (x : I → Bool) :
      (delta {j} g x).toNat = both g j x + both g j (flip x {j}) := by
    simp only [both, delta, twice]
    cases g x <;> cases g (flip x {j}) <;> rfl
  change (∑ x, (delta {j} g x).toNat) = _
  simp only [he, Finset.sum_add_distrib, sum_shift]
  omega

private theorem sum_bits {J : Type} (S : Finset J) (b : J → Bool) :
    (∑ j ∈ S, (b j).toNat) = (S.filter fun j => b j = true).card := by
  classical
  have he (j : J) : (b j).toNat = if b j = true then 1 else 0 := by
    cases b j <;> rfl
  simp [he, Finset.sum_boole]

private theorem mixed_at_crossing (f : (I → Bool) → Bool) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4) (x : I → Bool) :
    (∑ j ∈ nbr f i, both (delta {i} f) j x) ≤ 6 * (delta {i} f x).toNat := by
  classical
  cases hx : delta {i} f x with
  | false => simp [both, hx]
  | true =>
    let y := flip x {i}
    let C := (nbr f i).filter fun j => delta {j} (delta {i} f) x = true
    have hix : i ∈ star f x := (mem_star _ _ _).mpr hx
    have hiy : i ∈ star f y := by simpa [y] using hix
    have hsub : C ⊆ (star f x).erase i ∪ (star f y).erase i := by
      intro j hj
      have hm := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := by
        intro he
        subst j
        simp at hm
      rw [delta_comm] at hm
      have hn : delta {j} f y ≠ delta {j} f x := (delta_true _ _ _).mp hm
      by_cases hh : delta {j} f x = true
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hji, (mem_star _ _ _).mpr hh⟩)
      · have hy : delta {j} f y = true := by
          cases ha : delta {j} f x <;> cases hb : delta {j} f y <;> simp_all
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hji, (mem_star _ _ _).mpr hy⟩)
    have h₁ := Finset.card_le_card hsub
    have h₂ := Finset.card_union_le ((star f x).erase i) ((star f y).erase i)
    have h₃ := Finset.card_erase_of_mem hix
    have h₄ := Finset.card_erase_of_mem hiy
    have h₅ : (star f x).card ≤ 4 := hcap x
    have h₆ : (star f y).card ≤ 4 := hcap y
    have hc : C.card ≤ 6 := by omega
    simpa only [both, hx, Bool.toNat_true, Nat.mul_one, sum_bits] using hc

theorem weighted_degree_bound (f : (I → Bool) → Bool) (i : I)
    (hcap : ∀ x, sensitivityAt f x ≤ 4)
    (hw : ∀ j ∈ nbr f i, Fintype.card (I → Bool) ≤ 4 * mass (delta {j} (delta {i} f))) :
    (nbr f i).card * Fintype.card (I → Bool) ≤ 48 * mass (delta {i} f) := by
  classical
  let g := delta {i} f
  have hj (j : I) (h : j ∈ nbr f i) :
      Fintype.card (I → Bool) ≤ 8 * ∑ x, both g j x := by
    have ht := hw j h
    rw [split_mass] at ht
    change Fintype.card (I → Bool) ≤ 4 * (2 * ∑ x, both g j x) at ht
    omega
  have hs : (∑ j ∈ nbr f i, ∑ x, both g j x) ≤ 6 * mass g := by
    rw [Finset.sum_comm, mass, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mixed_at_crossing f i hcap x
  calc
    _ = ∑ _j ∈ nbr f i, Fintype.card (I → Bool) := by simp
    _ ≤ ∑ j ∈ nbr f i, 8 * ∑ x, both g j x := Finset.sum_le_sum hj
    _ = 8 * ∑ j ∈ nbr f i, ∑ x, both g j x := (Finset.mul_sum ..).symm
    _ ≤ 8 * (6 * mass g) := Nat.mul_le_mul_left _ hs
    _ = _ := by change 8 * (6 * mass g) = 48 * mass g; omega

end
end FCMin

namespace FCProfile

variable {I : Type} [Fintype I] [DecidableEq I]

def near (N : I → Finset I) (Q : Finset I) : Finset I :=
  Q ∪ Q.biUnion (fun i => N i \ Q)

/-- Scale all excesses by the cube size M, so the profile arithmetic is integral. -/
theorem quartet_load (N : I → Finset I) (M : ℕ) (e : I → ℕ) (Q : Finset I)
    (hc : Q.card = 4) (hcl : ∀ i ∈ Q, Q.erase i ⊆ N i)
    (hd : ∀ i, (N i).card * M ≤ 6 * M + 6 * e i)
    (hr : (near N Q)ᶜ.card * M ≤ 2 * ∑ i ∈ Q, e i) :
    Fintype.card I * M ≤ 16 * M + 8 * ∑ i ∈ Q, e i := by
  classical
  let W (i : I) := N i \ Q
  have hl (i : I) (hi : i ∈ Q) :
      (W i).card * M + 3 * M ≤ 6 * M + 6 * e i := by
    have hsub : W i ∪ Q.erase i ⊆ N i :=
      Finset.union_subset (fun _ h => (Finset.mem_sdiff.mp h).1) (hcl i hi)
    have hdis : Disjoint (W i) (Q.erase i) := Finset.disjoint_left.mpr
      (fun _ h₁ h₂ => (Finset.mem_sdiff.mp h₁).2 (Finset.mem_erase.mp h₂).2)
    have ha := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdis, Finset.card_erase_of_mem hi, hc] at ha
    have hb : ((W i).card + 3) * M ≤ (N i).card * M := Nat.mul_le_mul_right M ha
    rw [Nat.add_mul] at hb
    exact hb.trans (hd i)
  have hs := Finset.sum_le_sum hl
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, hc] at hs
  have hu := Finset.card_union_le Q (Q.biUnion W)
  have hb : (Q.biUnion W).card ≤ ∑ i ∈ Q, (W i).card := Finset.card_biUnion_le
  have hnear : (near N Q).card ≤ 4 + ∑ i ∈ Q, (W i).card := by
    change (Q ∪ Q.biUnion W).card ≤ _
    rw [hc] at hu
    omega
  have hn := Nat.mul_le_mul_right M hnear
  rw [Nat.add_mul] at hn
  have he : (near N Q).card + (near N Q)ᶜ.card = Fintype.card I := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ (near N Q)
    omega
  have he' := congrArg (fun a : ℕ => a * M) he
  change ((near N Q).card + (near N Q)ᶜ.card) * M = Fintype.card I * M at he'
  rw [Nat.add_mul] at he'
  omega

/-- K indexes the quartets with nonzero fourth mixed derivative. A coordinate
missed by all quartets has a derivative of degree at most two, hence excess ≥ M.
The remaining analytic input is the remote bound hr for each individual quartet. -/
theorem quartic_profile_obstruction (N : I → Finset I) (K : Finset (Finset I))
    (M : ℕ) (hM : 0 < M) (e : I → ℕ)
    (htotal : (∑ i, e i) + Fintype.card I * M ≤ 32 * M)
    (hd : ∀ i, (N i).card * M ≤ 6 * M + 6 * e i)
    (hc : ∀ Q ∈ K, Q.card = 4)
    (hcl : ∀ Q ∈ K, ∀ i ∈ Q, Q.erase i ⊆ N i)
    (hr : ∀ Q ∈ K, (near N Q)ᶜ.card * M ≤ 2 * ∑ i ∈ Q, e i)
    (hlow : ∀ i, (∀ Q ∈ K, i ∉ Q) → M ≤ e i) :
    Fintype.card I ≤ 29 := by
  classical
  by_contra! hn
  have h30 : 30 ≤ Fintype.card I := by omega
  have h30M := Nat.mul_le_mul_right M h30
  have ht : (∑ i, e i) ≤ 2 * M := by omega
  have hq (Q : Finset I) (hQ : Q ∈ K) : 14 * M ≤ 8 * ∑ i ∈ Q, e i := by
    have := quartet_load N M e Q (hc Q hQ) (hcl Q hQ) hd (hr Q hQ)
    omega
  have hsmall (Q : Finset I) (hQ : Q ∈ K) (j : I) (hj : j ∉ Q) : 4 * e j ≤ M := by
    have ha : e j + (∑ i ∈ Q, e i) ≤ ∑ i, e i := by
      rw [← Finset.sum_insert hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    have := hq Q hQ
    omega
  by_cases hK : K.Nonempty
  · obtain ⟨Q₀, h₀⟩ := hK
    have hAll (t : I) : ∃ Q ∈ K, t ∈ Q := by
      by_contra! hmiss
      have := hlow t hmiss
      have := hsmall Q₀ h₀ t (hmiss Q₀ h₀)
      omega
    obtain ⟨j, hj⟩ : ∃ j : I, M < 4 * e j := by
      by_contra! h
      have hh := Finset.sum_le_sum (s := Q₀) (fun j _ => h j)
      simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hc Q₀ h₀] at hh
      have := hq Q₀ h₀
      omega
    have hdom : Finset.univ.erase j ⊆ N j := by
      intro t htj
      obtain ⟨Q, hQ, hQt⟩ := hAll t
      have hjQ : j ∈ Q := by
        by_contra hnot
        exact (not_lt_of_ge (hsmall Q hQ j hnot)) hj
      exact hcl Q hQ j hjQ (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp htj).1, hQt⟩)
    have hcard := Finset.card_le_card hdom
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
    have h29 : 29 ≤ (N j).card := by omega
    have := Nat.mul_le_mul_right M h29
    have he : e j ≤ ∑ i, e i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) (Finset.mem_univ j)
    have := hd j
    omega
  · have hall (i : I) : M ≤ e i := hlow i fun Q hQ => (hK ⟨Q, hQ⟩).elim
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hall i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
    omega

end FCProfile



end Problem
