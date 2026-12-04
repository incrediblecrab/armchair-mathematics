```lean
namespace FaceCharge

open scoped Classical BigOperators

variable {I : Type} [Fintype I]

noncomputable def boundaryDirs (A : Finset (I → Bool)) (a : I → Bool) : Finset I :=
  Finset.univ.filter fun i => flip a {i} ∉ A

private noncomputable def diff (x a : I → Bool) : Finset I :=
  Finset.univ.filter fun i => x i ≠ a i

private theorem neg_of_different {a b : Bool} (h : b ≠ a) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- A nearest point can encode its entire fiber using subsets of its exit directions.
The bound retains the individual exit counts instead of taking their maximum. -/
theorem cube_le_sum_exit_pow (A : Finset (I → Bool)) (hA : A.Nonempty) :
    (Finset.univ : Finset (I → Bool)).card ≤
      ∑ a ∈ A, 2 ^ (boundaryDirs A a).card := by
  classical
  let V (a : I → Bool) := (boundaryDirs A a).powerset.image (flip a)
  have covers : (Finset.univ : Finset (I → Bool)) ⊆ A.biUnion V := by
    intro x _
    obtain ⟨a, ha, hm⟩ := Finset.exists_min_image A (fun b => (diff x b).card) hA
    have sub : diff x a ⊆ boundaryDirs A a := by
      intro i hi
      have hn : x i ≠ a i := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hin
      have hd : diff x (flip a {i}) = (diff x a).erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [diff, flip, neg_of_different hn]
        · simp [diff, flip, hj]
      have hle := hm _ hin
      change (diff x a).card ≤ (diff x (flip a {i})).card at hle
      rw [hd] at hle
      have hcard := Finset.card_erase_add_one hi
      omega
    have recover : flip a (diff x a) = x := by
      funext i
      by_cases h : x i = a i
      · simp [flip, diff, h]
      · simp [flip, diff, h, neg_of_different h]
    exact Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image.mpr
      ⟨diff x a, Finset.mem_powerset.mpr sub, recover⟩⟩
  calc
    _ ≤ (A.biUnion V).card := Finset.card_le_card covers
    _ ≤ ∑ a ∈ A, (V a).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro a _
      calc
        (V a).card ≤ (boundaryDirs A a).powerset.card := Finset.card_image_le
        _ = _ := Finset.card_powerset _

def Certificate (f : (I → Bool) → Bool) (x : I → Bool) (S : Finset I) : Prop :=
  ∀ y : I → Bool, (∀ i ∈ S, y i = x i) → f y = f x

noncomputable def dirs (f : (I → Bool) → Bool) (z : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip z {i}) ≠ f z

noncomputable def load (f : (I → Bool) → Bool) (S : Finset I) (z : I → Bool) : ℕ :=
  ∑ j ∈ S, if f (flip z {j}) ≠ f z then
    2 ^ ((dirs f (flip z {j})) \ S).card else 0

/-- On every inclusion-minimal certificate face there is a *single* point paying
for all fixed coordinates. A sensitive neighbor pays exponentially only in its
sensitive directions **outside** the certificate. -/
theorem minimal_certificate_face_charge (f : (I → Bool) → Bool) (x : I → Bool)
    (S : Finset I) (hc : Certificate f x S)
    (hm : ∀ j ∈ S, ¬ Certificate f x (S.erase j)) :
    ∃ z : I → Bool, (∀ i ∈ S, z i = x i) ∧ S.card ≤ load f S z := by
  classical
  let C : Finset (I → Bool) := Finset.univ
  let pin (y : I → Bool) : I → Bool := fun i => if i ∈ S then x i else y i
  let endp (j : I) (y : I → Bool) := flip (pin y) {j}
  let A (j : I) := C.filter fun y => f (endp j y) ≠ f x
  let cost (j : I) (y : I → Bool) := 2 ^ ((dirs f (endp j y)) \ S).card
  have fixed (y : I → Bool) : ∀ i ∈ S, pin y i = x i := by
    intro i hi
    simp [pin, hi]
  have hface (y : I → Bool) : f (pin y) = f x := hc _ (fixed y)
  have nonempty (j : I) (hj : j ∈ S) : (A j).Nonempty := by
    by_contra hn
    apply hm j hj
    intro y hy
    by_cases h : y j = x j
    · apply hc
      intro i hi
      by_cases hij : i = j
      · simpa only [hij] using h
      · exact hy i (Finset.mem_erase.mpr ⟨hij, hi⟩)
    · have he : endp j y = y := by
        funext i
        by_cases hij : i = j
        · subst i
          simp [endp, pin, flip, hj, neg_of_different h]
        · by_cases hi : i ∈ S
          · have hh := hy i (Finset.mem_erase.mpr ⟨hij, hi⟩)
            simp [endp, pin, flip, hij, hi, hh]
          · simp [endp, pin, flip, hij, hi]
      by_contra hf
      exact hn ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [he] using hf⟩⟩
  have sub (j : I) (hj : j ∈ S) (y : I → Bool) (hy : y ∈ A j) :
      boundaryDirs (A j) y ⊆ dirs f (endp j y) \ S := by
    intro i hi
    have hout : flip y {i} ∉ A j := (Finset.mem_filter.mp hi).2
    have hbad : f (endp j y) ≠ f x := (Finset.mem_filter.mp hy).2
    have hgood : f (endp j (flip y {i})) = f x := by
      by_contra h
      exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hfree : i ∉ S := by
      intro his
      have same : pin (flip y {i}) = pin y := by
        funext l
        by_cases hl : l = i
        · subst l
          simp [pin, his]
        · simp [pin, flip, hl]
      apply hbad
      simpa only [endp, same] using hgood
    have hij : i ≠ j := fun he => hfree (he ▸ hj)
    have commute : flip (endp j y) {i} = endp j (flip y {i}) := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [endp, flip, pin, hfree, hij]
      · simp [endp, flip, pin, hl]
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hfree⟩
    rw [commute, hgood]
    exact hbad.symm
  have col (j : I) (hj : j ∈ S) :
      C.card ≤ ∑ y ∈ A j, cost j y := by
    apply (cube_le_sum_exit_pow (A j) (nonempty j hj)).trans
    apply Finset.sum_le_sum
    intro y hy
    exact Nat.pow_le_pow_right (by decide) (Finset.card_le_card (sub j hj y hy))
  have Cne : C.Nonempty := ⟨x, Finset.mem_univ _⟩
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image C (fun y => load f S (pin y)) Cne
  refine ⟨pin y, fixed y, ?_⟩
  have total : C.card * S.card ≤ C.card * load f S (pin y) := calc
    C.card * S.card = ∑ _j ∈ S, C.card := by simp [Nat.mul_comm]
    _ ≤ ∑ j ∈ S, ∑ z ∈ A j, cost j z := Finset.sum_le_sum col
    _ = ∑ z ∈ C, load f S (pin z) := by
      simp only [A, Finset.sum_filter, load, hface, cost, endp]
      rw [Finset.sum_comm]
    _ ≤ ∑ _z ∈ C, load f S (pin y) := Finset.sum_le_sum hmax
    _ = _ := by simp
  by_contra! h
  exact (not_lt_of_ge total) (Nat.mul_lt_mul_of_pos_left h (Finset.card_pos.mpr Cne))

theorem certificate_of_side_bounds (f : (I → Bool) → Bool) (x : I → Bool)
    (k t : ℕ)
    (hsame : ∀ z, f z = f x → sensitivityAt f z ≤ k)
    (hopp : ∀ z, f z ≠ f x → sensitivityAt f z ≤ t + 1) :
    ∃ S : Finset I, Certificate f x S ∧ S.card ≤ k * 2 ^ t := by
  classical
  let G := Finset.univ.filter (Certificate f x)
  have hall : Certificate f x Finset.univ := by
    intro y hy
    exact congrArg f (funext fun i => hy i (Finset.mem_univ _))
  have hG : G.Nonempty := ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image G Finset.card hG
  have hc : Certificate f x S := (Finset.mem_filter.mp hS).2
  have hm (j : I) (hj : j ∈ S) : ¬ Certificate f x (S.erase j) := by
    intro h
    have hle := hmin (S.erase j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hd := Finset.card_erase_add_one hj
    omega
  obtain ⟨z, hz, hload⟩ := minimal_certificate_face_charge f x S hc hm
  have hcolor := hc z hz
  let T := S.filter fun j => f (flip z {j}) ≠ f z
  have hT : T ⊆ dirs f z := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  have hnum : T.card ≤ k := (Finset.card_le_card hT).trans (hsame z hcolor)
  refine ⟨S, hc, hload.trans ?_⟩
  unfold load
  rw [← Finset.sum_filter]
  change (∑ j ∈ T, 2 ^ ((dirs f (flip z {j})) \ S).card) ≤ k * 2 ^ t
  calc
    _ ≤ ∑ _j ∈ T, 2 ^ t := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hjS, hdiff⟩ := Finset.mem_filter.mp hj
      let D := dirs f (flip z {j})
      have hd : D.card ≤ t + 1 := hopp _ (by simpa only [← hcolor] using hdiff)
      have back : flip (flip z {j}) {j} = z := by
        funext i
        by_cases h : i = j <;> simp [flip, h]
      have hjD : j ∈ D := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [back]; exact hdiff.symm⟩
      have inc : D \ S ⊆ D.erase j := by
        intro i hi
        obtain ⟨hiD, hiS⟩ := Finset.mem_sdiff.mp hi
        exact Finset.mem_erase.mpr ⟨fun h => hiS (h ▸ hjS), hiD⟩
      have hle := Finset.card_le_card inc
      have he := Finset.card_erase_add_one hjD
      apply Nat.pow_le_pow_right (by decide)
      change (D \ S).card ≤ t
      omega
    _ = T.card * 2 ^ t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hnum

end FaceCharge
```
