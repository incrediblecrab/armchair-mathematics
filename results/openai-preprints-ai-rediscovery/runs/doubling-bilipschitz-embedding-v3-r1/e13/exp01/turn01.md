```lean
namespace BoxFaceSlice

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Pins (n : ℕ) := Finset (Fin n) × Finset (Fin n)

variable {n : ℕ}

def InBox (w x : Vec n) : Prop :=
  ∀ i, 0 ≤ x i ∧ x i ≤ w i

-- A pair of pin sets prescribes the coordinates fixed at 0 and at wᵢ.
-- No closure or doubling assumption is made on the family of pin sets.
def carrier (w : Vec n) (C : Set (Pins n)) : Set (Vec n) :=
  {x | InBox w x ∧ ∃ p ∈ C,
    (∀ i ∈ p.1, x i = 0) ∧ (∀ i ∈ p.2, x i = w i)}

noncomputable def live (w x : Vec n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i => x i ≠ 0 ∧ x i ≠ w i)

@[simp] theorem mem_live {w x : Vec n} {i : Fin n} :
    i ∈ live w x ↔ x i ≠ 0 ∧ x i ≠ w i := by
  classical
  simp [live]

theorem endpoint {w x : Vec n} {i : Fin n} (hi : i ∉ live w x) :
    x i = 0 ∨ x i = w i := by
  by_cases h : x i = 0
  · exact Or.inl h
  · right
    by_contra h'
    exact hi (mem_live.mpr ⟨h, h'⟩)

def skel (w : Vec n) (C : Set (Pins n)) (j : ℕ) : Set (Vec n) :=
  {x | x ∈ carrier w C ∧ (live w x).card ≤ j}

def chordSq (x y : Vec n) : ℝ :=
  ∑ i, (x i - y i)^2

theorem chordSq_euclidean (x y : EuclideanSpace ℝ (Fin n)) :
    chordSq (fun i => x i) (fun i => y i) = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Real.dist_eq, sq_abs]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

theorem change_in_face {w x y : Vec n} {C : Set (Pins n)}
    (hx : x ∈ carrier w C) (hy : InBox w y)
    (agree : ∀ i, i ∉ live w x → y i = x i) : y ∈ carrier w C := by
  obtain ⟨_, p, hp, h0, h1⟩ := hx
  refine ⟨hy, p, hp, ?_, ?_⟩
  · intro i hi
    have h := h0 i hi
    exact (agree i (fun ha => (mem_live.mp ha).1 h)).trans h
  · intro i hi
    have h := h1 i hi
    exact (agree i (fun ha => (mem_live.mp ha).2 h)).trans h

theorem pin_lower {w x : Vec n} {C : Set (Pins n)} {j : ℕ} {i : Fin n}
    (hx : x ∈ skel w C (j+1)) (hi : i ∈ live w x)
    {t : ℝ} (ht : t = 0 ∨ t = w i) (htbox : 0 ≤ t ∧ t ≤ w i) :
    Function.update x i t ∈ skel w C j := by
  classical
  have hbox : InBox w (Function.update x i t) := by
    intro k
    by_cases hk : k = i
    · subst k
      simpa only [Function.update_self] using htbox
    · simpa only [Function.update_of_ne hk] using hx.1.1 k
  refine ⟨change_in_face hx.1 hbox ?_, ?_⟩
  · intro k hk
    by_cases he : k = i
    · subst k
      exact (hk hi).elim
    · exact Function.update_of_ne he _ _
  · have hs : live w (Function.update x i t) ⊆ (live w x).erase i := by
      intro k hk
      have ha := mem_live.mp hk
      by_cases he : k = i
      · subst k
        simp only [Function.update_self] at ha
        exact (ht.elim ha.1 ha.2).elim
      · apply Finset.mem_erase.mpr
        exact ⟨he, mem_live.mpr (by simpa only [Function.update_of_ne he] using ha)⟩
    have hcard := Finset.card_le_card hs
    rw [Finset.card_erase_of_mem hi] at hcard
    have hdim := hx.2
    omega

theorem chordSq_pin (x : Vec n) (i : Fin n) (t : ℝ) :
    chordSq x (Function.update x i t) = (x i - t)^2 := by
  classical
  unfold chordSq
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Function.update_of_ne hki]
  · simp

theorem coord_le_chordSq (x y : Vec n) (i : Fin n) :
    (x i - y i)^2 ≤ chordSq x y := by
  exact Finset.single_le_sum (f := fun k => (x k - y k)^2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ i)

def paste (I : Finset (Fin n)) (u v : Vec n) : Vec n :=
  fun i => if i ∈ I then u i else v i

-- The two factors are the free-coordinate vector and the reset point.
theorem slice_pythagoras (I : Finset (Fin n)) (x y z : Vec n) :
    chordSq y z =
      chordSq (paste I y 0) (paste I z 0) +
      chordSq (paste I x y) (paste I x z) := by
  simp only [chordSq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ I <;> simp [paste, hi]

-- h need only be a positive lower bound on distance to the lower skeleton.
-- The conclusion holds on the entire open h-ball, not just its h/4-ball.
theorem local_parallel_slice {w x : Vec n} {C : Set (Pins n)} {j : ℕ} {h : ℝ}
    (hx : x ∈ skel w C (j+1)) (hh : 0 < h)
    (hlower : ∀ z ∈ skel w C j, h^2 ≤ chordSq x z) :
    (live w x).card = j+1 ∧
    ∀ y ∈ skel w C (j+1), chordSq x y < h^2 →
      live w y = live w x ∧
      paste (live w x) x y ∈ skel w C (j+1) ∧
      chordSq x (paste (live w x) x y) ≤ chordSq x y ∧
      ∀ i ∉ live w x,
        paste (live w x) x y i = 0 ∨ paste (live w x) x y i = w i := by
  classical
  have hfull : (live w x).card = j+1 := by
    by_cases hsmall : (live w x).card ≤ j
    · have h0 : h^2 ≤ 0 := by
        simpa [chordSq] using hlower x ⟨hx.1, hsmall⟩
      exact (not_le_of_gt (pow_pos hh 2) h0).elim
    · have hdim := hx.2
      omega
  refine ⟨hfull, ?_⟩
  intro y hy hxy
  have hsub : live w x ⊆ live w y := by
    intro i hi
    by_contra hn
    have hp := pin_lower hx hi (endpoint hn) (hy.1.1 i)
    have hd := hlower _ hp
    rw [chordSq_pin] at hd
    exact (not_le_of_gt hxy) (hd.trans (coord_le_chordSq x y i))
  have heq : live w y = live w x :=
    (Finset.eq_of_subset_of_card_le hsub (hfull ▸ hy.2)).symm
  have hb : InBox w (paste (live w x) x y) := by
    intro i
    by_cases hi : i ∈ live w x
    · simpa only [paste, if_pos hi] using hx.1.1 i
    · simpa only [paste, if_neg hi] using hy.1.1 i
  have hc : paste (live w x) x y ∈ carrier w C := by
    apply change_in_face hy.1 hb
    intro i hi
    rw [heq] at hi
    simp [paste, hi]
  have hs : live w (paste (live w x) x y) ⊆ live w x := by
    intro i hi
    by_contra hn
    have hyi : i ∈ live w y := mem_live.mpr (by
      simpa only [paste, if_neg hn] using mem_live.mp hi)
    exact hn (heq ▸ hyi)
  refine ⟨heq, ⟨hc, (Finset.card_le_card hs).trans hx.2⟩, ?_, ?_⟩
  · apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ live w x <;> simp [paste, hi, sq_nonneg]
  · intro i hi
    have hn : i ∉ live w y := by simpa only [heq] using hi
    simpa only [paste, if_neg hi] using endpoint hn

end BoxFaceSlice
```
