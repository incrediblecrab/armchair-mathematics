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
abbrev S2Star := ℕ × ℕ × ℕ × ℕ

def s2Edge (v w : ℕ) : Bool :=
  [1, 2, 4, 8, 16, 32].contains (v ^^^ w)

def s2Star (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  decide (v < 64) && s2Edge v a && s2Edge v b && s2Edge v c &&
    (a != b) && (a != c) && (b != c)

def s2Agree (f : ℕ → Bool) (p : S2Star) : Bool :=
  let (v,a,b,c) := p
  (f v == f a) || (f v == f b) || (f v == f c)

private def s2Core : List S2Star := [
  (3,2,1,7), (3,2,1,11), (3,2,1,19), (3,2,1,35),
  (6,7,14,38), (6,4,2,22), (10,11,14,42), (10,8,2,26),
  (12,13,8,4), (12,14,8,4), (12,8,4,28), (12,8,4,44),
  (14,10,6,30), (14,10,6,46), (16,18,20,48), (17,16,21,1),
  (17,19,25,49), (18,19,22,50), (18,19,26,50), (18,16,22,2),
  (20,21,28,52), (20,22,16,4), (20,22,28,52), (21,23,29,53),
  (23,19,31,7), (24,26,16,8), (25,27,29,57), (27,31,19,11),
  (28,29,24,20), (30,31,26,22), (36,37,44,52), (36,38,32,4),
  (37,39,33,45), (39,35,47,7), (45,44,47,13), (46,47,42,38),
  (48,49,32,16), (48,50,32,16), (48,52,32,16), (49,53,57,33)
]

theorem s2_noThreePairs (f : ℕ → Bool)
    (hs : ∀ p : S2Star, s2Star p = true → s2Agree f p = true)
    (hp : f 3 = true ∧ f 12 = true ∧ f 48 = true ∧
          f 1 = false ∧ f 2 = false ∧ f 4 = false ∧
          f 8 = false ∧ f 16 = false ∧ f 32 = false) : False := by
  have valid : s2Core.all s2Star = true := by decide
  have cover : s2Core.all (s2Agree f) = true := by
    exact List.all_eq_true.mpr fun p hp' => hs p (List.all_eq_true.mp valid p hp')
  clear hs valid
  simp only [s2Core, List.all_cons, List.all_nil, s2Agree] at cover
  bv_decide

open scoped BigOperators

namespace OrExact

variable {I K : Type} [Fintype I] [Fintype K]

def row (x : K × I → Bool) (a : K) : I → Bool := fun i => x (a,i)

noncomputable def anyRow (g : (I → Bool) → Bool) (x : K × I → Bool) : Bool := by
  classical
  exact decide (∃ a : K, g (row x a) = true)

theorem any_true {g : (I → Bool) → Bool} {x : K × I → Bool} :
    anyRow g x = true ↔ ∃ a : K, g (row x a) = true := by
  classical
  simp only [anyRow, decide_eq_true_eq]

private theorem only_row (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K)
    (h : ∀ b, b ≠ a → g (row x b) = false) :
    anyRow g x = g (row x a) := by
  have eqt : anyRow g x = true ↔ g (row x a) = true := by
    rw [any_true]
    constructor
    · rintro ⟨b, hb⟩
      by_cases e : b = a
      · simpa [e] using hb
      · exact False.elim (Bool.noConfusion ((h b e).symm.trans hb))
    · exact fun ha => ⟨a, ha⟩
  cases e : anyRow g x <;> cases d : g (row x a) <;> simp_all

private theorem edge_iff (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K) (i : I) :
    anyRow g (flip x {(a,i)}) ≠ anyRow g x ↔
      (∀ b, b ≠ a → g (row x b) = false) ∧
        g (flip (row x a) {i}) ≠ g (row x a) := by
  classical
  have self : row (flip x {(a,i)}) a = flip (row x a) {i} := by
    funext j
    simp [row, flip]
  have other (b : K) (hb : b ≠ a) : row (flip x {(a,i)}) b = row x b := by
    funext j
    simp [row, flip, hb]
  by_cases h : ∀ b, b ≠ a → g (row x b) = false
  · have h' : ∀ b, b ≠ a → g (row (flip x {(a,i)}) b) = false := by
      intro b hb
      rw [other b hb, h b hb]
    rw [only_row g x a h, only_row g _ a h', self]
    exact ⟨fun ne => ⟨h, ne⟩, And.right⟩
  · have ex : ∃ b, b ≠ a ∧ g (row x b) = true := by
      by_contra hn
      apply h
      intro b hb
      cases ht : g (row x b) with
      | false => rfl
      | true => exact (hn ⟨b, hb, ht⟩).elim
    obtain ⟨b, hb, ht⟩ := ex
    have on := (any_true (g := g) (x := x)).mpr ⟨b, ht⟩
    have on' := (any_true (g := g) (x := flip x {(a,i)})).mpr
      ⟨b, by rw [other b hb, ht]⟩
    exact ⟨fun ne => (ne (on'.trans on.symm)).elim, fun hh => (h hh.1).elim⟩

theorem sens_formula (g : (I → Bool) → Bool) (x : K × I → Bool) :
    sensitivityAt (anyRow g) x =
      ∑ a : K, if (∀ b, b ≠ a → g (row x b) = false)
        then sensitivityAt g (row x a) else 0 := by
  classical
  simp only [sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∀ b, b ≠ a → g (row x b) = false
  · have step (i : I) : anyRow g (flip x {(a,i)}) ≠ anyRow g x ↔
          g (flip (row x a) {i}) ≠ g (row x a) :=
      (edge_iff g x a i).trans ⟨And.right, fun ne => ⟨h, ne⟩⟩
    rw [if_pos h]
    simp only [step]
  · simp only [edge_iff, h, false_and, if_false, Finset.sum_const_zero]

theorem sens_off (g : (I → Bool) → Bool) (x : K × I → Bool)
    (h : ∀ a, g (row x a) = false) :
    sensitivityAt (anyRow g) x = ∑ a, sensitivityAt g (row x a) := by
  rw [sens_formula]
  exact Finset.sum_congr rfl fun a _ => if_pos (fun b _ => h b)

theorem sens_on (g : (I → Bool) → Bool) (x : K × I → Bool) (a : K)
    (ha : g (row x a) = true) :
    sensitivityAt (anyRow g) x = if (∀ b, b ≠ a → g (row x b) = false)
      then sensitivityAt g (row x a) else 0 := by
  classical
  rw [sens_formula]
  apply Finset.sum_eq_single a
  · intro b _ hba
    apply if_neg
    intro h
    exact Bool.noConfusion (ha.symm.trans (h a hba.symm))
  · simp

private theorem sens_at_le {J : Type} [Fintype J] (f : (J → Bool) → Bool) (x : J → Bool) :
    sensitivityAt f x ≤ sensitivity f := by
  classical
  exact Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

private theorem bs_at_le {J : Type} [Fintype J] (f : (J → Bool) → Bool) (x : J → Bool) :
    blockSensitivityAt f x ≤ blockSensitivity f := by
  classical
  exact Finset.le_sup (f := blockSensitivityAt f) (Finset.mem_univ x)

theorem sens_exact (a : K) (g : (I → Bool) → Bool) (p q : ℕ)
    (h₀ : ∀ v, g v = false → sensitivityAt g v ≤ p)
    (h₁ : ∀ v, g v = true → sensitivityAt g v ≤ q)
    (z v : I → Bool) (hz : g z = false) (hv : g v = true)
    (hzp : sensitivityAt g z = p) (hvq : sensitivityAt g v = q) :
    sensitivity (anyRow (K := K) g) = max (Fintype.card K * p) q := by
  classical
  apply le_antisymm
  · unfold sensitivity
    apply Finset.sup_le
    intro x _
    by_cases h : ∃ b : K, g (row x b) = true
    · obtain ⟨b, hb⟩ := h
      rw [sens_on g x b hb]
      split_ifs
      · exact (h₁ _ hb).trans (Nat.le_max_right _ _)
      · exact Nat.zero_le _
    · have off (b : K) : g (row x b) = false := by
        cases e : g (row x b) with
        | false => rfl
        | true => exact (h ⟨b, e⟩).elim
      rw [sens_off g x off]
      calc
        _ ≤ ∑ _b : K, p := Finset.sum_le_sum fun b _ => h₀ _ (off b)
        _ ≤ _ := by simpa using Nat.le_max_left (Fintype.card K * p) q
  · apply max_le
    · let x : K × I → Bool := fun t => z t.2
      have off (b : K) : g (row x b) = false := hz
      have eqr (b : K) : sensitivityAt g (row x b) = p := hzp
      have e : sensitivityAt (anyRow g) x = Fintype.card K * p := by
        rw [sens_off g x off]
        simp [eqr]
      exact e ▸ sens_at_le (anyRow g) x
    · let x : K × I → Bool := fun t => if t.1 = a then v t.2 else z t.2
      have self : row x a = v := by funext i; simp [x, row]
      have on : g (row x a) = true := self ▸ hv
      have alone (b : K) (hb : b ≠ a) : g (row x b) = false := by
        have eqr : row x b = z := by funext i; simp [row, x, hb]
        exact eqr ▸ hz
      have e : sensitivityAt (anyRow g) x = q := by
        rw [sens_on g x a on, if_pos alone, self, hvq]
      exact e ▸ sens_at_le (anyRow g) x

noncomputable def slice (a : K) (B : Finset (K × I)) : Finset I := by
  classical
  exact Finset.univ.filter fun i => (a,i) ∈ B

private theorem count_blocks {U : Type} [Fintype U] (g : (I → Bool) → Bool)
    (v : I → Bool) (D : U → Finset I)
    (hd : ∀ ⦃u t⦄, u ≠ t → Disjoint (D u) (D t))
    (hh : ∀ u, g (flip v (D u)) ≠ g v) :
    Fintype.card U ≤ blockSensitivityAt g v := by
  classical
  have nonemp (u : U) : (D u).Nonempty := by
    rcases (D u).eq_empty_or_nonempty with e | h
    · have ef : flip v (D u) = v := by funext i; simp [flip, e]
      exact False.elim (hh u (congrArg g ef))
    · exact h
  have inj : Function.Injective D := by
    intro u t e
    by_contra hn
    obtain ⟨i, hi⟩ := nonemp u
    exact Finset.disjoint_left.mp (hd hn) hi (e ▸ hi)
  let W := Finset.univ.image D
  have hc : W.card = Fintype.card U := by
    simpa [W] using Finset.card_image_of_injective (Finset.univ : Finset U) inj
  have good : (∀ A ∈ W, ∀ B ∈ W, A ≠ B → Disjoint A B) ∧
      ∀ B ∈ W, B.Nonempty ∧ g (flip v B) ≠ g v := by
    constructor
    · intro A hA B hB hn
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hB
      exact hd (fun e => hn (congrArg D e))
    · intro B hB
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨nonemp u, hh u⟩
  rw [← hc]
  unfold blockSensitivityAt
  apply Finset.le_sup_of_le (Finset.mem_univ W)
  rw [if_pos good]

theorem bs_upper (g : (I → Bool) → Bool) (b₀ b₁ : ℕ)
    (h₀ : ∀ v, g v = false → blockSensitivityAt g v ≤ b₀)
    (h₁ : ∀ v, g v = true → blockSensitivityAt g v ≤ b₁) :
    blockSensitivity (anyRow (K := K) g) ≤ max (Fintype.card K * b₀) b₁ := by
  classical
  unfold blockSensitivity
  apply Finset.sup_le
  intro x _
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro G _
  split_ifs with h
  · let v := row x
    let w (B : G) := row (flip x B.val)
    have move (B : G) (a : K) : w B a = flip (v a) (slice a B.val) := by
      funext i
      simp [v, w, row, slice, flip]
    have project (a : K) {U : Type} [Fintype U] (t : U → G)
        (inj : Function.Injective t) (hit : ∀ u, g (w (t u) a) ≠ g (v a)) :
        Fintype.card U ≤ blockSensitivityAt g (v a) := by
      apply count_blocks g (v a) (fun u => slice a (t u).val)
      · intro u z hn
        have hne : (t u).val ≠ (t z).val := fun e => hn (inj (Subtype.ext e))
        have hd := h.1 _ (t u).property _ (t z).property hne
        apply Finset.disjoint_left.mpr
        intro i hi hj
        exact Finset.disjoint_left.mp hd (by simpa [slice] using hi)
          (by simpa [slice] using hj)
      · intro u
        rw [← move]
        exact hit u
    cases hx : anyRow g x with
    | false =>
      have off (a : K) : g (v a) = false := by
        by_contra hn
        have he : g (v a) = true := by simpa using hn
        have e := (any_true (x := x) (g := g)).mpr ⟨a, he⟩
        simp [hx] at e
      have hit (B : G) : ∃ a : K, g (w B a) = true := by
        apply (any_true (g := g) (x := flip x B.val)).mp
        simpa [hx] using (h.2 B.val B.property).2
      choose r hr using hit
      have bound (a : K) : Fintype.card {B : G // r B = a} ≤ b₀ := by
        refine (project a Subtype.val Subtype.val_injective ?_).trans (h₀ _ (off a))
        intro B
        have hh := hr B.val
        rw [B.property] at hh
        simp [hh, off a]
      calc
        G.card = Fintype.card G := (Fintype.card_coe _).symm
        _ = Fintype.card (Σ a : K, {B : G // r B = a}) :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv r).symm
        _ = ∑ a : K, Fintype.card {B : G // r B = a} := by simp
        _ ≤ ∑ _a : K, b₀ := Finset.sum_le_sum fun a _ => bound a
        _ ≤ _ := by simpa using Nat.le_max_left (Fintype.card K * b₀) b₁
    | true =>
      obtain ⟨a, ha⟩ := any_true.mp hx
      have hit (B : G) : g (w B a) ≠ g (v a) := by
        intro e
        have on := (any_true (x := flip x B.val) (g := g)).mpr ⟨a, e.trans ha⟩
        exact (h.2 B.val B.property).2 (on.trans hx.symm)
      have bound := (project a id Function.injective_id hit).trans (h₁ _ ha)
      exact (by simpa using bound : G.card ≤ b₁) |>.trans (Nat.le_max_right _ _)
  · exact Nat.zero_le _

noncomputable def inRow (a : K) (B : Finset I) : Finset (K × I) := by
  classical
  exact Finset.univ.filter fun p => p.1 = a ∧ p.2 ∈ B

private theorem inRow_disjoint {a b : K} {A B : Finset I}
    (h : a ≠ b ∨ Disjoint A B) : Disjoint (inRow a A) (inRow b B) := by
  classical
  apply Finset.disjoint_left.mpr
  intro p hp hq
  simp only [inRow, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  rcases h with hn | hd
  · exact hn (hp.1.symm.trans hq.1)
  · exact Finset.disjoint_left.mp hd hp.2 hq.2

private theorem move_inRow (x : K × I → Bool) (a : K) (B : Finset I) :
    row (flip x (inRow a B)) a = flip (row x a) B := by
  classical
  funext i
  simp [row, flip, inRow]

private theorem realizes (g : (I → Bool) → Bool) (z : I → Bool) :
    ∃ G : Finset (Finset I),
      (∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint A B) ∧
      (∀ B ∈ G, B.Nonempty ∧ g (flip z B) ≠ g z) ∧
      blockSensitivityAt g z ≤ G.card := by
  classical
  by_cases e : blockSensitivityAt g z = 0
  · exact ⟨∅, by simp, by simp, by simp [e]⟩
  by_contra hn
  have bound : blockSensitivityAt g z ≤ blockSensitivityAt g z - 1 := by
    conv_lhs => unfold blockSensitivityAt
    apply Finset.sup_le
    intro G _
    split_ifs with h
    · by_cases he : blockSensitivityAt g z ≤ G.card
      · exact (hn ⟨G, h.1, h.2, he⟩).elim
      · omega
    · exact Nat.zero_le _
  omega

theorem bs_exact (a : K) (g : (I → Bool) → Bool) (z v : I → Bool)
    (hz : g z = false) (hv : g v = true)
    (h₀ : ∀ u, g u = false → blockSensitivityAt g u ≤ blockSensitivityAt g z)
    (h₁ : ∀ u, g u = true → blockSensitivityAt g u ≤ blockSensitivityAt g v) :
    blockSensitivity (anyRow (K := K) g) =
      max (Fintype.card K * blockSensitivityAt g z) (blockSensitivityAt g v) := by
  classical
  apply le_antisymm (bs_upper g _ _ h₀ h₁)
  apply max_le
  · obtain ⟨G, hd, hh, hle⟩ := realizes g z
    let x : K × I → Bool := fun t => z t.2
    have off : anyRow g x ≠ true := by
      intro he
      obtain ⟨b, hb⟩ := any_true.mp he
      exact Bool.noConfusion (hz.symm.trans hb)
    have bd := count_blocks (anyRow g) x
      (fun p : K × G => inRow p.1 p.2.val) (by
        intro p q hn
        apply inRow_disjoint
        by_cases e : p.1 = q.1
        · exact Or.inr (hd _ p.2.property _ q.2.property
            (fun he => hn (Prod.ext e (Subtype.ext he))))
        · exact Or.inl e) (by
        intro p he
        apply off
        rw [← he]
        apply (any_true (g := g) (x := flip x (inRow p.1 p.2.val))).mpr
        refine ⟨p.1, ?_⟩
        rw [move_inRow]
        change g (flip z p.2.val) = true
        simpa [hz] using (hh _ p.2.property).2)
    apply (Nat.mul_le_mul_left (Fintype.card K) hle).trans
    simpa using bd.trans (bs_at_le (anyRow g) x)
  · obtain ⟨G, hd, hh, hle⟩ := realizes g v
    let x : K × I → Bool := fun p => if p.1 = a then v p.2 else z p.2
    have self : row x a = v := by funext i; simp [row, x]
    have on : anyRow g x = true := (any_true (g := g) (x := x)).mpr
      ⟨a, self ▸ hv⟩
    have bd := count_blocks (anyRow g) x (fun u : G => inRow a u.val)
      (fun B C hn => inRow_disjoint (Or.inr
        (hd _ B.property _ C.property (fun he => hn (Subtype.ext he))))) (by
        intro u he
        obtain ⟨b, hb⟩ := any_true.mp (he.trans on)
        by_cases e : b = a
        · subst b
          rw [move_inRow, self] at hb
          exact (hh _ u.property).2 (hb.trans hv.symm)
        · have eqr : row (flip x (inRow a u.val)) b = z := by
            funext i
            simp [row, flip, inRow, x, e]
          rw [eqr, hz] at hb
          contradiction)
    apply hle.trans
    simpa using bd.trans (bs_at_le (anyRow g) x)

end OrExact



end Problem
