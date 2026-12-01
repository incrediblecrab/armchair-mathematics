```lean
import Mathlib

noncomputable section

namespace StageThree

-- The Gaussian recurrence specialized to subspaces of dimension one.
def gaussianOne (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + q * gaussianOne q n

-- A projective direction in F⁴ is normalized at its last nonzero coordinate.
abbrev Dir (F : Type) := Σ i : Fin 4, Fin i.val → F

def coords {F : Type} [Field F] (p : Dir F) (j : Fin 4) : F :=
  if h : j.val < p.1.val then p.2 ⟨j.val, h⟩
  else if j = p.1 then 1 else 0

private theorem index_le {F : Type} [Field F] {p r : Dir F}
    (h : coords p = coords r) : p.1 ≤ r.1 := by
  by_contra hn
  have hlt : r.1 < p.1 := lt_of_not_ge hn
  have hn' : ¬ p.1.val < r.1.val := Nat.not_lt.mpr (le_of_lt hlt)
  have he := congrFun h p.1
  simp [coords, hn', ne_of_gt hlt] at he

private theorem coords_injective {F : Type} [Field F] :
    Function.Injective (coords (F := F)) := by
  rintro ⟨i, u⟩ ⟨k, v⟩ h
  have hik : i = k := le_antisymm (index_le h) (index_le h.symm)
  subst k
  have huv : u = v := by
    funext j
    have he := congrFun h (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin 4)
    simpa [coords, j.isLt] using he
  cases huv
  rfl

private theorem dir_card {F : Type} [Fintype F] :
    Fintype.card (Dir F) = gaussianOne (Fintype.card F) 4 := by
  classical
  simp [Dir, Fintype.card_sigma, Fintype.card_fun, Fin.sum_univ_succ,
    gaussianOne] <;> ring

-- A frame specifies the degree-four extension in coordinates; q is |F|.
abbrev Frame (F K : Type) [Field F] [Field K] [Algebra F K] :=
  (Fin 4 → F) ≃ₗ[F] K

-- In K × K, normalize the first coordinate if it is nonzero.
-- The other chart consists of the vertical directions.
abbrev Geom (F K : Type) := (Dir F × K) ⊕ Dir F
abbrev Ground (F K : Type) := Geom F K ⊕ K
abbrev Coeff (K : Type) := K × K × K × K

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K]

private theorem field_card (e : Frame F K) :
    Fintype.card K = (Fintype.card F) ^ 4 := by
  simpa [Fintype.card_fun] using (Fintype.card_congr e.toEquiv).symm

def vector (e : Frame F K) : Geom F K → K × K
  | .inl (p, y) => (e (coords p), y)
  | .inr p => (0, e (coords p))

def value (q : ℕ) (c : Coeff K) (x : K) : K :=
  c.2.1 * x + c.2.2.1 * x ^ q + c.2.2.2 * x ^ (q ^ 2) +
    c.1 * x ^ (q ^ 3)

def block (e : Frame F K) (c : Coeff K) : Set (Ground F K) :=
  fun z => match z with
    | .inl (.inl (p, y)) => y = value (Fintype.card F) c (e (coords p))
    | .inl (.inr _) => False
    | .inr a => a = c.1

def productFlat (e : Frame F K) (U : Submodule F (K × K)) (T : Finset K) :
    Set (Ground F K) :=
  fun z => match z with
    | .inl g => vector e g ∈ U
    | .inr a => a ∈ T

-- Intersection presentation of the published flat lattice. The empty set
-- and singletons are listed explicitly among the unchanged lower flats.
def Generator (e : Frame F K) (X : Set (Ground F K)) : Prop :=
  X = ∅ ∨ (∃ z, X = {z}) ∨ (∃ c, X = block e c) ∨
    ∃ (U : Submodule F (K × K)) (T : Finset K),
      X = productFlat e U T ∧
      (Module.finrank F U + T.card ≤ 3 ∨
        (Module.finrank F U + T.card = 4 ∧ ∀ c, ¬ X ⊆ block e c))

def hull (e : Frame F K) (X : Set (Ground F K)) : Set (Ground F K) :=
  {z | ∀ H, Generator e H → X ⊆ H → z ∈ H}

abbrev Flat (e : Frame F K) :=
  {X : Set (Ground F K) // hull e X ⊆ X}

private theorem hull_mono (e : Frame F K) {X Y : Set (Ground F K)}
    (h : X ⊆ Y) : hull e X ⊆ hull e Y := by
  intro z hz H hH hY
  exact hz H hH (h.trans hY)

private def close (e : Frame F K) (X : Set (Ground F K)) : Flat e :=
  ⟨hull e X, by
    intro z hz H hH hX
    apply hz H hH
    intro y hy
    exact hy H hH hX⟩

private def ofGen (e : Frame F K) {X : Set (Ground F K)}
    (h : Generator e X) : Flat e :=
  ⟨X, by
    intro z hz
    exact hz X h (by intro y hy; exact hy)⟩

instance (e : Frame F K) : Lattice (Flat e) where
  __ := inferInstanceAs (PartialOrder {X : Set (Ground F K) // hull e X ⊆ X})
  sup A B := close e (A.1 ∪ B.1)
  le_sup_left A B := by
    intro z hz H _ h
    exact h (Or.inl hz)
  le_sup_right A B := by
    intro z hz H _ h
    exact h (Or.inr hz)
  sup_le A B C hA hB := by
    intro z hz
    apply C.2
    intro H hH hC
    apply hz H hH
    intro y hy
    rcases hy with hy | hy
    · exact hC (hA hy)
    · exact hC (hB hy)
  inf A B :=
    ⟨A.1 ∩ B.1, by
      intro z hz
      exact ⟨A.2 (hull_mono e
        (show A.1 ∩ B.1 ⊆ A.1 from Set.inter_subset_left) hz),
        B.2 (hull_mono e
        (show A.1 ∩ B.1 ⊆ B.1 from Set.inter_subset_right) hz)⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf A B C hB hC := by
    intro z hz
    exact ⟨hB hz, hC hz⟩

instance (e : Frame F K) : BoundedOrder (Flat e) where
  bot := ofGen e (Or.inl rfl)
  bot_le _ := Set.empty_subset _
  top := ⟨Set.univ, Set.subset_univ _⟩
  le_top _ := Set.subset_univ _

-- Rank-one flags: the minimal nonempty members, defined using lattice order.
abbrev Atom (e : Frame F K) :=
  {A : Flat e // A.1.Nonempty ∧
    ∀ B : Flat e, B ≤ A → B.1.Nonempty → A ≤ B}

private def atomOf (e : Frame F K) (p : Ground F K) : Atom e := by
  refine ⟨ofGen e (Or.inr (Or.inl ⟨p, rfl⟩)), ⟨p, rfl⟩, ?_⟩
  intro B hB hne z hz
  obtain ⟨x, hx⟩ := hne
  have hxp : x = p := hB hx
  have hzp : z = p := hz
  simpa only [hxp, hzp] using hx

private def pointEquiv (e : Frame F K) : Ground F K ≃ Atom e := by
  apply Equiv.ofBijective (atomOf e)
  constructor
  · intro p r h
    have he := congrArg (fun A : Atom e => A.1.1) h
    change ({p} : Set (Ground F K)) = {r} at he
    simpa using he
  · intro A
    obtain ⟨p, hp⟩ := A.2.1
    have hs : (atomOf e p).1 ≤ A.1 := by
      intro z hz
      change z = p at hz
      simpa only [hz] using hp
    exact ⟨p, Subtype.ext (le_antisymm hs (A.2.2 _ hs (atomOf e p).2.1))⟩

theorem rankOne_count (e : Frame F K) :
    Nat.card (Atom e) =
      gaussianOne (Fintype.card F) 8 + (Fintype.card F) ^ 4 := by
  classical
  rw [Nat.card_congr (pointEquiv e).symm, Nat.card_eq_fintype_card]
  simp [Ground, Geom, dir_card, field_card e, gaussianOne] <;> ring

private def three (q : ℕ) (u v w : K) : Polynomial K :=
  Polynomial.monomial 1 u + Polynomial.monomial q v +
    Polynomial.monomial (q ^ 2) w

private theorem mono_degree (i : ℕ) (a : K) :
    (Polynomial.monomial i a).natDegree ≤ i := by
  first
  | apply Polynomial.natDegree_monomial_le
  | by_cases h : a = 0 <;> simp [h, Polynomial.natDegree_monomial]

private theorem three_degree (q : ℕ) (h₁ : 1 ≤ q ^ 2) (h₂ : q ≤ q ^ 2)
    (u v w : K) : (three q u v w).natDegree ≤ q ^ 2 := by
  unfold three
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (mono_degree _ _))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (mono_degree 1 u).trans h₁
  · exact (mono_degree q v).trans h₂

-- The auxiliary point recovers a. For the other three coefficients it
-- suffices to evaluate on normalized directions: there are more than q².
theorem block_injective (e : Frame F K) : Function.Injective (block e) := by
  classical
  rintro ⟨a, u, v, w⟩ ⟨a', u', v', w'⟩ h
  have ha : a = a' := by
    have hm : (Sum.inr a : Ground F K) ∈ block e (a, u, v, w) := rfl
    rw [h] at hm
    exact hm
  subst a'
  let q := Fintype.card F
  have hq : 1 < q := by
    dsimp [q]
    first | exact Fintype.one_lt_card | exact?
  have hq₂ : q < q ^ 2 := calc
    q = q * 1 := by simp
    _ < q * q := Nat.mul_lt_mul_of_pos_left hq (by omega)
    _ = q ^ 2 := by ring
  have h₁₂ := lt_trans hq hq₂
  let P := three q (u - u') (v - v') (w - w')
  have ev (p : Dir F) : P.eval (e (coords p)) = 0 := by
    let x := e (coords p)
    have hm :
        (Sum.inl (Sum.inl (p, value q (a, u, v, w) x)) : Ground F K)
          ∈ block e (a, u, v, w) := rfl
    rw [h] at hm
    change u * x + v * x ^ q + w * x ^ (q ^ 2) + a * x ^ (q ^ 3) =
      u' * x + v' * x ^ q + w' * x ^ (q ^ 2) + a * x ^ (q ^ 3) at hm
    change P.eval x = 0
    simp [P, three, Polynomial.eval_monomial] <;> linear_combination hm
  let emb : Dir F ↪ K :=
    ⟨fun p => e (coords p), e.injective.comp coords_injective⟩
  have hzero : P = 0 := by
    by_contra hn
    have hs : Finset.univ.map emb ⊆ P.roots.toFinset := by
      intro x hx
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (ev p))
    have hc : gaussianOne q 4 ≤ q ^ 2 := calc
      gaussianOne q 4 = (Finset.univ.map emb).card := by simp [dir_card, q]
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
      _ ≤ P.roots.card := by first | exact Multiset.toFinset_card_le _ | exact?
      _ ≤ P.natDegree := by first | exact Polynomial.card_roots' P | exact?
      _ ≤ q ^ 2 := three_degree q h₁₂.le hq₂.le _ _ _
    have hex : gaussianOne q 4 = 1 + q + q ^ 2 + q ^ 3 := by
      simp [gaussianOne] <;> ring
    rw [hex] at hc
    omega
  have hc (i : ℕ) : P.coeff i = 0 := by simp [hzero]
  have hu := hc 1
  have hv := hc q
  have hw := hc (q ^ 2)
  simp [P, three, Polynomial.coeff_monomial, ne_of_lt hq, ne_of_gt hq,
    ne_of_lt hq₂, ne_of_gt hq₂, ne_of_lt h₁₂, ne_of_gt h₁₂,
    sub_eq_zero] at hu hv hw
  exact Prod.ext rfl (Prod.ext hu (Prod.ext hv hw))

def blockFlat (e : Frame F K) (c : Coeff K) : Flat e :=
  ofGen e (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))

abbrev Selected (e : Frame F K) :=
  {H : Flat e // ∃ c, blockFlat e c = H}

private def selectedEquiv (e : Frame F K) : Coeff K ≃ Selected e := by
  apply Equiv.ofBijective (fun c => (⟨blockFlat e c, c, rfl⟩ : Selected e))
  constructor
  · intro c d h
    exact block_injective e (congrArg (fun H : Selected e => H.1.1) h)
  · rintro ⟨H, c, rfl⟩
    exact ⟨c, rfl⟩

theorem selected_count (e : Frame F K) :
    Nat.card (Selected e) = (Fintype.card F) ^ 16 := by
  classical
  rw [Nat.card_congr (selectedEquiv e).symm, Nat.card_eq_fintype_card]
  simp [Coeff, field_card e] <;> ring

abbrev Below (e : Frame F K) (H : Flat e) :=
  {A : Atom e // A.1 ≤ H}

private def belowEquiv (e : Frame F K) (H : Flat e) : ↥H.1 ≃ Below e H := by
  let f (z : ↥H.1) : Below e H :=
    ⟨atomOf e z.1, by
      intro y hy
      change y = z.1 at hy
      simpa only [hy] using z.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w he
    apply Subtype.ext
    apply (pointEquiv e).injective
    exact congrArg (fun A : Below e H => A.1) he
  · intro A
    obtain ⟨p, hp⟩ := (pointEquiv e).surjective A.1
    have hle : (pointEquiv e p).1 ≤ H := by rw [hp]; exact A.2
    have hmem : p ∈ H.1 := hle (show p ∈ (pointEquiv e p).1.1 from rfl)
    exact ⟨⟨p, hmem⟩, Subtype.ext hp⟩

private def blockPoints (e : Frame F K) (c : Coeff K) :
    (Dir F ⊕ Unit) ≃ ↥(block e c) where
  toFun
    | .inl p =>
      ⟨.inl (.inl (p, value (Fintype.card F) c (e (coords p)))), rfl⟩
    | .inr _ => ⟨.inr c.1, rfl⟩
  invFun z := match z.1 with
    | .inl (.inl (p, _)) => .inl p
    | _ => .inr ()
  left_inv := by rintro (p | ⟨⟩) <;> rfl
  right_inv := by
    rintro ⟨z, hz⟩
    apply Subtype.ext
    rcases z with g | a
    · rcases g with ⟨p, y⟩ | p
      · change y = value (Fintype.card F) c (e (coords p)) at hz
        subst y
        rfl
      · exact False.elim hz
    · change a = c.1 at hz
      subst a
      rfl

private def blockBelow (e : Frame F K) (c : Coeff K) :
    (Dir F ⊕ Unit) ≃ Below e (blockFlat e c) :=
  (blockPoints e c).trans (belowEquiv e (blockFlat e c))

theorem atoms_per_block (e : Frame F K) (c : Coeff K) :
    Nat.card (Below e (blockFlat e c)) = gaussianOne (Fintype.card F) 4 + 1 := by
  classical
  rw [Nat.card_congr (blockBelow e c).symm, Nat.card_eq_fintype_card]
  simp [dir_card]

abbrev BlockFlags (e : Frame F K) := Σ H : Selected e, Below e H.1

theorem block_flag_count (e : Frame F K) :
    Nat.card (BlockFlags e) =
      (Fintype.card F) ^ 16 * (gaussianOne (Fintype.card F) 4 + 1) := by
  classical
  let fiber (H : Selected e) : Below e H.1 ≃ (Dir F ⊕ Unit) := by
    have he := Classical.choose_spec H.2
    rw [← he]
    exact (blockBelow e _).symm
  let split : BlockFlags e ≃ Selected e × (Dir F ⊕ Unit) :=
    { toFun := fun z => (z.1, fiber z.1 z.2)
      invFun := fun z => ⟨z.1, (fiber z.1).symm z.2⟩
      left_inv := by rintro ⟨H, A⟩; simp
      right_inv := by rintro ⟨H, x⟩; simp }
  rw [Nat.card_congr split, Nat.card_prod, selected_count,
    Nat.card_eq_fintype_card] <;> simp [dir_card]

end StageThree

#print axioms StageThree.rankOne_count
#print axioms StageThree.block_injective
#print axioms StageThree.selected_count
#print axioms StageThree.atoms_per_block
#print axioms StageThree.block_flag_count
```

The flat-lattice model gives \({8\brack1}_q+q^4\) rank-one flags, \(q^{16}\) distinct selected blocks, and \(q^{16}({4\brack1}_q+1)\) point–block flags; the remaining flag counts and matroid identification are not proved.
