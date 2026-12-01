```lean
import Mathlib

noncomputable section

namespace StageThree

def gaussianOne (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + q * gaussianOne q n

private theorem gaussian_four (q : ℕ) :
    gaussianOne q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  simp [gaussianOne] <;> ring

-- Normalize a projective direction at its last nonzero coordinate.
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
  simp [Dir, Fintype.card_sigma, Fin.sum_univ_succ, gaussianOne] <;> ring

abbrev Frame (F K : Type) [Field F] [Field K] [Algebra F K] :=
  (Fin 4 → F) ≃ₗ[F] K

-- The two charts distinguish nonvertical from vertical projective points.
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

private theorem vector_ne_zero (e : Frame F K) (g : Geom F K) :
    vector e g ≠ 0 := by
  have nz (p : Dir F) : e (coords p) ≠ 0 := by
    intro h
    have he : coords p = 0 := e.injective (h.trans e.map_zero.symm)
    have hh := congrFun he p.1
    simpa [coords] using hh
  rcases g with ⟨p, y⟩ | p
  · intro h
    exact nz p (congrArg Prod.fst h)
  · intro h
    exact nz p (congrArg Prod.snd h)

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

-- Intersection presentation: retain low flats and unabsorbed old
-- hyperplanes, and insert the graph blocks as new hyperplanes.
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
  __ := (inferInstance : PartialOrder (Flat e))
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

abbrev Atom (e : Frame F K) := {A : Flat e // IsAtom A}

private def atomOf (e : Frame F K) (p : Ground F K) : Atom e := by
  let A : Flat e := ofGen e (X := {p}) (Or.inr (Or.inl ⟨p, rfl⟩))
  refine ⟨A, ?_, ?_⟩
  · intro he
    have hp : p ∈ A.1 := rfl
    rw [he] at hp
    exact hp
  · intro B hB
    refine le_antisymm ?_ bot_le
    intro z hz
    have hzp : z = p := hB.le hz
    subst z
    apply False.elim
    apply hB.not_ge
    intro y hy
    change y = p at hy
    simpa only [hy] using hz

private def pointEquiv (e : Frame F K) : Ground F K ≃ Atom e := by
  apply Equiv.ofBijective (atomOf e)
  constructor
  · intro p r h
    have he := congrArg (fun A : Atom e => A.1.1) h
    change ({p} : Set (Ground F K)) = {r} at he
    simpa using he
  · intro A
    have hn : A.1.1.Nonempty := by
      by_contra h
      apply A.2.1
      refine le_antisymm ?_ bot_le
      intro z hz
      exact (h ⟨z, hz⟩).elim
    obtain ⟨p, hp⟩ := hn
    have hs : (atomOf e p).1 ≤ A.1 := by
      intro z hz
      change z = p at hz
      simpa only [hz] using hp
    refine ⟨p, Subtype.ext ?_⟩
    by_contra he
    have hlt := lt_of_le_of_ne hs he
    apply (atomOf e p).2.1
    first | exact A.2.2 _ hlt | exact A.2.2 hlt

theorem rankOne_count (e : Frame F K) :
    Nat.card (Atom e) =
      gaussianOne (Fintype.card F) 8 + (Fintype.card F) ^ 4 := by
  classical
  rw [Nat.card_congr (pointEquiv e).symm, Nat.card_eq_fintype_card]
  simp [Ground, Geom, field_card e, Fin.sum_univ_succ, gaussianOne] <;> ring

private def three (q : ℕ) (u v w : K) : Polynomial K :=
  Polynomial.monomial 1 u + Polynomial.monomial q v +
    Polynomial.monomial (q ^ 2) w

private theorem mono_degree (i : ℕ) (a : K) :
    (Polynomial.monomial i a).natDegree ≤ i := by
  apply Polynomial.natDegree_monomial_le

private theorem three_degree (q : ℕ) (h₁ : 1 ≤ q ^ 2) (h₂ : q ≤ q ^ 2)
    (u v w : K) : (three q u v w).natDegree ≤ q ^ 2 := by
  unfold three
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (mono_degree _ _))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (mono_degree 1 u).trans h₁
  · exact (mono_degree q v).trans h₂

-- Inclusion recovers the leading coefficient from the auxiliary point.
-- The normalized directions then give more roots than the remaining degree.
theorem coeff_eq_of_block_subset (e : Frame F K) {c d : Coeff K}
    (h : block e c ⊆ block e d) : c = d := by
  classical
  rcases c with ⟨a, u, v, w⟩
  rcases d with ⟨a', u', v', w'⟩
  have ha : a = a' :=
    h (show (Sum.inr a : Ground F K) ∈ block e (a, u, v, w) from rfl)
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
    have hm := h (show
        (Sum.inl (Sum.inl (p, value q (a, u, v, w) x)) : Ground F K)
          ∈ block e (a, u, v, w) from rfl)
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
      gaussianOne q 4 = (Finset.univ.map emb).card := by
        simpa only [Finset.card_map, Finset.card_univ] using
          (dir_card (F := F)).symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
      _ ≤ P.roots.card := by first | exact Multiset.toFinset_card_le _ | exact?
      _ ≤ P.natDegree := by first | exact Polynomial.card_roots' P | exact?
      _ ≤ q ^ 2 := three_degree q h₁₂.le hq₂.le _ _ _
    rw [gaussian_four] at hc
    omega
  have hc (i : ℕ) : P.coeff i = 0 := by simp [hzero]
  have hu := hc 1
  have hv := hc q
  have hw := hc (q ^ 2)
  simp [P, three, Polynomial.coeff_monomial, ne_of_lt hq, ne_of_gt hq,
    ne_of_lt hq₂, ne_of_gt hq₂, ne_of_lt h₁₂, ne_of_gt h₁₂,
    sub_eq_zero] at hu hv hw
  exact Prod.ext rfl (Prod.ext hu (Prod.ext hv hw))

theorem block_injective (e : Frame F K) : Function.Injective (block e) := by
  intro c d h
  exact coeff_eq_of_block_subset e (le_of_eq h)

def blockFlat (e : Frame F K) (c : Coeff K) : Flat e :=
  ofGen e (Or.inr (Or.inr (Or.inl ⟨c, rfl⟩)))

private theorem block_not_singleton (e : Frame F K) (c : Coeff K)
    (z : Ground F K) : ¬ block e c ⊆ {z} := by
  intro h
  let p : Dir F := ⟨0, fun _ => 0⟩
  let g : Geom F K := .inl (p, value (Fintype.card F) c (e (coords p)))
  have hg : (Sum.inl g : Ground F K) = z :=
    h (show (Sum.inl g : Ground F K) ∈ block e c from rfl)
  have ha : (Sum.inr c.1 : Ground F K) = z :=
    h (show (Sum.inr c.1 : Ground F K) ∈ block e c from rfl)
  cases hg.trans ha.symm

private theorem product_rank_of_contains_block [FiniteDimensional F K]
    (e : Frame F K) (c : Coeff K) (U : Submodule F (K × K)) (T : Finset K)
    (h : block e c ⊆ productFlat e U T) :
    5 ≤ Module.finrank F U + T.card := by
  classical
  have ha : c.1 ∈ T :=
    h (show (Sum.inr c.1 : Ground F K) ∈ block e c from rfl)
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨_, ha⟩
  letI : Fintype U := Fintype.ofFinite U
  let f (p : Dir F) : U :=
    ⟨(e (coords p), value (Fintype.card F) c (e (coords p))),
      h (show (Sum.inl (Sum.inl (p, value (Fintype.card F) c (e (coords p)))) :
        Ground F K) ∈ block e c from rfl)⟩
  have hf : Function.Injective f := by
    intro p r he
    exact coords_injective (e.injective (congrArg (fun u : U => u.1.1) he))
  have hu : Fintype.card U = Fintype.card F ^ Module.finrank F U := by
    simpa [Fintype.card_fun] using
      Fintype.card_congr (Module.finBasis F U).equivFun.toEquiv
  have hc := Fintype.card_le_of_injective f hf
  rw [dir_card (F := F), hu, gaussian_four] at hc
  by_contra hn
  have hr : Module.finrank F U ≤ 3 := by omega
  have hb := Nat.pow_le_pow_right (Fintype.card_pos (α := F)) hr
  omega

private theorem coatom_of_max_generator (e : Frame F K) (B : Flat e)
    (hb : B ≠ ⊤) (hm : ∀ H, Generator e H → B.1 ⊆ H → H = B.1) :
    IsCoatom B := by
  refine ⟨hb, ?_⟩
  intro A hBA
  refine le_antisymm le_top ?_
  intro z _
  apply A.2
  intro H hH hAH
  have hBH : B.1 ⊆ H := (show B.1 ⊆ A.1 from hBA.le).trans hAH
  have he := hm H hH hBH
  have hAB : A ≤ B := by
    change A.1 ⊆ B.1
    rw [← he]
    exact hAH
  exact (hBA.not_ge hAB).elim

theorem block_coatom [FiniteDimensional F K] (e : Frame F K) (c : Coeff K) :
    IsCoatom (blockFlat e c) := by
  apply coatom_of_max_generator e
  · intro he
    let p : Dir F := ⟨0, fun _ => 0⟩
    have hv : (Sum.inl (Sum.inr p) : Ground F K) ∈ (⊤ : Flat e).1 :=
      Set.mem_univ _
    rw [← he] at hv
    exact hv
  · intro H hH hs
    change block e c ⊆ H at hs
    change H = block e c
    rcases hH with he | ⟨z, he⟩ | ⟨d, he⟩ | ⟨U, T, he, hr⟩
    · subst H
      exact False.elim (hs (show (Sum.inr c.1 : Ground F K) ∈ block e c from rfl))
    · subst H
      exact (block_not_singleton e c z hs).elim
    · subst H
      rw [coeff_eq_of_block_subset e hs]
    · subst H
      have hh := product_rank_of_contains_block e c U T hs
      rcases hr with hr | ⟨hr, _⟩ <;> omega

private def imageEquiv {ι α : Type} (f : ι → α) (hf : Function.Injective f) :
    ι ≃ {x : α // ∃ i, f i = x} := by
  apply Equiv.ofBijective (fun i => (⟨f i, i, rfl⟩ : {x : α // ∃ j, f j = x}))
  constructor
  · intro i j h
    exact hf (congrArg Subtype.val h)
  · rintro ⟨_, i, rfl⟩
    exact ⟨i, rfl⟩

abbrev Selected (e : Frame F K) := {H : Flat e // ∃ c, blockFlat e c = H}

theorem selected_count (e : Frame F K) :
    Nat.card (Selected e) = (Fintype.card F) ^ 16 := by
  classical
  have hi : Function.Injective (blockFlat e) := by
    intro c d h
    exact block_injective e (congrArg Subtype.val h)
  rw [Nat.card_congr (imageEquiv _ hi).symm, Nat.card_eq_fintype_card]
  simp [Coeff, field_card e] <;> ring

abbrev Below (e : Frame F K) (H : Flat e) := {A : Atom e // A.1 < H}

private def belowEquiv (e : Frame F K) (H : Flat e)
    (hn : ∀ p : Ground F K, ¬ H.1 ⊆ {p}) : ↥H.1 ≃ Below e H := by
  let f (z : ↥H.1) : Below e H :=
    ⟨atomOf e z.1, lt_of_le_not_ge (by
      intro y hy
      change y = z.1 at hy
      simpa only [hy] using z.2) (hn z.1)⟩
  apply Equiv.ofBijective f
  constructor
  · intro z w he
    apply Subtype.ext
    apply (pointEquiv e).injective
    exact congrArg (fun A : Below e H => A.1) he
  · intro A
    obtain ⟨p, hp⟩ := (pointEquiv e).surjective A.1
    have hle : (pointEquiv e p).1 ≤ H := by rw [hp]; exact A.2.le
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

theorem atoms_per_block (e : Frame F K) (c : Coeff K) :
    Nat.card (Below e (blockFlat e c)) = gaussianOne (Fintype.card F) 4 + 1 := by
  classical
  let E := (blockPoints e c).trans
    (belowEquiv e (blockFlat e c) (block_not_singleton e c))
  rw [Nat.card_congr E.symm, Nat.card_eq_fintype_card,
    Fintype.card_sum, dir_card (F := F)] <;> simp

private theorem count_fibers {ι : Type} [Finite ι] (A : ι → Type)
    [∀ i, Finite (A i)] (n : ℕ) (h : ∀ i, Nat.card (A i) = n) :
    Nat.card (Σ i, A i) = Nat.card ι * n := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  letI (i : ι) : Fintype (A i) := Fintype.ofFinite (A i)
  simp only [Nat.card_eq_fintype_card] at h ⊢
  rw [Fintype.card_sigma]
  simp [h, nsmul_eq_mul]

theorem block_flag_count (e : Frame F K) :
    Nat.card (Σ H : Selected e, Below e H.1) =
      (Fintype.card F) ^ 16 * (gaussianOne (Fintype.card F) 4 + 1) := by
  rw [← selected_count e]
  apply count_fibers
  rintro ⟨_, c, rfl⟩
  exact atoms_per_block e c

-- The (0,4) row: four auxiliary points and no geometric points.
abbrev Four (K : Type) := {T : Finset K // T.card = 4}

private theorem four_not_constant (T : Four K) (b : K) :
    ¬ (∀ a ∈ T.1, a = b) := by
  classical
  intro h
  have hs : T.1 ⊆ ({b} : Finset K) := by
    intro a ha
    exact Finset.mem_singleton.mpr (h a ha)
  have hc := Finset.card_le_card hs
  norm_num [T.2] at hc

private theorem aux_not_block (e : Frame F K) (T : Four K) (c : Coeff K) :
    ¬ productFlat e ⊥ T.1 ⊆ block e c := by
  intro h
  apply four_not_constant T c.1
  intro a ha
  exact h (show (Sum.inr a : Ground F K) ∈ productFlat e ⊥ T.1 from ha)

private theorem aux_not_singleton (e : Frame F K) (T : Four K)
    (z : Ground F K) : ¬ productFlat e ⊥ T.1 ⊆ {z} := by
  intro h
  let label : Ground F K → K := Sum.elim (fun _ => 0) id
  apply four_not_constant T (label z)
  intro a ha
  have hz : (Sum.inr a : Ground F K) = z :=
    h (show (Sum.inr a : Ground F K) ∈ productFlat e ⊥ T.1 from ha)
  exact congrArg label hz

def auxFlat (e : Frame F K) (T : Four K) : Flat e := by
  apply ofGen e (X := productFlat e ⊥ T.1)
  exact Or.inr (Or.inr (Or.inr
    ⟨⊥, T.1, rfl, Or.inr ⟨by simp [T.2], aux_not_block e T⟩⟩))

private theorem bot_of_zero_dim [FiniteDimensional F K]
    (U : Submodule F (K × K)) (h : Module.finrank F U = 0) : U = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro y hy
  let b := (Module.finBasis F U).equivFun
  have he : (⟨y, hy⟩ : U) = 0 := by
    apply b.injective
    funext i
    have hi : i.val < Module.finrank F U := i.isLt
    omega
  have hz : y = 0 := congrArg Subtype.val he
  simp [hz]

theorem aux_coatom [FiniteDimensional F K] (e : Frame F K) (T : Four K) :
    IsCoatom (auxFlat e T) := by
  apply coatom_of_max_generator e
  · intro he
    let g : Geom F K := .inr ⟨0, fun _ => 0⟩
    have hv : (Sum.inl g : Ground F K) ∈ (⊤ : Flat e).1 := Set.mem_univ _
    rw [← he] at hv
    change vector e g ∈ (⊥ : Submodule F (K × K)) at hv
    exact vector_ne_zero e g (by simpa using hv)
  · intro H hH hs
    change productFlat e ⊥ T.1 ⊆ H at hs
    change H = productFlat e ⊥ T.1
    rcases hH with he | ⟨z, he⟩ | ⟨c, he⟩ | ⟨U, R, he, hr⟩
    · subst H
      exact (aux_not_singleton e T (.inr 0) (hs.trans (Set.empty_subset _))).elim
    · subst H
      exact (aux_not_singleton e T z hs).elim
    · subst H
      exact (aux_not_block e T c hs).elim
    · subst H
      have hTR : T.1 ⊆ R := by
        intro a ha
        exact hs (show (Sum.inr a : Ground F K) ∈ productFlat e ⊥ T.1 from ha)
      have hc := Finset.card_le_card hTR
      have ht := T.2
      have hle : Module.finrank F U + R.card ≤ 4 := by
        rcases hr with hr | ⟨hr, _⟩ <;> omega
      have heR : T.1 = R := Finset.eq_of_subset_of_card_le hTR (by omega)
      rw [← heR, bot_of_zero_dim U (by omega)]

abbrev AuxFourFlats (e : Frame F K) := {H : Flat e // ∃ T, auxFlat e T = H}

private theorem four_card (k : Type) [Fintype k] :
    Nat.card (Four k) = (Fintype.card k).choose 4 := by
  classical
  let s := (Finset.univ : Finset k).powersetCard 4
  let E : Four k ≃ ↥s :=
    { toFun := fun T => ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
      invFun := fun U => ⟨U.1, (Finset.mem_powersetCard.mp U.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr E, Nat.card_eq_fintype_card]
  simp [s, Finset.card_powersetCard]

theorem aux_count (e : Frame F K) :
    Nat.card (AuxFourFlats e) = ((Fintype.card F) ^ 4).choose 4 := by
  have hi : Function.Injective (auxFlat e) := by
    intro T R h
    apply Subtype.ext
    apply Finset.ext
    intro a
    exact Iff.of_eq (congrArg (fun H : Flat e => (Sum.inr a : Ground F K) ∈ H.1) h)
  rw [Nat.card_congr (imageEquiv _ hi).symm, four_card, field_card e]

private def auxPoints (e : Frame F K) (T : Four K) :
    ↥T.1 ≃ ↥(auxFlat e T).1 := by
  let f (a : ↥T.1) : ↥(auxFlat e T).1 := ⟨.inr a.1, a.2⟩
  apply Equiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    exact Sum.inr.inj (congrArg Subtype.val h)
  · rintro ⟨g | a, ha⟩
    · change vector e g ∈ (⊥ : Submodule F (K × K)) at ha
      exact (vector_ne_zero e g (by simpa using ha)).elim
    · exact ⟨⟨a, ha⟩, rfl⟩

theorem atoms_per_aux (e : Frame F K) (T : Four K) :
    Nat.card (Below e (auxFlat e T)) = 4 := by
  classical
  let E := (auxPoints e T).trans (belowEquiv e (auxFlat e T) (aux_not_singleton e T))
  rw [Nat.card_congr E.symm, Nat.card_eq_fintype_card]
  simpa using T.2

theorem aux_flag_count (e : Frame F K) :
    Nat.card (Σ H : AuxFourFlats e, Below e H.1) =
      ((Fintype.card F) ^ 4).choose 4 * 4 := by
  rw [← aux_count e]
  apply count_fibers
  rintro ⟨_, T, rfl⟩
  exact atoms_per_aux e T

end StageThree

#print axioms StageThree.rankOne_count
#print axioms StageThree.coeff_eq_of_block_subset
#print axioms StageThree.block_injective
#print axioms StageThree.block_coatom
#print axioms StageThree.selected_count
#print axioms StageThree.atoms_per_block
#print axioms StageThree.block_flag_count
#print axioms StageThree.aux_coatom
#print axioms StageThree.aux_count
#print axioms StageThree.atoms_per_aux
#print axioms StageThree.aux_flag_count
```

The file constructs the intersection lattice and proves the rank-one count and the coatom and strict atom–coatom flag counts for the graph-block and four-auxiliary-point rows; it does not prove matroid exchange or the full flag table.
