```lean
import Mathlib

namespace CFHStageThree

noncomputable section

def gaussian (q : ℕ) : ℕ → ℕ → ℕ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => gaussian q n k + q ^ (k + 1) * gaussian q n (k + 1)

/-- Directions normalized at the last nonzero coordinate. -/
abbrev Dir (F : Type*) := Unit ⊕ F ⊕ (F × F) ⊕ (F × F × F)

def coords {F : Type*} [Field F] : Dir F → F × F × F × F
  | .inl _ => (1, 0, 0, 0)
  | .inr (.inl x) => (x, 1, 0, 0)
  | .inr (.inr (.inl (x, y))) => (x, y, 1, 0)
  | .inr (.inr (.inr (x, y, z))) => (x, y, z, 1)

private theorem coords_injective {F : Type*} [Field F] :
    Function.Injective (coords (F := F)) := by
  rintro (⟨⟩ | x | ⟨x, y⟩ | ⟨x, y, z⟩)
    (⟨⟩ | u | ⟨u, v⟩ | ⟨u, v, w⟩) h <;> simp_all [coords]

/-- The extension is supplied with coordinates over its finite base field. -/
abbrev Frame (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  (F × F × F × F) ≃ₗ[F] K

abbrev Geom (F K : Type*) := (Dir F × K) ⊕ Dir F
abbrev Ground (F K : Type*) := Geom F K ⊕ K
abbrev Code (K : Type*) := K × K × K × K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def liftPoint (B : Frame F K) : Geom F K → K × K
  | .inl (i, y) => (B (coords i), y)
  | .inr i => (0, B (coords i))

def lowPoly (q : ℕ) (c : K × K × K) : Polynomial K :=
  Polynomial.monomial 1 c.1 + Polynomial.monomial q c.2.1 +
    Polynomial.monomial (q ^ 2) c.2.2

/-- Coefficients are stored in the order `(a,u,v,w)`. -/
def value (q : ℕ) (c : Code K) (t : K) : K :=
  (lowPoly q c.2).eval t + c.1 * t ^ (q ^ 3)

private def codePoly (q : ℕ) (c : Code K) : Polynomial K :=
  lowPoly q c.2 + Polynomial.monomial (q ^ 3) c.1

private theorem lt_square {q : ℕ} (hq : 1 < q) : q < q ^ 2 := by
  simpa [pow_two] using Nat.mul_lt_mul_of_pos_left hq (by omega : 0 < q)

private theorem square_lt_cube {q : ℕ} (hq : 1 < q) : q ^ 2 < q ^ 3 := by
  calc
    q ^ 2 = q ^ 2 * 1 := by simp
    _ < q ^ 2 * q := Nat.mul_lt_mul_of_pos_left hq (by positivity)
    _ = q ^ 3 := by ring

private theorem lowPoly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (lowPoly (K := K) q) := by
  rintro ⟨u, v, w⟩ ⟨u', v', w'⟩ h
  have hs := lt_square hq
  have ht := hq.trans hs
  have e₁ := congrArg (fun P : Polynomial K => P.coeff 1) h
  have e₂ := congrArg (fun P : Polynomial K => P.coeff q) h
  have e₃ := congrArg (fun P : Polynomial K => P.coeff (q ^ 2)) h
  simp [lowPoly, Polynomial.coeff_monomial, hq.ne, hq.ne', hs.ne, hs.ne',
    ht.ne] at e₁ e₂ e₃
  simp [e₁, e₂, e₃]

private theorem lowPoly_degree {q : ℕ} (hq : 1 < q) (c : K × K × K) :
    (lowPoly q c).natDegree ≤ q ^ 2 := by
  have hm (n : ℕ) (z : K) : (Polynomial.monomial n z).natDegree ≤ n :=
    Polynomial.natDegree_monomial_le ..
  unfold lowPoly
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    exact max_le ((hm _ _).trans (hq.trans (lt_square hq)).le)
      ((hm _ _).trans (lt_square hq).le)
  · exact hm _ _

private theorem codePoly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (codePoly (K := K) q) := by
  intro c d h
  have hz (v : K × K × K) : (lowPoly q v).coeff (q ^ 3) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (lowPoly_degree hq v) (square_lt_cube hq))
  have ha := congrArg (fun P : Polynomial K => P.coeff (q ^ 3)) h
  simp [codePoly, hz, Polynomial.coeff_monomial] at ha
  unfold codePoly at h
  rw [ha] at h
  exact Prod.ext ha (lowPoly_injective hq (add_right_cancel h))

private theorem codePoly_degree {q : ℕ} (hq : 1 < q) (c : Code K) :
    (codePoly q c).natDegree ≤ q ^ 3 := by
  unfold codePoly
  apply (Polynomial.natDegree_add_le _ _).trans
  exact max_le ((lowPoly_degree hq _).trans (square_lt_cube hq).le)
    (Polynomial.natDegree_monomial_le ..)

private theorem polynomial_agreement {P Q : Polynomial K} (hne : P ≠ Q)
    {I : Type*} [Fintype I] (x : I ↪ K) (h : ∀ i, P.eval (x i) = Q.eval (x i)) :
    Fintype.card I ≤ max P.natDegree Q.natDegree := by
  classical
  let D := P - Q
  have hD : D ≠ 0 := sub_ne_zero.mpr hne
  have hs : Finset.univ.map x ⊆ D.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hD).mpr
    change (P - Q).eval (x i) = 0
    rw [Polynomial.eval_sub, h i, sub_self]
  calc
    Fintype.card I = (Finset.univ.map x).card := by simp
    _ ≤ D.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ D.roots.card := Multiset.toFinset_card_le _
    _ ≤ D.natDegree := Polynomial.card_roots' _
    _ ≤ max P.natDegree Q.natDegree := Polynomial.natDegree_sub_le _ _

theorem agreement_bound {q : ℕ} (hq : 1 < q) {c d : Code K} (hne : c ≠ d)
    {I : Type*} [Fintype I] (x : I ↪ K)
    (agree : ∀ i, value q c (x i) = value q d (x i)) :
    Fintype.card I ≤ q ^ 3 := by
  have hv (s : Code K) (t : K) : (codePoly q s).eval t = value q s t := by
    simp [codePoly, value, Polynomial.eval_monomial]
  have hn : codePoly q c ≠ codePoly q d := fun h => hne (codePoly_injective hq h)
  exact (polynomial_agreement hn x (by simpa only [hv] using agree)).trans
    (max_le (codePoly_degree hq _) (codePoly_degree hq _))

theorem sameTag_agreement_bound {q : ℕ} (hq : 1 < q) {c d : Code K}
    (htag : c.1 = d.1) (hne : c ≠ d) {I : Type*} [Fintype I]
    (x : I ↪ K) (agree : ∀ i, value q c (x i) = value q d (x i)) :
    Fintype.card I ≤ q ^ 2 := by
  have hn : lowPoly q c.2 ≠ lowPoly q d.2 :=
    fun h => hne (Prod.ext htag (lowPoly_injective hq h))
  have he (i : I) : (lowPoly q c.2).eval (x i) = (lowPoly q d.2).eval (x i) := by
    have h := agree i
    unfold value at h
    rw [htag] at h
    exact add_right_cancel h
  exact (polynomial_agreement hn x he).trans
    (max_le (lowPoly_degree hq _) (lowPoly_degree hq _))

variable [Fintype F]

def graphPoints (B : Frame F K) (c : Code K) : Set (Geom F K)
  | .inl (i, y) => y = value (Fintype.card F) c (B (coords i))
  | .inr _ => False

def block (B : Frame F K) (c : Code K) : Set (Ground F K)
  | .inl g => g ∈ graphPoints B c
  | .inr a => a = c.1

/-- Even after dropping the auxiliary point, distinct codes give incomparable sets. -/
theorem code_eq_of_graph_subset (B : Frame F K) {c d : Code K}
    (hs : graphPoints B c ⊆ graphPoints B d) : c = d := by
  by_contra hne
  let x : Dir F ↪ K := ⟨fun i => B (coords i), B.injective.comp coords_injective⟩
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hb := agreement_bound hq hne x (by
    intro i
    let y := value (Fintype.card F) c (x i)
    have hc : (Sum.inl (i, y) : Geom F K) ∈ graphPoints B c := rfl
    exact hs hc)
  have hpow (n : ℕ) : n ^ 3 = n * (n * n) := by ring
  simp [Dir, hpow, Nat.mul_assoc] at hb <;> omega

private theorem code_eq_of_block_subset (B : Frame F K) {c d : Code K}
    (hs : block B c ⊆ block B d) : c = d := by
  apply code_eq_of_graph_subset B
  intro g hg
  exact hs (show (Sum.inl g : Ground F K) ∈ block B c from hg)

theorem block_injective (B : Frame F K) : Function.Injective (block B) :=
  fun _ _ h => code_eq_of_block_subset B h.subset

def productFlat (B : Frame F K) (U : Submodule F (K × K)) (T : Finset K) :
    Set (Ground F K)
  | .inl g => liftPoint B g ∈ U
  | .inr a => a ∈ T

inductive Cut (B : Frame F K) : Set (Ground F K) → Prop where
  | empty : Cut B ∅
  | point (x : Ground F K) : Cut B {x}
  | low (U : Submodule F (K × K)) (T : Finset K)
      (hr : Module.finrank F U + T.card ≤ 3) : Cut B (productFlat B U T)
  | oldFour (U : Submodule F (K × K)) (T : Finset K)
      (hr : Module.finrank F U + T.card = 4)
      (keep : ∀ c : Code K, ¬ (productFlat B U T ⊆ block B c)) :
      Cut B (productFlat B U T)
  | newFour (c : Code K) : Cut B (block B c)

section Intersections

variable {E : Type*}

def hull (G : Set E → Prop) (s : Set E) : Set E :=
  {x | ∀ H, G H → s ⊆ H → x ∈ H}

abbrev ClosedSets (G : Set E → Prop) :=
  {s : Set E // ∀ x, x ∈ hull G s → x ∈ s}

private def generated {G : Set E → Prop} {s : Set E} (hs : G s) : ClosedSets G :=
  ⟨s, fun _ hx => hx s hs (fun _ h => h)⟩

private def close (G : Set E → Prop) (s : Set E) : ClosedSets G :=
  ⟨hull G s, fun _ hx H hg hs => hx H hg (fun _ hy => hy H hg hs)⟩

private theorem subset_close (G : Set E → Prop) (s : Set E) : s ⊆ (close G s).val := by
  intro x hx H hH hs
  exact hs hx

private def closedInsertion (G : Set E → Prop) :
    GaloisInsertion (close G) (fun A : ClosedSets G => A.val) where
  choice s _ := close G s
  gc := by
    intro s A
    constructor
    · intro h
      exact (subset_close G s).trans (show (close G s).val ⊆ A.val from h)
    · intro h x hx
      apply A.2 x
      intro H hg hA
      exact hx H hg (fun _ hy => hA (h hy))
  le_l_u A := subset_close G A.val
  choice_eq _ _ := rfl

instance closedSetsLattice (G : Set E → Prop) : Lattice (ClosedSets G) := by
  letI : CompleteLattice (ClosedSets G) := (closedInsertion G).liftCompleteLattice
  infer_instance

end Intersections

abbrev Flats (B : Frame F K) := ClosedSets (Cut B)

instance flatsBot (B : Frame F K) : OrderBot (Flats B) where
  bot := generated (Cut.empty (B := B))
  bot_le _ := Set.empty_subset _

instance flatsTop (B : Frame F K) : OrderTop (Flats B) where
  top := ⟨Set.univ, fun _ _ => Set.mem_univ _⟩
  le_top _ := Set.subset_univ _

def pointFlat (B : Frame F K) (x : Ground F K) : Flats B :=
  generated (Cut.point (B := B) x)

theorem point_isAtom (B : Frame F K) (x : Ground F K) : IsAtom (pointFlat B x) := by
  constructor
  · intro h
    have he := congrArg (fun T : Flats B => T.val) h
    change ({x} : Set (Ground F K)) = ∅ at he
    simp at he
  · intro T h
    apply le_antisymm ?_ bot_le
    intro y hy
    have hyx : y = x := h.le hy
    have hx : x ∈ T.val := hyx ▸ hy
    have hle : pointFlat B x ≤ T := Set.singleton_subset_iff.mpr hx
    exact (h.not_ge hle).elim

abbrev Atoms (B : Frame F K) := {A : Flats B // IsAtom A}

def pointEquiv (B : Frame F K) : Ground F K ≃ Atoms B :=
  Equiv.ofBijective (fun x => ⟨pointFlat B x, point_isAtom B x⟩) (by
    constructor
    · intro x y he
      have h := congrArg (fun a : Atoms B => a.1.1) he
      change ({x} : Set (Ground F K)) = {y} at h
      simpa using h
    · intro A
      have hn : A.1.val.Nonempty := by
        by_contra h
        apply A.2.1
        apply Subtype.ext
        exact Set.not_nonempty_iff_eq_empty.mp h
      obtain ⟨x, hx⟩ := hn
      have hle : pointFlat B x ≤ A.1 := Set.singleton_subset_iff.mpr hx
      refine ⟨x, Subtype.ext ?_⟩
      rcases hle.lt_or_eq with h | h
      · exact ((point_isAtom B x).1 (A.2.2 _ h)).elim
      · exact h)

abbrev BlockFlats (B : Frame F K) :=
  {H : Flats B // ∃ c : Code K, H.val = block B c}

def indexedBlock (B : Frame F K) (c : Code K) : BlockFlats B :=
  ⟨generated (Cut.newFour (B := B) c), ⟨c, rfl⟩⟩

def blockEquiv (B : Frame F K) : Code K ≃ BlockFlats B :=
  Equiv.ofBijective (indexedBlock B) (by
    constructor
    · intro c d h
      exact block_injective B (congrArg (fun H : BlockFlats B => H.1.1) h)
    · intro H
      obtain ⟨c, hc⟩ := H.2
      exact ⟨c, Subtype.ext (Subtype.ext hc.symm)⟩)

/-- The four coordinate axes already occur among the normalized directions. -/
private theorem directions_span (B : Frame F K) (D : Submodule F K)
    (h : ∀ i : Dir F, B (coords i) ∈ D) (z : K) : z ∈ D := by
  obtain ⟨⟨r, s, t, u⟩, rfl⟩ := B.surjective z
  let i : Dir F := .inl ()
  let j : Dir F := .inr (.inl 0)
  let k : Dir F := .inr (.inr (.inl (0, 0)))
  let l : Dir F := .inr (.inr (.inr (0, 0, 0)))
  have he : (r, s, t, u) =
      r • coords i + s • coords j + t • coords k + u • coords l := by
    change (r, s, t, u) =
      (r * 1 + s * 0 + t * 0 + u * 0, r * 0 + s * 1 + t * 0 + u * 0,
       r * 0 + s * 0 + t * 1 + u * 0, r * 0 + s * 0 + t * 0 + u * 1)
    simp
  rw [he]
  simp only [map_add, map_smul]
  exact D.add_mem (D.add_mem (D.add_mem (D.smul_mem r (h i)) (D.smul_mem s (h j)))
    (D.smul_mem t (h k))) (D.smul_mem u (h l))

private theorem block_product_rank (B : Frame F K) (c : Code K)
    (U : Submodule F (K × K)) (T : Finset K) (hs : block B c ⊆ productFlat B U T) :
    4 < Module.finrank F U + T.card := by
  letI : Module.Finite F K := Module.Finite.of_surjective B.toLinearMap B.surjective
  let π : U →ₗ[F] K := (LinearMap.fst F K K).comp U.subtype
  have hi (i : Dir F) : B (coords i) ∈ LinearMap.range π := by
    let y := value (Fintype.card F) c (B (coords i))
    have hm : (Sum.inl (.inl (i, y)) : Ground F K) ∈ block B c := rfl
    exact LinearMap.mem_range.mpr ⟨⟨(B (coords i), y), hs hm⟩, rfl⟩
  have hπ : Function.Surjective π := fun z =>
    LinearMap.mem_range.mp (directions_span B (LinearMap.range π) hi z)
  have hdim : Module.finrank F K ≤ Module.finrank F U := by
    first | exact LinearMap.finrank_le_finrank_of_surjective π hπ | exact?
  have hfour : Module.finrank F K = 4 := by
    calc
      Module.finrank F K = Module.finrank F (F × F × F × F) := B.symm.finrank_eq
      _ = 4 := by simp [Module.finrank_prod]
  have ha : c.1 ∈ T := hs (show (Sum.inr c.1 : Ground F K) ∈ block B c from rfl)
  have ht : 0 < T.card := Finset.card_pos.mpr ⟨_, ha⟩
  omega

private theorem cut_containing_block (B : Frame F K) (c : Code K)
    {H : Set (Ground F K)} (hH : Cut B H) (hs : block B c ⊆ H) : H = block B c := by
  cases hH with
  | empty =>
      exact False.elim (hs (show (Sum.inr c.1 : Ground F K) ∈ block B c from rfl))
  | point p =>
      let i : Dir F := .inl ()
      let g : Geom F K := .inl (i, value (Fintype.card F) c (B (coords i)))
      have ha : (Sum.inr c.1 : Ground F K) = p :=
        hs (show (Sum.inr c.1 : Ground F K) ∈ block B c from rfl)
      have hg : (Sum.inl g : Ground F K) = p :=
        hs (show (Sum.inl g : Ground F K) ∈ block B c from rfl)
      cases hg.trans ha.symm
  | low U T hr =>
      have h := block_product_rank B c U T hs
      omega
  | oldFour U T hr _ =>
      have h := block_product_rank B c U T hs
      omega
  | newFour d =>
      exact congrArg (block B) (code_eq_of_block_subset B hs).symm

theorem indexedBlock_isCoatom (B : Frame F K) (c : Code K) :
    IsCoatom (indexedBlock B c).val := by
  constructor
  · intro h
    let i : Dir F := .inl ()
    have hm : (Sum.inl (.inr i) : Ground F K) ∈ (⊤ : Flats B).val := Set.mem_univ _
    rw [← h] at hm
    exact hm
  · intro T h
    apply le_antisymm le_top
    intro x _
    apply T.2 x
    intro H hH hTH
    have hs : block B c ⊆ H :=
      (show (indexedBlock B c).val.val ⊆ T.val from h.le).trans hTH
    have he := cut_containing_block B c hH hs
    have hback : T ≤ (indexedBlock B c).val := by
      change T.val ⊆ block B c
      simpa only [he] using hTH
    exact (h.not_ge hback).elim

def blockPoints (B : Frame F K) (c : Code K) : Option (Dir F) ≃ ↥(block B c) where
  toFun
    | none => ⟨.inr c.1, rfl⟩
    | some i => ⟨.inl (.inl (i, value (Fintype.card F) c (B (coords i)))), rfl⟩
  invFun
    | ⟨.inr _, _⟩ => none
    | ⟨.inl (.inl (i, _)), _⟩ => some i
    | ⟨.inl (.inr _), h⟩ => False.elim h
  left_inv i := by cases i <;> rfl
  right_inv p := by
    rcases p with ⟨g | a, h⟩
    · rcases g with ⟨i, y⟩ | j
      · change y = value (Fintype.card F) c (B (coords i)) at h
        subst y
        rfl
      · exact False.elim h
    · change a = c.1 at h
      subst a
      rfl

abbrev Below (B : Frame F K) (H : Flats B) := {A : Atoms B // A.val ≤ H}

def belowEquiv (B : Frame F K) (H : Flats B) : ↥H.val ≃ Below B H :=
  Equiv.ofBijective
    (fun p => ⟨pointEquiv B p.val, Set.singleton_subset_iff.mpr p.property⟩) (by
      constructor
      · intro p r h
        exact Subtype.ext ((pointEquiv B).injective (congrArg Subtype.val h))
      · intro A
        obtain ⟨p, hp⟩ := (pointEquiv B).surjective A.val
        have hle := A.property
        rw [← hp] at hle
        have hm : p ∈ H.val := hle (show p ∈ (pointFlat B p).val from rfl)
        exact ⟨⟨p, hm⟩, Subtype.ext hp⟩)

theorem atomsBelowBlock_count (B : Frame F K) (c : Code K) :
    Nat.card (Below B (indexedBlock B c).val) = gaussian (Fintype.card F) 4 1 + 1 := by
  let e := (blockPoints B c).trans (belowEquiv B (indexedBlock B c).val)
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]
  simp [Dir, gaussian] <;> ring

variable [Fintype K]

private theorem card_extension (B : Frame F K) : Fintype.card K = Fintype.card F ^ 4 := by
  calc
    Fintype.card K = Fintype.card (F × F × F × F) := Fintype.card_congr B.symm.toEquiv
    _ = _ := by simp <;> ring

theorem rankOne_count (B : Frame F K) :
    Nat.card (Atoms B) = gaussian (Fintype.card F) 8 1 + Fintype.card F ^ 4 := by
  rw [Nat.card_congr (pointEquiv B).symm, Nat.card_eq_fintype_card]
  simp [Ground, Geom, Dir, card_extension B, gaussian] <;> ring

theorem blockFlat_count (B : Frame F K) :
    Nat.card (BlockFlats B) = Fintype.card F ^ 16 := by
  rw [Nat.card_congr (blockEquiv B).symm, Nat.card_eq_fintype_card]
  simp [Code, card_extension B] <;> ring

/-- Only the coalesced-block row is summed here, not the other hyperplane types. -/
theorem blockIncidence_count (B : Frame F K) :
    Nat.card (Σ H : BlockFlats B, Below B H.val) =
      Fintype.card F ^ 16 * (gaussian (Fintype.card F) 4 1 + 1) := by
  classical
  letI : Fintype (BlockFlats B) := Fintype.ofEquiv _ (blockEquiv B)
  letI (H : BlockFlats B) : Fintype (Below B H.val) :=
    Fintype.ofEquiv _ (belowEquiv B H.val)
  have hf (H : BlockFlats B) :
      Fintype.card (Below B H.val) = gaussian (Fintype.card F) 4 1 + 1 := by
    obtain ⟨c, hc⟩ := H.property
    have he : H.val = (indexedBlock B c).val := Subtype.ext hc
    calc
      Fintype.card (Below B H.val) = Nat.card (Below B H.val) := Nat.card_eq_fintype_card.symm
      _ = _ := by rw [he]; exact atomsBelowBlock_count B c
  have hb : Fintype.card (BlockFlats B) = Fintype.card F ^ 16 := by
    simpa only [Nat.card_eq_fintype_card] using blockFlat_count B
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp [hf, hb]

end

end CFHStageThree

#print axioms CFHStageThree.agreement_bound
#print axioms CFHStageThree.sameTag_agreement_bound
#print axioms CFHStageThree.code_eq_of_graph_subset
#print axioms CFHStageThree.block_injective
#print axioms CFHStageThree.point_isAtom
#print axioms CFHStageThree.indexedBlock_isCoatom
#print axioms CFHStageThree.atomsBelowBlock_count
#print axioms CFHStageThree.rankOne_count
#print axioms CFHStageThree.blockFlat_count
#print axioms CFHStageThree.blockIncidence_count
```

The closure lattice has \({8\brack1}_q+q^4\) atoms and \(q^{16}\) distinct coalesced coatoms contributing \(q^{16}({4\brack1}_q+1)\) atom–coatom flags; the matroid axioms and remaining flag counts are not proved here.
