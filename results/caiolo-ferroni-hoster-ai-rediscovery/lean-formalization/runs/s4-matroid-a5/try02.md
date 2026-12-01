```lean
import Mathlib

noncomputable section

open Set
open scoped Classical

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace StageThreeMatroid

private structure RankData (α : Type*) where
  r : Set α → ℕ
  cl : Set α → Set α
  zero : r ∅ = 0
  mono : Monotone r
  step : ∀ I e, r (insert e I) ≤ r I + 1
  interval : ∀ {I J}, I ⊆ J → (r J = r I ↔ J ⊆ cl I)

section RankConstruction

variable {α : Type*} [Finite α]

private def Good (D : RankData α) (I : Set α) : Prop := D.r I = I.ncard

private theorem card_insert {I : Set α} {e : α} (he : e ∉ I) :
    (insert e I).ncard = I.ncard + 1 :=
  Set.ncard_insert_of_notMem he

private theorem cast_card (I : Set α) : (I.ncard : ℕ∞) = I.encard := by
  classical
  have hf := Set.toFinite I
  first
  | exact hf.cast_ncard_eq
  | exact ENat.coe_toNat hf.encard_ne_top
  | solve | simp [Set.ncard, hf.encard_ne_top]
  | have H (s : Finset α) :
        ((s : Set α).ncard : ℕ∞) = (s : Set α).encard := by simp
    simpa using H hf.toFinset

private theorem deficit (D : RankData α) {S T : Set α} (hST : S ⊆ T) :
    D.r T + S.ncard ≤ D.r S + T.ncard := by
  classical
  have H (u : Finset α) :
      D.r (S ∪ (u : Set α)) + S.ncard ≤ D.r S + (S ∪ (u : Set α)).ncard := by
    induction u using Finset.induction_on with
    | empty => simp
    | @insert e u _ ih =>
      have heq : S ∪ (↑(insert e u) : Set α) = insert e (S ∪ (u : Set α)) := by
        ext a
        simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff]
        tauto
      rw [heq]
      by_cases he : e ∈ S ∪ (u : Set α)
      · simpa only [Set.insert_eq_of_mem he] using ih
      · rw [card_insert he]
        have := D.step (S ∪ (u : Set α)) e
        omega
  letI : Fintype α := Fintype.ofFinite _
  simpa only [Set.coe_toFinset, Set.union_eq_right.mpr hST] using H T.toFinset

private theorem rank_le_card (D : RankData α) (S : Set α) : D.r S ≤ S.ncard := by
  simpa [D.zero] using deficit D (Set.empty_subset S)

private theorem good_subset (D : RankData α) {I J : Set α}
    (hJ : Good D J) (h : I ⊆ J) : Good D I := by
  have h₁ := deficit D h
  have h₂ := rank_le_card D I
  unfold Good at *
  omega

private theorem augment (D : RankData α) {I X : Set α}
    (hI : Good D I) (hlt : D.r I < D.r X) :
    ∃ e ∈ X \ I, Good D (insert e I) := by
  have hIC : I ⊆ D.cl I := (D.interval (Subset.rfl : I ⊆ I)).mp rfl
  have hn : ¬ X ⊆ D.cl I := by
    intro hX
    have he := (D.interval (Set.subset_union_left : I ⊆ I ∪ X)).mpr
      (Set.union_subset hIC hX)
    have hle := D.mono (Set.subset_union_right : X ⊆ I ∪ X)
    omega
  obtain ⟨e, heX, he⟩ := Set.not_subset.mp hn
  have heI : e ∉ I := fun h => he (hIC h)
  have hi := Set.subset_insert e I
  have hne : D.r (insert e I) ≠ D.r I :=
    fun h => he (((D.interval hi).mp h) (Set.mem_insert e I))
  have hl := D.mono hi
  have hu := D.step I e
  refine ⟨e, ⟨heX, heI⟩, ?_⟩
  unfold Good at *
  rw [card_insert heI]
  omega

private theorem extendIn (P : Set α → Prop) (X I : Set α) (hi : P I) (hs : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun T => P T ∧ T ⊆ X) J := by
  classical
  by_cases h : ∃ J, P J ∧ J ⊆ X ∧ I < J
  · obtain ⟨J, hj, hjX, hIJ⟩ := h
    obtain ⟨B, hJB, hm⟩ := extendIn P X J hj hjX
    exact ⟨B, hIJ.le.trans hJB, hm⟩
  · refine ⟨I, Subset.rfl, ⟨⟨hi, hs⟩, ?_⟩⟩
    intro J hJ hIJ
    by_contra hn
    exact h ⟨J, hJ.1, hJ.2, lt_of_le_not_ge hIJ hn⟩
termination_by Nat.card α - I.ncard
decreasing_by
  have hc := Set.ncard_lt_ncard hIJ (Set.toFinite _)
  have hb : J.ncard ≤ Nat.card α := by
    simpa using Set.ncard_le_ncard (Set.subset_univ J)
  omega

private theorem maximal_rank (D : RankData α) {I X : Set α}
    (hm : Maximal (fun J => Good D J ∧ J ⊆ X) I) : D.r I = D.r X := by
  apply le_antisymm (D.mono hm.1.2)
  by_contra! hlt
  obtain ⟨e, he, hg⟩ := augment D hm.1.1 hlt
  have h := hm.2 (show Good D (insert e I) ∧ insert e I ⊆ X from
    ⟨hg, Set.insert_subset he.1 hm.1.2⟩) (Set.subset_insert e I)
  exact he.2 (h (Set.mem_insert e I))

private theorem maximal_of_full (D : RankData α) {I : Set α}
    (hi : Good D I) (hr : D.r I = D.r univ) : Maximal (Good D) I := by
  refine ⟨hi, ?_⟩
  intro J hj hIJ
  by_contra hn
  have hc := Set.ncard_lt_ncard (lt_of_le_not_ge hIJ hn) (Set.toFinite _)
  have hu := D.mono (Set.subset_univ J)
  change D.r I = I.ncard at hi
  change D.r J = J.ncard at hj
  omega

open Matroid in
private theorem matroid_exists (D : RankData α) :
    ∃ M : Matroid α, M.E = univ ∧ ∀ I, M.Indep I ↔ Good D I := by
  classical
  have h0 : Good D ∅ := by simp [Good, D.zero]
  have haug {I B : Set α} (hi : Good D I) (hn : ¬ Maximal (Good D) I)
      (hb : Maximal (Good D) B) : ∃ e ∈ B \ I, Good D (insert e I) := by
    have hm : Maximal (fun J => Good D J ∧ J ⊆ univ) B :=
      ⟨⟨hb.1, Set.subset_univ _⟩, fun _ hj h => hb.2 hj.1 h⟩
    have hB := maximal_rank D hm
    have hI := D.mono (Set.subset_univ I)
    have hne := mt (maximal_of_full D hi) hn
    exact augment D hi (by omega)
  have hcaug {I J : Set α} (hi : Good D I) (hj : Good D J)
      (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, Good D (insert e I) := by
    apply augment D hi
    change D.r I = I.ncard at hi
    change D.r J = J.ncard at hj
    omega
  let A : IndepMatroid α := by
    first
    | apply IndepMatroid.mk (E := (univ : Set α)) (Indep := Good D)
    | refine ⟨univ, Good D, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | exact h0
      | solve | intros; apply good_subset D <;> assumption
      | solve | intros; apply haug <;> assumption
      | solve | intros; apply hcaug <;> assumption
      | solve | intros; apply extendIn <;> assumption
      | solve | intros; trivial
      | solve
        | intros
          obtain ⟨J, hJ, hm⟩ := extendIn (Good D) _ _ (by assumption) (by assumption)
          refine ⟨J, ?_⟩
          unfold Maximal at *
          grind
      | solve
        | intro X hXE
          have hfin := Set.toFinite X
          exact?
  refine ⟨A.matroid, rfl, ?_⟩
  intro I
  first
  | rfl
  | change A.matroid.Indep I ↔ A.Indep I
    exact?

private theorem actual_rank (D : RankData α) (M : Matroid α) (hE : M.E = univ)
    (ind : ∀ I, M.Indep I ↔ Good D I) (X : Set α) : M.eRk X = (D.r X : ℕ∞) := by
  have hX : X ⊆ M.E := hE.symm ▸ Set.subset_univ X
  obtain ⟨I, hb⟩ : ∃ I, M.IsBasis I X := by
    first | exact M.exists_isBasis X hX | exact M.exists_isBasis X | exact?
  have hi := (ind I).mp hb.indep
  have hm : Maximal (fun J => Good D J ∧ J ⊆ X) I := by
    refine ⟨⟨hi, hb.subset⟩, ?_⟩
    intro J hj hIJ
    have hJ := (ind J).mpr hj.1
    have hs := hj.2
    first
    | exact hb.1.2 ⟨hJ, hs⟩ hIJ
    | exact hb.2 ⟨hJ, hs⟩ hIJ
    | exact hb.maximal.2 ⟨hJ, hs⟩ hIJ
    | exact hb.isBasis'.2 ⟨hJ, hs⟩ hIJ
    | exact (hb.eq_of_subset_indep hJ hIJ hs).ge
    | exact (hb.eq_of_subset_indep hJ hIJ hs).le
    | have he : I = J := by exact?
      exact he.ge
    | unfold Matroid.IsBasis at hb
      grind [Maximal]
  have hcard : D.r X = I.ncard :=
    (maximal_rank D hm).symm.trans (show D.r I = I.ncard from hi)
  rw [hcard, cast_card, hb.encard_eq_eRk]

private theorem insert_criterion (D : RankData α) (M : Matroid α) (hE : M.E = univ)
    (hr : ∀ S, M.eRk S = (D.r S : ℕ∞)) (X : Set α) (e : α) :
    D.r (insert e X) = D.r X ↔ e ∈ M.closure X := by
  have heE : e ∈ M.E := hE.symm ▸ Set.mem_univ e
  have hX : X ⊆ M.E := hE.symm ▸ Set.subset_univ X
  have hc : D.r (insert e X) = D.r X ↔ M.eRk (insert e X) = M.eRk X := by
    constructor
    · intro h
      rw [hr, hr, h]
    · intro h
      rw [hr, hr] at h
      exact_mod_cast h
  apply hc.trans
  have hfinite : M.eRk X ≠ ⊤ := by simp [hr]
  have hsub : X ⊆ M.closure X := by
    first | exact M.subset_closure X hX | exact M.subset_closure X | exact?
  by_cases he : e ∈ M.closure X
  · apply iff_of_true _ he
    first
    | exact?
    | have h₁ := M.eRk_mono (Set.insert_subset he hsub)
      have h₂ := M.eRk_mono (Set.subset_insert e X)
      have h₃ : M.eRk (M.closure X) = M.eRk X := by first | solve | simp | exact?
      exact le_antisymm (h₁.trans_eq h₃) h₂
  · apply iff_of_false _ he
    have heX : e ∉ X := fun h => he (hsub h)
    have hd : e ∈ M.E \ M.closure X := ⟨heE, he⟩
    have hs : M.eRk (insert e X) = M.eRk X + 1 := by
      first
      | exact?
      | obtain ⟨I, hb⟩ : ∃ I, M.IsBasis I X := by
          first | exact M.exists_isBasis X hX | exact M.exists_isBasis X | exact?
        have hci : M.closure I = M.closure X := by
          first | exact hb.closure_eq_closure | exact?
        have hni : e ∉ M.closure I := hci.symm ▸ he
        have heI : e ∉ I := fun h => heX (hb.subset h)
        have hb' : M.IsBasis (insert e I) (insert e X) := by exact?
        simp only [← hb'.encard_eq_eRk, ← hb.encard_eq_eRk, ← cast_card (insert e I),
          ← cast_card I, card_insert heI, Nat.cast_add, Nat.cast_one]
    intro h
    rw [h, hr] at hs
    have hbad : D.r X = D.r X + 1 := by exact_mod_cast hs
    omega

private theorem realization (D : RankData α) :
    ∃ M : Matroid α, M.E = univ ∧ (∀ S, M.eRk S = (D.r S : ℕ∞)) ∧
      ∀ S, M.IsFlat S ↔ D.cl S = S := by
  obtain ⟨M, hE, hi⟩ := matroid_exists D
  have hr := actual_rank D M hE hi
  refine ⟨M, hE, hr, ?_⟩
  intro S
  have hs : S ⊆ D.cl S := (D.interval (Subset.rfl : S ⊆ S)).mp rfl
  have hcl : M.closure S = D.cl S := by
    ext e
    rw [← insert_criterion D M hE hr, D.interval (Set.subset_insert e S)]
    exact ⟨fun h => h (Set.mem_insert e S), fun h => Set.insert_subset h hs⟩
  rw [← hcl]
  exact Matroid.isFlat_iff_closure_eq

end RankConstruction

/-- The ambient product lattice and its points, using lines as intrinsic
projective coordinates. -/
abbrev Box (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

abbrev Ground (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {L : Submodule F (K × K) // Module.finrank F L = 1} ⊕ K

abbrev Code (K : Type*) := K × K × K × K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def weight (x : Box F K) := Module.finrank F x.1 + x.2.ncard

private def atomBox : Ground F K → Box F K
  | .inl L => (L.1, ∅)
  | .inr a => (⊥, {a})

def points (x : Box F K) : Set (Ground F K) := {a | atomBox a ≤ x}

private def boxSpan (S : Set (Ground F K)) : Box F K := ⨆ a : S, atomBox a.val

private theorem span_le {S : Set (Ground F K)} {x : Box F K} :
    boxSpan S ≤ x ↔ S ⊆ points x :=
  ⟨fun h a ha => (le_iSup (fun b : S => atomBox b.val) ⟨a, ha⟩).trans h,
   fun h => iSup_le fun a => h a.2⟩

private theorem span_self (S : Set (Ground F K)) : S ⊆ points (boxSpan S) :=
  span_le.mp le_rfl

private theorem span_mono {I J : Set (Ground F K)} (h : I ⊆ J) :
    boxSpan I ≤ boxSpan J := span_le.mpr (h.trans (span_self J))

private theorem span_points (x : Box F K) : boxSpan (points x) = x := by
  apply le_antisymm (span_le.mpr Subset.rfl)
  constructor
  · intro v hv
    by_cases hz : v = 0
    · exact hz ▸ (boxSpan (points x)).1.zero_mem
    let L := Submodule.span F ({v} : Set (K × K))
    have hd : Module.finrank F L = 1 := by
      first | exact finrank_span_singleton F hz | exact finrank_span_singleton hz | exact?
    let a : Ground F K := .inl ⟨L, hd⟩
    have ha : a ∈ points x :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    have h : atomBox a ≤ boxSpan (points x) := span_self _ ha
    exact h.1 (Submodule.subset_span (Set.mem_singleton v))
  · intro a ha
    have h : (Sum.inr a : Ground F K) ∈ points x :=
      ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩
    exact (show atomBox (Sum.inr a : Ground F K) ≤ boxSpan (points x) from
      span_self _ h).2 (Set.mem_singleton a)

private theorem span_insert (S : Set (Ground F K)) (e : Ground F K) :
    boxSpan (insert e S) = atomBox e ⊔ boxSpan S := by
  apply le_antisymm
  · apply span_le.mpr
    exact Set.insert_subset (show atomBox e ≤ _ from le_sup_left)
      (fun a ha => (show atomBox a ≤ boxSpan S from span_self S ha).trans le_sup_right)
  · exact sup_le (span_self _ (Set.mem_insert e S)) (span_mono (Set.subset_insert e S))

private theorem weight_step [FiniteDimensional F K] [Finite K]
    (x : Box F K) (e : Ground F K) : weight (atomBox e ⊔ x) ≤ weight x + 1 := by
  cases e with
  | inl L =>
    change Module.finrank F ↥(L.1 ⊔ x.1) + (∅ ∪ x.2).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.empty_union]
    have h := Submodule.finrank_sup_add_finrank_inf_eq L.1 x.1
    rw [L.2] at h
    omega
  | inr a =>
    change Module.finrank F ↥(⊥ ⊔ x.1) + (insert a x.2).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    have hb : (⊥ : Submodule F (K × K)) ⊔ x.1 = x.1 :=
      le_antisymm (sup_le bot_le le_rfl) le_sup_right
    rw [hb]
    by_cases h : a ∈ x.2
    · rw [Set.insert_eq_of_mem h]; omega
    · rw [card_insert h]; omega

private theorem weight_strict [FiniteDimensional F K] [Finite K] :
    StrictMono (weight (F := F) (K := K)) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ⊆ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold weight
    omega
  · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold weight
    omega

def value (q : ℕ) (c : Code K) (x : K) :=
  c.2.1 * x + c.2.2.1 * x ^ q + c.2.2.2 * x ^ (q ^ 2) + c.1 * x ^ (q ^ 3)

variable (F K) [Fintype F]

def block (c : Code K) : Box F K :=
  (Submodule.span F {z : K × K | z.2 = value (Fintype.card F) c z.1}, {c.1})

def caught (x : Box F K) : Prop := ∃ c, x ≤ block F K c

def generators (x : Box F K) : Prop :=
  weight x < 4 ∨ (weight x = 4 ∧ ¬ caught F K x) ∨ ∃ c, x = block F K c

def hull (x : Box F K) : Box F K := sInf {z | generators F K z ∧ x ≤ z}

abbrev Flat := {x : Box F K // hull F K x = x}

def flatRank (x : Flat F K) : ℕ :=
  if x.val = ⊤ then 5 else min 4 (weight x.val)

/-- Inside a block the rank is capped at four; everywhere else it is
capped at five. This is defined on arbitrary spans, not just fixed points. -/
private def score (x : Box F K) :=
  if caught F K x then min 4 (weight x) else min 5 (weight x)

variable {F K}

private theorem extensive (x : Box F K) : x ≤ hull F K x := le_sInf fun _ h => h.2

private theorem hull_le {x z : Box F K} (hz : generators F K z) (h : x ≤ z) :
    hull F K x ≤ z := sInf_le (show z ∈ {y | generators F K y ∧ x ≤ y} from ⟨hz,h⟩)

private theorem fixed {x : Box F K} (hx : generators F K x) : hull F K x = x :=
  le_antisymm (hull_le hx le_rfl) (extensive x)

private theorem caught_down {x y : Box F K} (h : x ≤ y) :
    caught F K y → caught F K x := fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩

private theorem add_p_power (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

private def wordMap (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (c : Code K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (i : ℕ) :
      (x + y) ^ (q ^ i) = x ^ (q ^ i) + y ^ (q ^ i) := by
    rw [show q = p ^ n from hq, ← pow_mul]
    exact add_p_power p (n * i) x y
  refine { toFun := value q c, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x + y) ^ q = x ^ q + y ^ q := by simpa only [pow_one] using ha x y 1
    unfold value
    rw [h₁, ha x y 2, ha x y 3]
    ring
  · intro t x
    have ht (i : ℕ) : t ^ (q ^ i) = t := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ q i, pow_mul, ih]
        exact FiniteField.pow_card t
    have hk (i : ℕ) : (algebraMap F K t) ^ (q ^ i) = algebraMap F K t := by
      simpa only [map_pow] using congrArg (algebraMap F K) (ht i)
    have h₁ : (algebraMap F K t) ^ q = algebraMap F K t := by
      simpa only [pow_one] using hk 1
    change value q c (t • x) = t • value q c x
    simp only [value, Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graphSpace (f : K →ₗ[F] K) : Submodule F (K × K) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := by
    rintro ⟨x,s⟩ ⟨y,t⟩ hs ht
    change s = f x at hs
    change t = f y at ht
    change s + t = f (x + y)
    rw [hs, ht, map_add]
  smul_mem' := by
    rintro t ⟨x,s⟩ hs
    change s = f x at hs
    change t • s = f (t • x)
    rw [hs, map_smul]

private theorem graph_value (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (c : Code K) {z : K × K} (hz : z ∈ (block F K c).1) :
    z.2 = value (Fintype.card F) c z.1 := by
  let f := wordMap p n hq c
  have h : (block F K c).1 ≤ graphSpace f :=
    Submodule.span_le.mpr (fun _ h => h)
  exact h hz

open Polynomial in
private def poly (q : ℕ) (c : Code K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q ^ 2) c.2.2.2 + monomial (q ^ 3) c.1

private theorem eval_poly (q : ℕ) (c : Code K) (x : K) :
    (poly q c).eval x = value q c x := by simp [poly, value, Polynomial.eval_monomial]

private theorem poly_inj {q : ℕ} (hq : 1 < q) :
    Function.Injective (poly (K := K) q) := by
  have h₂ : q < q ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hq (by decide : 1 < 2)
  have h₃ : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq (by decide)
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have h₂₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have H (m : ℕ) := congrArg (fun P : Polynomial K => P.coeff m) h
  have ha := H (q ^ 3)
  have hu := H 1
  have hv := H q
  have hw := H (q ^ 2)
  simp [poly, Polynomial.coeff_monomial, hq.ne, hq.ne', h₂.ne, h₂.ne',
    h₃.ne, h₃.ne', h₁₂.ne, h₁₃.ne, h₂₃.ne, h₂₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q ^ 2 ≤ D)
    (h₄ : q ^ 3 ≤ D ∨ c.1 = d.1) :
    (poly q c - poly q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1n := (lt_of_le_of_lt h₁ hn).ne
  have hqn := (lt_of_le_of_lt h₂ hn).ne
  have h2n := (lt_of_le_of_lt h₃ hn).ne
  rcases h₄ with h | h
  · have h3n := (lt_of_le_of_lt h hn).ne
    simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h3n]
  · simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h]

variable [Fintype K] [FiniteDimensional F K]

/-- Sharing the tag cancels the highest coefficient. Thus the extra
auxiliary point never lets two distinct blocks share weight four. -/
private theorem unique_block (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    {x : Box F K} (hx : 4 ≤ weight x) {c d : Code K}
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : c = d := by
  classical
  by_contra hn
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  have h₂ : q < q ^ 2 := by
    simpa only [pow_one] using Nat.pow_lt_pow_right hq' (by decide : 1 < 2)
  have h₃ : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right hq' (by decide)
  let P := poly q c - poly q d
  have hP : P ≠ 0 := sub_ne_zero.mpr (fun h => hn (poly_inj hq' h))
  let f (z : x.1) := z.val.1
  have hcv (z : x.1) : z.val.2 = value q c (f z) := graph_value p n hq c (hc.1 z.2)
  have hdv (z : x.1) : z.val.2 = value q d (f z) := graph_value p n hq d (hd.1 z.2)
  have hf : Function.Injective f := by
    intro z t ht
    exact Subtype.ext (Prod.ext ht ((hcv z).trans ((congrArg (value q c) ht).trans (hcv t).symm)))
  let s := Finset.univ.image f
  have hs : s ⊆ P.roots.toFinset := by
    intro a ha
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hP).mpr
    change (poly q c - poly q d).eval (f z) = 0
    rw [Polynomial.eval_sub, eval_poly, eval_poly, ← hcv z, ← hdv z, sub_self]
  have lb : q ^ Module.finrank F x.1 ≤ P.natDegree := calc
    _ = s.card := by
      rw [show s = Finset.univ.image f from rfl, Finset.card_image_of_injective _ hf,
        Finset.card_univ]
      exact Module.card_eq_pow_finrank.symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
  change 4 ≤ Module.finrank F x.1 + x.2.ncard at hx
  have ha : x.2 ⊆ ({c.1} : Set K) := hc.2
  by_cases he : c.1 = d.1
  · have hcard := Set.ncard_le_ncard ha
    rw [Set.ncard_singleton] at hcard
    have hu : P.natDegree ≤ q ^ 2 :=
      diff_degree (by omega) h₂.le le_rfl (Or.inr he)
    exact (not_lt_of_ge (lb.trans hu))
      (Nat.pow_lt_pow_right hq' (by omega : 2 < Module.finrank F x.1))
  · have hempty : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro a h
      exact he ((show a = c.1 from ha h).symm.trans (show a = d.1 from hd.2 h))
    rw [hempty, Set.ncard_empty, Nat.add_zero] at hx
    have hu : P.natDegree ≤ q ^ 3 :=
      diff_degree (by omega) (by omega) h₃.le (Or.inl le_rfl)
    exact (not_lt_of_ge (lb.trans hu))
      (Nat.pow_lt_pow_right hq' (by omega : 3 < Module.finrank F x.1))

private theorem hull_block (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    {x : Box F K} (hx : 4 ≤ weight x) {c : Code K} (hc : x ≤ block F K c) :
    hull F K x = block F K c := by
  apply le_antisymm (hull_le (Or.inr (Or.inr ⟨c,rfl⟩)) hc)
  apply le_sInf
  rintro y ⟨hy,hxy⟩
  have hm := weight_strict.monotone hxy
  rcases hy with hl | ⟨h4,hn⟩ | ⟨d,rfl⟩
  · omega
  · by_cases he : x = y
    · exact (hn ⟨c, he ▸ hc⟩).elim
    · have := weight_strict (lt_of_le_of_ne hxy he)
      omega
  · rw [unique_block p n hq hx hc hxy]

private theorem hull_large {x : Box F K} (hx : 4 < weight x) (hn : ¬ caught F K x) :
    hull F K x = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro z ⟨hz,hxz⟩
  have hm := weight_strict.monotone hxz
  rcases hz with h | ⟨h,_⟩ | ⟨c,rfl⟩
  · omega
  · omega
  · exact (hn ⟨c,hxz⟩).elim

private theorem score_mono : Monotone (score F K) := by
  intro x y h
  have hm := weight_strict.monotone h
  have hc := caught_down h
  unfold score
  split <;> split <;> first | omega | contradiction | tauto

private theorem score_interval (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    {x y : Box F K} (h : x ≤ y) :
    score F K y = score F K x ↔ y ≤ hull F K x := by
  by_cases he : x = y
  · subst y
    exact ⟨fun _ => extensive x, fun _ => rfl⟩
  have hl := lt_of_le_of_ne h he
  have hw := weight_strict hl
  by_cases hlo : weight x < 4
  · rw [fixed (show generators F K x from Or.inl hlo)]
    have hs : score F K x < score F K y := by unfold score; split <;> split <;> omega
    exact ⟨fun hh => (hs.ne' hh).elim, fun hh => (hl.not_ge hh).elim⟩
  by_cases hcx : caught F K x
  · obtain ⟨c,hc⟩ := hcx
    have hcx' : caught F K x := ⟨c,hc⟩
    rw [hull_block p n hq (by omega) hc]
    by_cases hcy : caught F K y
    · obtain ⟨d,hd⟩ := hcy
      have hcd := unique_block p n hq (by omega : 4 ≤ weight x) hc (h.trans hd)
      subst d
      have hy : caught F K y := ⟨c,hd⟩
      exact ⟨fun _ => hd, fun _ => by simp only [score, if_pos hcx', if_pos hy]; omega⟩
    · exact ⟨fun hh => by simp only [score, if_neg hcy, if_pos hcx'] at hh; omega,
        fun hh => (hcy ⟨c,hh⟩).elim⟩
  · have hcy : ¬ caught F K y := fun hh => hcx (caught_down h hh)
    by_cases h4 : weight x = 4
    · rw [fixed (show generators F K x from Or.inr (Or.inl ⟨h4,hcx⟩))]
      exact ⟨fun hh => by simp only [score, if_neg hcx, if_neg hcy] at hh; omega,
        fun hh => (hl.not_ge hh).elim⟩
    · rw [hull_large (by omega) hcx]
      exact ⟨fun _ => le_top, fun _ => by simp only [score, if_neg hcx, if_neg hcy]; omega⟩

private def data (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    RankData (Ground F K) where
  r S := score F K (boxSpan S)
  cl S := points (hull F K (boxSpan S))
  zero := by
    have h : boxSpan (∅ : Set (Ground F K)) = ⊥ :=
      bot_unique (span_le.mpr (Set.empty_subset _))
    have hb : weight (⊥ : Box F K) = 0 := by
      change Module.finrank F ↥(⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
      simp
    rw [h]
    simp [score, hb]
  mono := fun _ _ h => score_mono (span_mono h)
  step S e := by
    rw [span_insert]
    have hw := weight_step (boxSpan S) e
    unfold score
    split <;> split <;> omega
  interval h := (score_interval p n hq (span_mono h)).trans span_le

private theorem top_score (hd : Module.finrank F K = 4) :
    score F K (⊤ : Box F K) = 5 := by
  have hn : ¬ caught F K (⊤ : Box F K) := by
    rintro ⟨c,hc⟩
    obtain ⟨a,ha⟩ := exists_ne c.1
    exact ha (hc.2 (Set.mem_univ a))
  have ht : Module.finrank F (⊤ : Box F K).1 = 8 := by
    change Module.finrank F (⊤ : Submodule F (K × K)) = 8
    simp [Module.finrank_prod, hd]
  rw [score, if_neg hn, weight, ht]
  omega

private theorem score_fixed (hd : Module.finrank F K = 4) (x : Flat F K) :
    score F K x.1 = flatRank F K x := by
  by_cases ht : x.1 = ⊤
  · rw [flatRank, if_pos ht, ht, top_score hd]
  rw [flatRank, if_neg ht]
  by_cases hc : caught F K x.1
  · simp only [score, if_pos hc]
  have hw : weight x.1 ≤ 4 := by
    by_contra! h
    exact ht (x.2.symm.trans (hull_large h hc))
  rw [score, if_neg hc]
  omega

private instance finiteSubs : Finite (Submodule F (K × K)) :=
  Finite.of_injective (fun U : Submodule F (K × K) => (U : Set (K × K))) SetLike.coe_injective

theorem _root_.family_is_matroid (hd : Module.finrank F K = 4)
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    ∃ M : Matroid (Ground F K), M.E = univ ∧ M.eRk M.E = 5 ∧
      ∃ φ : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        (∀ x, (φ x).val = points x.val) ∧
        (∀ x, M.eRk (φ x).val = (flatRank F K x : ℕ∞)) := by
  let D := data (K := K) p n hq
  obtain ⟨M,hE,hr,hf⟩ := realization D
  have htop : points (⊤ : Box F K) = univ := by
    apply Set.eq_univ_of_forall
    intro a
    change atomBox a ≤ (⊤ : Box F K)
    exact le_top
  have hspan : boxSpan (univ : Set (Ground F K)) = ⊤ := htop ▸ span_points (⊤ : Box F K)
  refine ⟨M, hE, ?_, ?_⟩
  · rw [hE, hr]
    change (score F K (boxSpan univ) : ℕ∞) = 5
    rw [hspan, top_score hd]
  have fwd (x : Flat F K) : M.IsFlat (points x.1) := by
    apply (hf _).mpr
    change points (hull F K (boxSpan (points x.1))) = points x.1
    rw [span_points, x.2]
  have back (S : Set (Ground F K)) (hs : M.IsFlat S) :
      points (hull F K (boxSpan S)) = S := (hf S).mp hs
  let φ : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S} :=
    { toFun := fun x => ⟨points x.1, fwd x⟩
      invFun := fun S => ⟨boxSpan S.1, by
        simpa only [span_points] using congrArg boxSpan (back S.1 S.2)⟩
      left_inv := fun x => Subtype.ext (span_points x.1)
      right_inv := fun S => Subtype.ext (by
        have he : hull F K (boxSpan S.1) = boxSpan S.1 := by
          simpa only [span_points] using congrArg boxSpan (back S.1 S.2)
        simpa only [he] using back S.1 S.2)
      map_rel_iff' := by
        intro x y
        change points x.1 ⊆ points y.1 ↔ x.1 ≤ y.1
        rw [← span_le, span_points] }
  refine ⟨φ, fun _ => rfl, ?_⟩
  intro x
  rw [hr]
  change (score F K (boxSpan (points x.1)) : ℕ∞) = (flatRank F K x : ℕ∞)
  rw [span_points, score_fixed hd]

end StageThreeMatroid

#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage-3 flats with the flats of a rank-five Mathlib matroid on the projective and auxiliary points, preserving inclusion and every flag rank. This revision was not recompiled here.
