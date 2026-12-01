```lean
import Mathlib

noncomputable section

open Set
open scoped Classical

namespace StageThreeMatroid

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

private structure RankData (α : Type*) where
  r : Set α → ℕ
  zero : r ∅ = 0
  mono : Monotone r
  step : ∀ S a, r (insert a S) ≤ r S + 1
  persist : ∀ {S T : Set α} {a}, S ⊆ T → r (insert a S) = r S →
    r (insert a T) = r T

section RankConstruction

variable {α : Type*} [Fintype α]

private theorem nc_insert {S : Set α} {a : α} (ha : a ∉ S) :
    (insert a S).ncard = S.ncard + 1 :=
  Set.ncard_insert_of_notMem ha

private theorem insert_union_fin (s : Finset α) (a : α) (X : Set α) :
    ((↑(insert a s) : Set α) ∪ X) = insert a ((s : Set α) ∪ X) := by
  ext b
  simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff]
  tauto

private def Good (d : RankData α) (I : Set α) := d.r I = I.ncard

private theorem budget (d : RankData α) {I X : Set α} (hIX : I ⊆ X) :
    d.r X + I.ncard ≤ d.r I + X.ncard := by
  have aux (s : Finset α) :
      d.r ((s : Set α) ∪ I) + I.ncard ≤ d.r I + ((s : Set α) ∪ I).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [insert_union_fin]
      by_cases h : a ∈ (s : Set α) ∪ I
      · simpa only [Set.insert_eq_of_mem h] using ih
      · rw [nc_insert h]
        have := d.step ((s : Set α) ∪ I) a
        omega
  have e : X ∪ I = X :=
    le_antisymm (Set.union_subset (fun _ h => h) hIX) Set.subset_union_left
  simpa [e] using aux X.toFinset

private theorem good_down (d : RankData α) {I J : Set α}
    (hj : Good d J) (h : I ⊆ J) : Good d I := by
  have h₁ := budget d h
  have h₂ := budget d (Set.empty_subset I)
  change d.r J = J.ncard at hj
  change d.r I = I.ncard
  rw [d.zero, Set.ncard_empty] at h₂
  omega

private theorem gain (d : RankData α) {I J : Set α} (hlt : d.r I < d.r J) :
    ∃ a ∈ J, d.r I < d.r (insert a I) := by
  by_contra! h
  have aux (s : Finset α) (hs : (s : Set α) ⊆ J) :
      d.r ((s : Set α) ∪ I) = d.r I := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have haJ : a ∈ J := hs (Finset.mem_insert_self _ _)
      have hsJ : (s : Set α) ⊆ J := fun _ hz => hs (Finset.mem_insert_of_mem hz)
      rw [insert_union_fin, d.persist (Set.subset_union_right (s := (s : Set α)))
        (le_antisymm (h a haJ) (d.mono (Set.subset_insert a I))), ih hsJ]
  have he : d.r (J ∪ I) = d.r I := by
    simpa using aux J.toFinset (by simp)
  have hm := d.mono (show J ⊆ J ∪ I from Set.subset_union_left)
  omega

private theorem good_gain (d : RankData α) {I : Set α} {a : α}
    (hi : Good d I) (h : d.r I < d.r (insert a I)) :
    a ∉ I ∧ Good d (insert a I) := by
  have hn : a ∉ I := fun ha => by simpa [Set.insert_eq_of_mem ha] using h
  refine ⟨hn, ?_⟩
  change d.r (insert a I) = (insert a I).ncard
  rw [nc_insert hn, ← (show d.r I = I.ncard from hi)]
  have := d.step I a
  omega

private theorem fillSet (d : RankData α) {I X : Set α}
    (hi : Good d I) (hix : I ⊆ X) :
    ∃ J, I ⊆ J ∧ J ⊆ X ∧ Good d J ∧ d.r J = d.r X := by
  by_cases h : d.r I = d.r X
  · exact ⟨I, fun _ h => h, hix, hi, h⟩
  have hlt := lt_of_le_of_ne (d.mono hix) h
  obtain ⟨a, ha, hg⟩ := gain d hlt
  have hs : insert a I ⊆ X := Set.insert_subset ha hix
  have hm := d.mono hs
  obtain ⟨J, hIJ, hJX, hJ, hr⟩ := fillSet d (good_gain d hi hg).2 hs
  exact ⟨J, (Set.subset_insert a I).trans hIJ, hJX, hJ, hr⟩
termination_by d.r X - d.r I
decreasing_by omega

private theorem saturated (d : RankData α) {B X J : Set α}
    (hb : Good d B) (hr : d.r B = d.r X)
    (hj : Good d J) (hle : B ⊆ J) (hJX : J ⊆ X) : J = B := by
  by_contra hn
  have hc := Set.ncard_lt_ncard (lt_of_le_of_ne hle (Ne.symm hn)) (Set.toFinite _)
  have hm := d.mono hJX
  change d.r B = B.ncard at hb
  change d.r J = J.ncard at hj
  omega

private theorem realize (d : RankData α) :
    ∃ M : Matroid α, M.E = univ ∧ ∀ X, M.eRk X = (d.r X : ENat) := by
  classical
  have h0 : Good d ∅ := by simp [Good, d.zero]
  have aug {I J : Set α} (hi : Good d I) (hj : Good d J)
      (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, Good d (insert e I) := by
    have h : d.r I < d.r J := by
      simpa only [show d.r I = I.ncard from hi, show d.r J = J.ncard from hj] using hlt
    obtain ⟨a, ha, he⟩ := gain d h
    obtain ⟨hn, hh⟩ := good_gain d hi he
    exact ⟨a, ⟨ha, hn⟩, hh⟩
  have maxima (X : Set α) : Matroid.ExistsMaximalSubsetProperty (Good d) X := by
    have hfinite := Set.toFinite X
    first
    | unfold Matroid.ExistsMaximalSubsetProperty
      intro I
      intros
      obtain ⟨J,hIJ,hJX,hJ,hr⟩ := fillSet d (I := I) (X := X)
        (by first | assumption | tauto) (by first | assumption | tauto)
      have back {Y : Set α} (hy : Good d Y) (hle : J ⊆ Y) (hYX : Y ⊆ X) :
          Y ⊆ J := (saturated d hJ hr hy hle hYX).le
      refine ⟨J, ?_⟩
      first
      | exact ⟨hIJ, ⟨hJ,hJX⟩, fun _ h hle => back h.1 hle h.2⟩
      | exact ⟨hIJ, ⟨hJX,hJ⟩, fun _ h hle => back h.2 hle h.1⟩
      | simp only [Maximal, Set.mem_setOf_eq] <;> grind
    | exact?
  have maxGround {B : Set α} :
      Maximal (Good d) B ↔ Good d B ∧ d.r B = d.r univ := by
    constructor
    · intro h
      obtain ⟨J,hBJ,_,hJ,hr⟩ := fillSet d h.1 (Set.subset_univ B)
      have hJB : J ⊆ B := by apply h.2 <;> assumption
      exact ⟨h.1, (congrArg d.r (le_antisymm hBJ hJB)).trans hr⟩
    · rintro ⟨hb,hr⟩
      exact ⟨hb, fun _ hj hle => (saturated d hb hr hj hle (Set.subset_univ _)).le⟩
  have augMax {I B : Set α} (hi : Good d I) (hn : ¬ Maximal (Good d) I)
      (hb : Maximal (Good d) B) : ∃ e ∈ B \ I, Good d (insert e I) := by
    obtain ⟨hB,hr⟩ := maxGround.mp hb
    have hne : d.r I ≠ d.r univ := fun h => hn (maxGround.mpr ⟨hi,h⟩)
    have hlt := lt_of_le_of_ne (d.mono (Set.subset_univ I)) hne
    apply aug hi hB
    change d.r B = B.ncard at hB
    change d.r I = I.ncard at hi
    omega
  let N : IndepMatroid α := by
    fconstructor
    case E => exact univ
    case Indep => exact Good d
    all_goals first
      | exact h0
      | exact fun X _ => maxima X
      | exact fun _ => maxima _
      | solve | intros; exact maxima _
      | solve | intros; apply good_down d <;> assumption
      | solve | intros; apply augMax <;> assumption
      | solve | intros; apply aug <;> assumption
      | solve | intros; exact Set.subset_univ _
  let M := N.matroid
  have hE : M.E = univ := rfl
  have indep (I : Set α) : M.Indep I ↔ Good d I := by
    first | exact Iff.rfl | exact N.matroid_indep_iff
  refine ⟨M,hE,?_⟩
  intro X
  obtain ⟨J,_,hJX,hJ,hr⟩ := fillSet d h0 (Set.empty_subset X)
  have hXE : X ⊆ M.E := hE.symm ▸ Set.subset_univ X
  have hi := (indep J).2 hJ
  have uniq {T : Set α} (ht : M.Indep T) (hle : J ⊆ T) (hx : T ⊆ X) :
      T = J := saturated d hJ hr ((indep T).1 ht) hle hx
  have hm : Maximal (fun T => M.Indep T ∧ T ⊆ X) J :=
    ⟨⟨hi,hJX⟩, fun _ h hle => (uniq h.1 hle h.2).le⟩
  have hb : M.IsBasis J X := by
    first
    | exact ⟨hm,hXE⟩
    | exact ⟨hXE,hm⟩
    | exact hm
    | exact ⟨hi,hJX,fun _ h₁ h₂ h₃ => by
        first | exact uniq h₁ h₂ h₃ | exact (uniq h₁ h₂ h₃).symm
              | exact (uniq h₁ h₂ h₃).le, hXE⟩
    | exact?
  have hc : M.eRk X = J.encard := by
    first | exact hb.encard_eq_eRk.symm | exact hb.eRk_eq_encard | exact? | symm; exact?
  have hjf := Set.toFinite J
  have hnc : (J.ncard : ENat) = J.encard := by
    first | exact hjf.cast_ncard_eq | solve | simp | exact?
  rw [hc, ← hnc, ← (show d.r J = J.ncard from hJ), hr]

private theorem closure_test (M : Matroid α) (hE : M.E = univ)
    (r : Set α → ℕ) (hr : ∀ S, M.eRk S = (r S : ENat)) (X : Set α) (a : α) :
    a ∈ M.closure X ↔ r (insert a X) = r X := by
  have ha : a ∈ M.E := hE.symm ▸ Set.mem_univ a
  have hx : X ⊆ M.E := hE.symm ▸ Set.subset_univ X
  have hfin : M.IsRkFinite X := Matroid.isRkFinite_set M X
  have key : a ∈ M.closure X ↔ M.eRk (insert a X) = M.eRk X := by
    first
    | exact hfin.mem_closure_iff_eRk_insert_eq ha
    | exact (hfin.eRk_insert_eq_iff_mem_closure ha).symm
    | exact?
    | symm; exact?
    | constructor
      · intro h
        have ce : M.closure (insert a X) = M.closure X :=
          Matroid.closure_insert_eq_of_mem_closure h
        have cl (S : Set α) : M.eRk (M.closure S) = M.eRk S := by
          first | solve | simp | exact?
        exact (cl _).symm.trans ((congrArg M.eRk ce).trans (cl X))
      · intro he
        by_contra hn
        have hd : a ∈ M.E \ M.closure X := ⟨ha,hn⟩
        first
        | have hlt : M.eRk X < M.eRk (insert a X) := by exact?
          exact hlt.ne he.symm
        | have hs : M.eRk (insert a X) = M.eRk X + 1 := by
            first
            | exact M.eRk_insert_eq_add_one hd
            | exact M.eRk_insert_eq_add_one_of_notMem_closure hn ha
            | solve | simp [Matroid.eRk_insert, hd, hn, ha]
            | exact?
          rw [hr, hr] at he hs
          have e₁ : r (insert a X) = r X := by exact_mod_cast he
          have e₂ : r (insert a X) = r X + 1 := by exact_mod_cast hs
          omega
  simpa only [hr, Nat.cast_inj] using key

end RankConstruction

abbrev Box (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

abbrev Code (K : Type*) := K × K × K × K

def value {K : Type*} [Field K] (q : ℕ) (c : Code K) (x : K) : K :=
  c.2.1 * x + c.2.2.1 * x ^ q + c.2.2.2 * x ^ (q ^ 2) + c.1 * x ^ (q ^ 3)

variable (F K : Type*) [Field F] [Field K] [Algebra F K]

def weight (x : Box F K) : ℕ := Module.finrank F x.1 + x.2.ncard

variable [Fintype F]

def block (c : Code K) : Box F K :=
  (Submodule.span F {z : K × K | z.2 = value (Fintype.card F) c z.1}, {c.1})

def Captured (x : Box F K) : Prop := ∃ c, x ≤ block F K c

def generators : Set (Box F K) :=
  {x | weight F K x < 4 ∨ (weight F K x = 4 ∧ ¬ Captured F K x) ∨
    ∃ c, x = block F K c}

def hull (x : Box F K) : Box F K :=
  sInf {y | y ∈ generators F K ∧ x ≤ y}

abbrev Flat := {x : Box F K // hull F K x = x}

def flatRank (x : Flat F K) : ℕ :=
  if x.val = ⊤ then 5 else min 4 (weight F K x.val)

private theorem leHull (x : Box F K) : x ≤ hull F K x :=
  le_sInf fun _ hy => hy.2

private theorem hullLe {x y : Box F K} (hg : y ∈ generators F K) (h : x ≤ y) :
    hull F K x ≤ y :=
  sInf_le (show y ∈ {z | z ∈ generators F K ∧ x ≤ z} from ⟨hg,h⟩)

private theorem hullMono : Monotone (hull F K) :=
  fun _ _ h => le_sInf fun _ hz => hullLe F K hz.1 (h.trans hz.2)

private theorem hullIdem (x : Box F K) : hull F K (hull F K x) = hull F K x :=
  le_antisymm (le_sInf fun _ hz => hullLe F K hz.1 (hullLe F K hz.1 hz.2))
    (leHull F K _)

private theorem fixedGen {x : Box F K} (hg : x ∈ generators F K) :
    hull F K x = x := le_antisymm (hullLe F K hg le_rfl) (leHull F K _)

section Separation

open Polynomial

private def poly {K : Type*} [Field K] (q : ℕ) (c : Code K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 + monomial (q ^ 2) c.2.2.2 +
    monomial (q ^ 3) c.1

private theorem powers {q : ℕ} (hq : 1 < q) : q < q ^ 2 ∧ q ^ 2 < q ^ 3 :=
  ⟨by simpa using Nat.pow_lt_pow_right hq (by decide : 1 < 2),
    Nat.pow_lt_pow_right hq (by decide : 2 < 3)⟩

private theorem poly_inj {q : ℕ} (hq : 1 < q) : Function.Injective (poly (K := K) q) := by
  obtain ⟨h₂,h₃⟩ := powers hq
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have hq₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun P : Polynomial K => P.coeff (q ^ 3)) h
  have hu := congrArg (fun P : Polynomial K => P.coeff 1) h
  have hv := congrArg (fun P : Polynomial K => P.coeff q) h
  have hw := congrArg (fun P : Polynomial K => P.coeff (q ^ 2)) h
  simp [poly, Polynomial.coeff_monomial, hq.ne, hq.ne', h₂.ne, h₂.ne',
    h₃.ne, h₃.ne', h₁₂.ne, h₁₃.ne, hq₃.ne, hq₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q ^ 2 ≤ D)
    (h₄ : q ^ 3 ≤ D ∨ c.1 = d.1) : (poly q c - poly q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1n := (lt_of_le_of_lt h₁ hn).ne
  have hqn := (lt_of_le_of_lt h₂ hn).ne
  have h2n := (lt_of_le_of_lt h₃ hn).ne
  rcases h₄ with h | h
  · have h3n := (lt_of_le_of_lt h hn).ne
    simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h3n]
  · simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h]

private theorem root_bound {I : Type*} [Fintype I] {P : Polynomial K} (hp : P ≠ 0)
    (f : I → K) (hf : Function.Injective f) (hz : ∀ i, P.eval (f i) = 0) :
    Fintype.card I ≤ P.natDegree := by
  classical
  let s := (Finset.univ : Finset I).map ⟨f,hf⟩
  have hs : s ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz i))
  calc
    _ = s.card := by simp [s]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _

private theorem add_p_power (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

private def wordMap (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (b : Code K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (j : ℕ) :
      (x+y) ^ (q^j) = x ^ (q^j) + y ^ (q^j) := by
    rw [show q = p^n from hq, ← pow_mul]
    exact add_p_power K p (n*j) x y
  refine { toFun := value q b, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x+y)^q = x^q + y^q := by simpa only [pow_one] using ha x y 1
    simp only [value, h₁, ha x y 2, ha x y 3]
    ring
  · intro c x
    have hc (j : ℕ) : c ^ (q^j) = c := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ q j, pow_mul, ih]
        exact FiniteField.pow_card c
    have hk (j : ℕ) : (algebraMap F K c) ^ (q^j) = algebraMap F K c := by
      simpa only [map_pow] using congrArg (algebraMap F K) (hc j)
    have h₁ : (algebraMap F K c)^q = algebraMap F K c := by
      simpa only [pow_one] using hk 1
    change value q b (c • x) = c • value q b x
    simp only [value, Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graphSpace (f : K →ₗ[F] K) : Submodule F (K × K) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := by
    rintro ⟨x,s⟩ ⟨y,t⟩ hs ht
    change s = f x at hs
    change t = f y at ht
    change s + t = f (x+y)
    rw [hs, ht, map_add]
  smul_mem' := by
    rintro c ⟨x,s⟩ hs
    change s = f x at hs
    change c • s = f (c • x)
    rw [hs, map_smul]

private theorem block_mem (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p^n)
    (c : Code K) {z : K × K} (hz : z ∈ (block F K c).1) :
    z.2 = value (Fintype.card F) c z.1 := by
  let f := wordMap F K p n hq c
  have h : (block F K c).1 ≤ graphSpace F K f :=
    Submodule.span_le.mpr fun _ h => h
  exact h hz

private theorem block_unique [Fintype K] [FiniteDimensional F K]
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p^n)
    (x : Box F K) (hx : 4 ≤ weight F K x) (c d : Code K)
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : c = d := by
  classical
  by_contra hn
  let q := Fintype.card F
  have hQ : 1 < q := Fintype.one_lt_card
  have hP : poly q c - poly q d ≠ 0 :=
    sub_ne_zero.mpr (fun h => hn (poly_inj K hQ h))
  let f (z : x.1) := z.val.1
  have hval (z : x.1) : z.val.2 = value q c (f z) :=
    block_mem F K p n hq c (hc.1 z.2)
  have hf : Function.Injective f := by
    intro z t ht
    exact Subtype.ext (Prod.ext ht ((hval z).trans ((congrArg (value q c) ht).trans (hval t).symm)))
  have heval (b : Code K) (t : K) : (poly q b).eval t = value q b t := by
    simp [poly, value, Polynomial.eval_monomial]
  have hb := root_bound K hP f hf (fun z => by
    rw [Polynomial.eval_sub, heval, heval, sub_eq_zero]
    exact (hval z).symm.trans (block_mem F K p n hq d (hd.1 z.2)))
  have hcard : Fintype.card x.1 = q ^ Module.finrank F x.1 := Module.card_eq_pow_finrank
  rw [hcard] at hb
  obtain ⟨h₂,h₃⟩ := powers hQ
  change 4 ≤ Module.finrank F x.1 + x.2.ncard at hx
  have ha : x.2 ⊆ ({c.1} : Set K) := hc.2
  have ha' : x.2 ⊆ ({d.1} : Set K) := hd.2
  by_cases e : c.1 = d.1
  · have hs := Set.ncard_le_ncard ha
    rw [Set.ncard_singleton] at hs
    have hdeg := diff_degree K (c := c) (d := d) (q := q) (D := q^2)
      (by omega) h₂.le le_rfl (Or.inr e)
    exact (not_lt_of_ge (hb.trans hdeg)) (Nat.pow_lt_pow_right hQ (by omega))
  · have hnil : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact e ((show t = c.1 from ha ht).symm.trans (show t = d.1 from ha' ht))
    rw [hnil, Set.ncard_empty, Nat.add_zero] at hx
    have hdeg := diff_degree K (c := c) (d := d) (q := q) (D := q^3)
      (by omega) (by omega) h₃.le (Or.inl le_rfl)
    exact (not_lt_of_ge (hb.trans hdeg)) (Nat.pow_lt_pow_right hQ (by omega))

end Separation

/- The cap is four inside a block and five elsewhere. Block uniqueness
makes its equal-rank extensions exactly the extensions inside the hull. -/
private def score (x : Box F K) : ℕ :=
  min (weight F K x) (if Captured F K x then 4 else 5)

private theorem cap_down {x y : Box F K} (h : x ≤ y) :
    Captured F K y → Captured F K x :=
  fun ⟨c,hc⟩ => ⟨c,h.trans hc⟩

variable [Fintype K] [FiniteDimensional F K]

private theorem weight_strict : StrictMono (weight F K) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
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

private theorem score_mono : Monotone (score F K) := by
  intro x y h
  apply min_le_min ((weight_strict F K).monotone h)
  by_cases hy : Captured F K y
  · simp [hy, cap_down F K h hy]
  · by_cases hx : Captured F K x <;> simp [hx, hy]

private theorem plateau
    (uniqueB : ∀ x : Box F K, 4 ≤ weight F K x → ∀ c d : Code K,
      x ≤ block F K c → x ≤ block F K d → c = d)
    {x y : Box F K} (hxy : x ≤ y) :
    score F K y = score F K x ↔ y ≤ hull F K x := by
  have hw := (weight_strict F K).monotone hxy
  constructor
  · intro he
    by_cases ee : x = y
    · subst y; exact leHull F K x
    have hs := weight_strict F K (lt_of_le_of_ne hxy ee)
    have hx : 4 ≤ weight F K x := by
      unfold score at he
      split_ifs at he <;> omega
    have hy : 5 ≤ weight F K y := by omega
    apply le_sInf
    rintro g ⟨hg,hxg⟩
    have hwg := (weight_strict F K).monotone hxg
    rcases hg with hlo | ⟨hg4,hng⟩ | ⟨c,rfl⟩
    · omega
    · have ex : x = g := by
        by_contra hn
        have := weight_strict F K (lt_of_le_of_ne hxg hn)
        omega
      subst g
      have hny : ¬ Captured F K y := fun h => hng (cap_down F K hxy h)
      simp only [score, if_neg hng, if_neg hny] at he
      omega
    · have hxC : Captured F K x := ⟨c,hxg⟩
      have hyC : Captured F K y := by
        by_contra hny
        simp only [score, if_pos hxC, if_neg hny] at he
        omega
      obtain ⟨d,hd⟩ := hyC
      simpa only [uniqueB x hx c d hxg (hxy.trans hd)] using hd
  · intro h
    have fixedCase (hg : x ∈ generators F K) : score F K y = score F K x := by
      have hyx : y ≤ x := h.trans_eq (fixedGen F K hg)
      exact congrArg (score F K) (le_antisymm hyx hxy)
    by_cases hl : weight F K x < 4
    · exact fixedCase (Or.inl hl)
    by_cases hc : Captured F K x
    · obtain ⟨c,hc'⟩ := hc
      have hblock : block F K c ∈ generators F K := Or.inr (Or.inr ⟨c,rfl⟩)
      have hyc : Captured F K y := ⟨c,h.trans (hullLe F K hblock hc')⟩
      have hxc : Captured F K x := ⟨c,hc'⟩
      simp only [score, if_pos hxc, if_pos hyc]
      omega
    · by_cases h4 : weight F K x = 4
      · exact fixedCase (Or.inr (Or.inl ⟨h4,hc⟩))
      · have hyc : ¬ Captured F K y := fun h => hc (cap_down F K hxy h)
        simp only [score, if_neg hc, if_neg hyc]
        omega

section Points

abbrev Line := {U : Submodule F (K × K) // Module.finrank F U = 1}
abbrev Ground := Line F K ⊕ K

private instance finiteLines : Finite (Line F K) :=
  Finite.of_injective (fun U : Line F K => (U.1 : Set (K × K)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

def pointBox : Ground F K → Box F K
  | .inl U => (U.val, ∅)
  | .inr a => (⊥, {a})

def points (x : Box F K) : Set (Ground F K) := {a | pointBox F K a ≤ x}

def boxSpan (S : Set (Ground F K)) : Box F K := sSup (pointBox F K '' S)

private theorem member_le {S : Set (Ground F K)} {a : Ground F K} (ha : a ∈ S) :
    pointBox F K a ≤ boxSpan F K S :=
  le_sSup ⟨a,ha,rfl⟩

private theorem span_le {S : Set (Ground F K)} {x : Box F K} :
    boxSpan F K S ≤ x ↔ S ⊆ points F K x := by
  constructor
  · intro h a ha
    exact (member_le F K ha).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨a,ha,rfl⟩
    exact h ha

private theorem span_mono : Monotone (boxSpan F K) := by
  intro S T h
  exact (span_le F K).2 fun _ ha => member_le F K (h ha)

private theorem span_insert (S : Set (Ground F K)) (a : Ground F K) :
    boxSpan F K (insert a S) = boxSpan F K S ⊔ pointBox F K a := by
  apply le_antisymm
  · apply (span_le F K).2
    intro z hz
    change pointBox F K z ≤ boxSpan F K S ⊔ pointBox F K a
    rcases hz with rfl | hz
    · exact le_sup_right
    · exact (member_le F K hz).trans le_sup_left
  · exact sup_le (span_mono F K (Set.subset_insert a S))
      (member_le F K (Set.mem_insert a S))

private theorem span_points (x : Box F K) : boxSpan F K (points F K x) = x := by
  apply le_antisymm ((span_le F K).2 (fun _ h => h))
  constructor
  · intro v hv
    by_cases hz : v = 0
    · subst v; exact (boxSpan F K (points F K x)).1.zero_mem
    let L : Submodule F (K × K) := Submodule.span F {v}
    have hd : Module.finrank F L = 1 := by
      change Module.finrank F ↥(Submodule.span F ({v} : Set (K × K))) = 1
      first | exact finrank_span_singleton F hz | exact finrank_span_singleton hz | exact?
    let a : Ground F K := .inl ⟨L,hd⟩
    have ha : a ∈ points F K x :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    have hL : L ≤ (boxSpan F K (points F K x)).1 := (member_le F K ha).1
    exact hL (Submodule.subset_span (Set.mem_singleton v))
  · intro t ht
    have ha : (Sum.inr t : Ground F K) ∈ points F K x :=
      ⟨bot_le, Set.singleton_subset_iff.mpr ht⟩
    exact (member_le F K ha).2 (Set.mem_singleton t)

private theorem point_step (x : Box F K) (a : Ground F K) :
    weight F K (x ⊔ pointBox F K a) ≤ weight F K x + 1 := by
  rcases a with L | t
  · have hd := Submodule.finrank_sup_add_finrank_inf_eq x.1 L.val
    rw [L.2] at hd
    change Module.finrank F ↥(x.1 ⊔ L.val) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  · change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {t}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    have hh : x.2 ∪ {t} = insert t x.2 := by
      ext b
      simp [or_comm]
    rw [sup_bot_eq, hh]
    by_cases ht : t ∈ x.2
    · rw [Set.insert_eq_of_mem ht]; omega
    · rw [nc_insert ht]; omega

end Points

private theorem score_top (hd : Module.finrank F K = 4) :
    score F K ⊤ = 5 := by
  have hn : ¬ Captured F K ⊤ := by
    rintro ⟨c,hc⟩
    obtain ⟨t,ht⟩ := exists_ne c.1
    exact ht (show t ∈ ({c.1} : Set K) from hc.2 (Set.mem_univ t))
  have hdim : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
    simp [Module.finrank_prod, hd]
  rw [score, if_neg hn]
  change min (Module.finrank F (⊤ : Submodule F (K × K)) + (univ : Set K).ncard) 5 = 5
  omega

end StageThreeMatroid

open StageThreeMatroid

set_option maxHeartbeats 6000000 in
theorem family_is_matroid
    (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
    [FiniteDimensional F K] (hd : Module.finrank F K = 4)
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      (∀ S, M.closure S = points F K (hull F K (boxSpan F K S))) ∧
      ∃ e : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (e x).val = points F K x.val ∧ M.eRk (e x).val = (flatRank F K x : ENat) := by
  classical
  letI : Fintype (Ground F K) := Fintype.ofFinite _
  have uniqueB := block_unique F K p n hq
  have test {x y : Box F K} (h : x ≤ y) :
      score F K y = score F K x ↔ y ≤ hull F K x := plateau F K uniqueB h
  have sp0 : boxSpan F K ∅ = ⊥ :=
    le_antisymm ((span_le F K).2 (Set.empty_subset _)) bot_le
  have wb : weight F K (⊥ : Box F K) = 0 := by
    change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
    simp
  let d : RankData (Ground F K) :=
    { r := fun S => score F K (boxSpan F K S)
      zero := by rw [sp0, score, wb] <;> simp
      mono := (score_mono F K).comp (span_mono F K)
      step := by
        intro S a
        rw [span_insert]
        have h := point_step F K (boxSpan F K S) a
        unfold score
        split_ifs <;> omega
      persist := by
        intro S T a hST h
        rw [span_insert] at h ⊢
        have hle := (test (show boxSpan F K S ≤ boxSpan F K S ⊔ pointBox F K a
          from le_sup_left)).mp h
        apply (test le_sup_left).2
        exact sup_le (leHull F K _)
          ((le_sup_right.trans hle).trans (hullMono F K (span_mono F K hST))) }
  obtain ⟨M,hE,hr⟩ := realize d
  have ranks (S : Set (Ground F K)) :
      M.eRk S = (score F K (boxSpan F K S) : ENat) := hr S
  have clos (S : Set (Ground F K)) :
      M.closure S = points F K (hull F K (boxSpan F K S)) := by
    ext a
    rw [closure_test M hE (fun T => score F K (boxSpan F K T)) ranks S a,
      span_insert, test le_sup_left]
    change boxSpan F K S ⊔ pointBox F K a ≤ hull F K (boxSpan F K S) ↔ _
    exact ⟨fun h => le_sup_right.trans h, fun h => sup_le (leHull F K _) h⟩
  have isFlat (S : Set (Ground F K)) : M.IsFlat S ↔ M.closure S = S := by
    first
    | exact M.isFlat_iff_closure_eq
    | exact?
    | constructor
      · intro h; exact?
      · intro h; rw [← h]; exact?
  have imageFlat (x : Flat F K) : M.IsFlat (points F K x.val) := by
    apply (isFlat _).2
    rw [clos, span_points, x.property]
  have preimage (S : Set (Ground F K)) (h : M.IsFlat S) :
      points F K (hull F K (boxSpan F K S)) = S :=
    (clos S).symm.trans ((isFlat S).1 h)
  let e : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S} :=
    { toFun := fun x => ⟨points F K x.val, imageFlat x⟩
      invFun := fun S => ⟨hull F K (boxSpan F K S.val), hullIdem F K _⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change hull F K (boxSpan F K (points F K x.val)) = x.val
        rw [span_points, x.property]
      right_inv := fun S => Subtype.ext (preimage S.val S.property)
      map_rel_iff' := by
        intro x y
        change points F K x.val ⊆ points F K y.val ↔ x.val ≤ y.val
        rw [← span_le, span_points] }
  have pt : points F K ⊤ = Set.univ :=
    Set.eq_univ_of_forall (fun a => (show pointBox F K a ≤ ⊤ from le_top))
  have st : boxSpan F K Set.univ = ⊤ := pt ▸ span_points F K ⊤
  refine ⟨M,hE,by rw [hE,ranks,st,score_top F K hd] <;> norm_num,clos,e,?_⟩
  intro x
  refine ⟨rfl,?_⟩
  have sr : score F K x.val = flatRank F K x := by
    by_cases ht : x.val = ⊤
    · simpa [flatRank,ht] using score_top F K hd
    · have hn : score F K x.val ≠ 5 := by
        intro he
        have hh := (test (show x.val ≤ ⊤ from le_top)).mp ((score_top F K hd).trans he.symm)
        exact ht (top_unique (hh.trans_eq x.property))
      rw [flatRank, if_neg ht]
      unfold score at hn ⊢
      split_ifs at * <;> omega
  change M.eRk (points F K x.val) = (flatRank F K x : ENat)
  rw [ranks, span_points, sr]

#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage-3 lattice with the flats of a rank-five Mathlib matroid, preserving both inclusion and the ranks used to count flags; this revision was not compiler-checked here.
