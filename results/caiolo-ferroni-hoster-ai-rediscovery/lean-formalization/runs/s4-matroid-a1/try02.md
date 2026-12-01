```lean
import Mathlib

noncomputable section

open Set Matroid
open scoped Classical

namespace StageThreeMatroid

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

section FiniteMatroids

variable {E : Type*} [Finite E]

private theorem insert_card {I : Set E} {a : E} (ha : a ∉ I) :
    (insert a I).ncard = I.ncard + 1 :=
  Set.ncard_insert_of_notMem ha (Set.toFinite _)

private theorem from_augmentation (P : Set E → Prop) (h0 : P ∅)
    (down : ∀ {I J}, P J → I ⊆ J → P I)
    (aug : ∀ {I J : Set E}, P I → P J → I.ncard < J.ncard →
      ∃ a ∈ J \ I, P (insert a I)) :
    ∃ M : Matroid E, M.E = univ ∧ ∀ I, M.Indep I ↔ P I := by
  classical
  letI : Fintype (Set E) := Fintype.ofFinite _
  have extend {I X : Set E} (hi : P I) (hiX : I ⊆ X) :
      ∃ J, I ⊆ J ∧ P J ∧ J ⊆ X ∧
        ∀ K, P K → K ⊆ X → J ⊆ K → K ⊆ J := by
    let s := Finset.univ.filter (fun J : Set E => I ⊆ J ∧ P J ∧ J ⊆ X)
    have mem (J : Set E) : J ∈ s ↔ I ⊆ J ∧ P J ∧ J ⊆ X := by simp [s]
    obtain ⟨J, hj, hm⟩ := s.exists_max_image Set.ncard
      ⟨I, (mem I).2 ⟨Subset.rfl, hi, hiX⟩⟩
    obtain ⟨hIJ, hJ, hJX⟩ := (mem J).1 hj
    refine ⟨J, hIJ, hJ, hJX, ?_⟩
    intro K hK hKX hJK
    have hc := hm K ((mem K).2 ⟨hIJ.trans hJK, hK, hKX⟩)
    by_contra hn
    exact (not_lt_of_ge hc)
      (Set.ncard_lt_ncard (lt_of_le_not_ge hJK hn) (Set.toFinite _))
  have maximalAug {I B : Set E} (hi : P I) (hn : ¬ Maximal P I)
      (hb : Maximal P B) : ∃ a ∈ B \ I, P (insert a I) := by
    by_cases hc : I.ncard < B.ncard
    · exact aug hi hb.1 hc
    obtain ⟨J, hIJ, hJ, _, hm⟩ := extend hi (Set.subset_univ I)
    have hne : I ≠ J := by
      rintro rfl
      apply hn
      refine ⟨hi, ?_⟩
      intro K hK hIK
      exact hm K hK (Set.subset_univ _) hIK
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hIJ hne) (Set.toFinite _)
    obtain ⟨a, ha, hp⟩ := aug hb.1 hJ (by omega)
    have hs : insert a B ⊆ B := by
      first
      | exact hb.2 hp (Set.subset_insert _ _)
      | exact hb.2 _ hp (Set.subset_insert _ _)
    exact (ha.2 (hs (Or.inl rfl))).elim
  let N : IndepMatroid E := by
    apply IndepMatroid.mk (E := (univ : Set E)) (Indep := P)
    all_goals
      first
      | exact h0
      | exact @down
      | exact @maximalAug
      | intro X _ I hi hIX
        obtain ⟨J, hIJ, hJ, hJX, hm⟩ := extend hi hIX
        refine ⟨J, hIJ, ⟨hJ, hJX⟩, ?_⟩
        intro K hK hJK
        exact hm K hK.1 hK.2 hJK
      | intros; trivial
      | intros; exact Set.subset_univ _
      | intros; solve_by_elim [@down, @maximalAug, Set.subset_univ]
  first
  | exact ⟨N.matroid, rfl, fun _ => Iff.rfl⟩
  | exact ⟨N.toMatroid, rfl, fun _ => Iff.rfl⟩
  | refine ⟨N.matroid, rfl, ?_⟩
    intro I
    change N.matroid.Indep I ↔ N.Indep I
    first | solve | simp | exact?

private theorem basis_card {M : Matroid E} {I X : Set E} (h : M.IsBasis I X) :
    M.eRk X = (I.ncard : ENat) := by
  have hb : M.eRk X = I.encard := by
    first
    | exact h.encard_eq_eRk.symm
    | exact h.eRk_eq_encard
    | exact h.isBasis'.encard_eq_eRk.symm
    | exact?
    | symm; exact?
  have hfin := Set.toFinite I
  have hc : (I.ncard : ENat) = I.encard := by
    first
    | exact hfin.cast_ncard_eq
    | solve | simp
    | exact?
    | symm; exact?
  exact hb.trans hc.symm

/-- A monotone hull describes the plateaus of the proposed rank. Adding a
point outside the hull therefore raises rank by exactly one. -/
private theorem realize (r : Set E → ℕ) (k : Set E → Set E)
    (zero : r ∅ = 0) (rm : Monotone r) (km : Monotone k)
    (step : ∀ I a, r (insert a I) ≤ r I + 1)
    (plateau : ∀ {I J : Set E}, I ⊆ J → (r J = r I ↔ J ⊆ k I)) :
    ∃ M : Matroid E, M.E = univ ∧ (∀ X, M.eRk X = (r X : ENat)) ∧
      ∀ X, M.IsFlat X ↔ k X = X := by
  classical
  have extn (I : Set E) : I ⊆ k I := (plateau (I := I) Subset.rfl).1 rfl
  have one (I : Set E) (a : E) :
      r (insert a I) = r I ↔ a ∈ k I := by
    rw [plateau (Set.subset_insert _ _)]
    exact ⟨fun h => h (Or.inl rfl), fun h => Set.insert_subset h (extn I)⟩
  have outside {I J : Set E} (hlt : r I < r J) : ∃ a ∈ J, a ∉ k I := by
    by_contra! hall
    have he := (plateau (show I ⊆ I ∪ J from Set.subset_union_left)).2
      (Set.union_subset (extn I) (fun a ha => hall a ha))
    have hj := rm (show J ⊆ I ∪ J from Set.subset_union_right)
    omega
  let P (I : Set E) := ∀ A : Set E, A ⊆ I → r A = A.ncard
  have pcard {I} (h : P I) : r I = I.ncard := h I Subset.rfl
  have p0 : P ∅ := by
    intro A h
    have he : A = ∅ := le_antisymm h (Set.empty_subset _)
    simp [he, zero]
  have down {I J : Set E} (hJ : P J) (h : I ⊆ J) : P I :=
    fun A ha => hJ A (ha.trans h)
  have grow {I : Set E} (hI : P I) {p : E} (hp : p ∉ k I) : P (insert p I) := by
    intro J hj
    by_cases hm : p ∈ J
    · let A : Set E := J \ {p}
      have haI : A ⊆ I := by
        rintro t ⟨ht, hn⟩
        rcases hj ht with he | hi
        · exact (hn he).elim
        · exact hi
      have hpa : p ∉ A := fun h => h.2 rfl
      have he : insert p A = J := by
        apply le_antisymm (Set.insert_subset hm (show A ⊆ J from fun _ h => h.1))
        intro t ht
        by_cases h : t = p
        · exact Or.inl h
        · exact Or.inr ⟨ht, h⟩
      have hn : r (insert p A) ≠ r A := fun eq => hp (km haI ((one A p).1 eq))
      have hle := rm (Set.subset_insert p A)
      have hub := step A p
      have hc := hI A haI
      rw [← he, insert_card hpa]
      omega
    · apply hI
      intro t ht
      rcases hj ht with he | hi
      · exact (hm (he ▸ ht)).elim
      · exact hi
  have aug {I J : Set E} (hi : P I) (hj : P J) (hlt : I.ncard < J.ncard) :
      ∃ a ∈ J \ I, P (insert a I) := by
    obtain ⟨a, ha, hn⟩ := outside (I := I) (J := J) (by rwa [pcard hi, pcard hj])
    exact ⟨a, ⟨ha, fun h => hn (extn I h)⟩, grow hi hn⟩
  obtain ⟨M, hE, hP⟩ := from_augmentation P p0 down aug
  have ground (X : Set E) : X ⊆ M.E := by rw [hE]; exact Set.subset_univ _
  have basisOf (X : Set E) : ∃ I, M.IsBasis I X := by
    have hg := ground X
    first | exact M.exists_isBasis X hg | exact M.exists_isBasis X | exact?
  have cert {I X : Set E} (b : M.IsBasis I X) : r X = I.ncard := by
    have pi := (hP I).1 b.indep
    have hc := pcard pi
    by_contra hn
    have lt : r I < r X := lt_of_le_of_ne (rm b.subset) (by omega)
    obtain ⟨a, ha, hout⟩ := outside lt
    have hind := (hP _).2 (grow pi hout)
    have hsub : insert a I ⊆ X := Set.insert_subset ha b.subset
    have hle : M.eRk (insert a I) ≤ M.eRk X := by
      first | exact M.eRk_mono hsub | exact?
    have bi : M.IsBasis (insert a I) (insert a I) := by
      first | exact hind.isBasis_self | exact?
    rw [basis_card bi, basis_card b] at hle
    have bad : (insert a I).ncard ≤ I.ncard := by exact_mod_cast hle
    have hnot : a ∉ I := fun h => hout (extn I h)
    rw [insert_card hnot] at bad
    omega
  have ranks (X : Set E) : M.eRk X = (r X : ENat) := by
    obtain ⟨I, b⟩ := basisOf X
    rw [basis_card b, cert b]
  have full {I X : Set E} (hi : M.Indep I) (hIX : I ⊆ X)
      (hc : I.ncard = r X) : M.IsBasis I X := by
    have hg := ground X
    have hm : Maximal (fun J : Set E => M.Indep J ∧ J ⊆ X) I := by
      refine ⟨⟨hi, hIX⟩, ?_⟩
      intro J hJ hIJ
      by_contra hn
      have lt := Set.ncard_lt_ncard (lt_of_le_not_ge hIJ hn) (Set.toFinite _)
      have hle := rm hJ.2
      have he := pcard ((hP J).1 hJ.1)
      omega
    first
    | exact ⟨hm, hg⟩
    | exact ⟨hg, hm⟩
    | exact hm
    | have ex : ∃ J, I ⊆ J ∧ M.IsBasis J X := by
        first
        | exact hi.subset_isBasis_of_subset hIX hg
        | exact hi.subset_isBasis_of_subset hIX
        | obtain ⟨J, b, hij⟩ := hi.subset_isBasis_of_subset hIX hg
          exact ⟨J, hij, b⟩
        | exact?
        | have h : ∃ J, M.IsBasis J X ∧ I ⊆ J := by exact?
          obtain ⟨J, b, hij⟩ := h
          exact ⟨J, hij, b⟩
      obtain ⟨J, hij, b⟩ := ex
      have hji : J ⊆ I := by
        first
        | exact hm.2 ⟨b.indep, b.subset⟩ hij
        | exact hm.2 J ⟨b.indep, b.subset⟩ hij
      rwa [le_antisymm hij hji]
  have subsetC (X : Set E) : X ⊆ M.closure X := by
    have hg := ground X
    first | exact M.subset_closure X hg | exact M.subset_closure X | exact?
  have basisC {I X : Set E} (b : M.IsBasis I X) :
      M.closure I = M.closure X := by
    first | exact b.closure_eq_closure | exact? | symm; exact?
  have ce (X : Set E) : M.closure X = k X := by
    obtain ⟨I, b⟩ := basisOf X
    have hK : r (k X) = r X := (plateau (extn X)).2 Subset.rfl
    have bK := full b.indep (b.subset.trans (extn X)) ((cert b).symm.trans hK.symm)
    have he := (basisC bK).symm.trans (basisC b)
    have hk := subsetC (k X)
    rw [he] at hk
    have hCX : r (M.closure X) = r X := by
      first
      | exact (cert b.isBasis_closure).trans (cert b).symm
      | have hc : M.eRk (M.closure X) = M.eRk X := by
          first | exact M.eRk_closure_eq X | solve | simp | exact?
        rw [ranks, ranks] at hc
        exact_mod_cast hc
    exact le_antisymm ((plateau (subsetC X)).1 hCX) hk
  refine ⟨M, hE, ranks, ?_⟩
  intro X
  rw [← ce X]
  first
  | exact Iff.rfl
  | exact M.isFlat_iff_closure_eq
  | exact?
  | symm; exact?
  | constructor
    · intro h; exact h.closure
    · intro h; rw [← h]; exact M.isFlat_closure X

end FiniteMatroids

section Collapse

variable {L C : Type*} [CompleteLattice L]

def hull (G : L → Prop) (x : L) : L := sInf {z | G z ∧ x ≤ z}

private theorem extensive (G : L → Prop) (x : L) : x ≤ hull G x :=
  le_sInf fun _ h => h.2

private theorem hull_le {G : L → Prop} {x z : L} (hg : G z) (h : x ≤ z) :
    hull G x ≤ z := sInf_le (show z ∈ {t | G t ∧ x ≤ t} from ⟨hg, h⟩)

private theorem hullMono (G : L → Prop) : Monotone (hull G) :=
  fun _ _ h => le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)

private theorem idem (G : L → Prop) (x : L) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ hz => hull_le hz.1 (hull_le hz.1 hz.2)) (extensive G _)

def generators (w : L → ℕ) (B : C → L) (x : L) : Prop :=
  w x < 4 ∨ (w x = 4 ∧ ¬ ∃ c, x ≤ B c) ∨ ∃ c, x = B c

abbrev Fixed (w : L → ℕ) (B : C → L) :=
  {x : L // hull (generators w B) x = x}

def flatRank (w : L → ℕ) (x : L) : ℕ := if x = ⊤ then 5 else min 4 (w x)

private def cap (B : C → L) (x : L) : ℕ := if ∃ c, x ≤ B c then 4 else 5

private def degree (w : L → ℕ) (B : C → L) (x : L) := min (w x) (cap B x)

private theorem caps (B : C → L) (x : L) : 4 ≤ cap B x ∧ cap B x ≤ 5 := by
  unfold cap
  split <;> decide

private theorem degreeMono {w : L → ℕ} (hw : StrictMono w) (B : C → L) :
    Monotone (degree w B) := by
  intro x y h
  apply min_le_min (hw.monotone h)
  have imp : (∃ c, y ≤ B c) → ∃ c, x ≤ B c := fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩
  unfold cap
  split_ifs <;> first | omega | tauto

private theorem degree_eq {w : L → ℕ} (hw : StrictMono w) (B : C → L)
    (sep : ∀ x, 4 ≤ w x → ∀ c d, x ≤ B c → x ≤ B d → c = d)
    {x y : L} (hxy : x ≤ y) :
    degree w B y = degree w B x ↔ y ≤ hull (generators w B) x := by
  have cx := caps B x
  have cy := caps B y
  constructor
  · intro he
    apply le_sInf
    rintro z ⟨hg, hxz⟩
    by_cases e : x = y
    · simpa only [← e] using hxz
    have hlt := hw (lt_of_le_of_ne hxy e)
    have hx : 4 ≤ w x := by unfold degree at he; omega
    rcases hg with low | ⟨four, notCaptured⟩ | ⟨c, rfl⟩
    · have := hw.monotone hxz
      omega
    · have exz : x = z := by
        by_contra hn
        have := hw (lt_of_le_of_ne hxz hn)
        omega
      subst z
      have ny : ¬ ∃ c, y ≤ B c := fun ⟨c, hc⟩ => notCaptured ⟨c, hxy.trans hc⟩
      simp only [degree, cap, if_neg notCaptured, if_neg ny] at he
      omega
    · have ex : ∃ i, x ≤ B i := ⟨c, hxz⟩
      have ey : ∃ i, y ≤ B i := by
        by_contra hn
        simp only [degree, cap, if_pos ex, if_neg hn] at he
        omega
      obtain ⟨d, hd⟩ := ey
      rwa [sep x hx c d hxz (hxy.trans hd)]
  · intro hy
    have rule {z : L} (hg : generators w B z) (hxz : x ≤ z) : y ≤ z :=
      hy.trans (hull_le hg hxz)
    by_cases hl : w x < 4
    · exact congrArg _ (le_antisymm (rule (Or.inl hl) le_rfl) hxy)
    by_cases hb : ∃ i, x ≤ B i
    · obtain ⟨c, hc⟩ := hb
      have hyc := rule (Or.inr (Or.inr ⟨c, rfl⟩)) hc
      have hx' : ∃ i, x ≤ B i := ⟨c, hc⟩
      have hy' : ∃ i, y ≤ B i := ⟨c, hyc⟩
      have := hw.monotone hxy
      simp only [degree, cap, if_pos hx', if_pos hy']
      omega
    by_cases h4 : w x = 4
    · exact congrArg _ (le_antisymm (rule (Or.inr (Or.inl ⟨h4, hb⟩)) le_rfl) hxy)
    have ny : ¬ ∃ i, y ≤ B i := fun ⟨i, hi⟩ => hb ⟨i, hxy.trans hi⟩
    have := hw.monotone hxy
    simp only [degree, cap, if_neg hb, if_neg ny]
    omega

variable {E : Type*}

def points (a : E → L) (x : L) : Set E := {p | a p ≤ x}

private def support (a : E → L) (S : Set E) : L := sSup (a '' S)

private theorem atom_le (a : E → L) {S : Set E} {p : E} (hp : p ∈ S) :
    a p ≤ support a S := le_sSup ⟨p, hp, rfl⟩

private theorem support_le (a : E → L) (S : Set E) (x : L) :
    support a S ≤ x ↔ S ⊆ points a x := by
  constructor
  · exact fun h _ hp => (atom_le a hp).trans h
  · intro h
    exact sSup_le fun _ ⟨p, hp, e⟩ => e ▸ h hp

private theorem supportMono (a : E → L) : Monotone (support a) :=
  fun _ _ h => (support_le ..).2 fun _ hp => atom_le a (h hp)

private theorem support_insert (a : E → L) (p : E) (S : Set E) :
    support a (insert p S) = a p ⊔ support a S := by
  apply le_antisymm
  · apply (support_le ..).2
    rintro t (rfl | ht)
    · exact le_sup_left
    · exact (atom_le a ht).trans le_sup_right
  · exact sup_le (atom_le a (Or.inl rfl : p ∈ insert p S))
      (supportMono a (Set.subset_insert _ _))

/-- Coalescence only needs uniqueness of the block above any ambient
element of weight at least four. The order isomorphism sends an ambient
flat to its actual set of incident ground points. -/
theorem coalescence [Finite E] (a : E → L) (w : L → ℕ) (B : C → L)
    (spans : ∀ x, support a (points a x) = x)
    (hw : StrictMono w) (h0 : w ⊥ = 0)
    (unitStep : ∀ p x, w (a p ⊔ x) ≤ w x + 1)
    (large : 5 ≤ w ⊤) (proper : ¬ ∃ c, ⊤ ≤ B c)
    (sep : ∀ x, 4 ≤ w x → ∀ c d, x ≤ B c → x ≤ B d → c = d) :
    ∃ M : Matroid E, M.E = univ ∧ M.eRk M.E = 5 ∧
      ∃ f : Fixed w B ≃o {S : Set E // M.IsFlat S},
        ∀ x, (f x).val = points a x.val ∧
          M.eRk (f x).val = (flatRank w x.val : ENat) := by
  let G := generators w B
  let r (S : Set E) := degree w B (support a S)
  let k (S : Set E) := points a (hull G (support a S))
  have r0 : r ∅ = 0 := by simp [r, degree, support, h0]
  have rm : Monotone r := (degreeMono hw B).comp (supportMono a)
  have km : Monotone k := by
    intro S T h p hp
    exact (show a p ≤ hull G (support a S) from hp).trans (hullMono G (supportMono a h))
  have step (S : Set E) (p : E) : r (insert p S) ≤ r S + 1 := by
    simp only [r, support_insert, degree]
    have := unitStep p (support a S)
    have := caps B (a p ⊔ support a S)
    have := caps B (support a S)
    omega
  have plateau {I J : Set E} (h : I ⊆ J) : r J = r I ↔ J ⊆ k I :=
    (degree_eq hw B sep (supportMono a h)).trans (support_le ..)
  obtain ⟨M, hE, hr, hf⟩ := realize r k r0 rm km step plateau
  have ht : degree w B ⊤ = 5 := by
    simp only [degree, cap, if_neg proper, min_eq_right large]
  have pt : points a ⊤ = univ := Set.eq_univ_of_forall (fun _ => le_top)
  have he : M.eRk M.E = 5 := by
    rw [hE, ← pt, hr]
    change (degree w B (support a (points a ⊤)) : ENat) = 5
    rw [spans, ht]
  have mk (x : Fixed w B) : M.IsFlat (points a x.val) := by
    apply (hf _).2
    simp only [k, spans, show hull G x.val = x.val from x.property]
  let f : Fixed w B ≃o {S : Set E // M.IsFlat S} :=
    { toFun := fun x => ⟨points a x.val, mk x⟩
      invFun := fun S => ⟨hull G (support a S.val), idem G _⟩
      left_inv := fun x => Subtype.ext (by
        change hull G (support a (points a x.val)) = x.val
        rw [spans]
        exact x.property)
      right_inv := fun S => Subtype.ext ((hf S.val).1 S.property)
      map_rel_iff' := by
        intro x y
        change points a x.val ⊆ points a y.val ↔ x.val ≤ y.val
        rw [← support_le, spans] }
  refine ⟨M, hE, he, f, fun x => ⟨rfl, ?_⟩⟩
  change M.eRk (points a x.val) = (flatRank w x.val : ENat)
  rw [hr]
  apply congrArg (fun n : ℕ => (n : ENat))
  change degree w B (support a (points a x.val)) = _
  rw [spans]
  by_cases hx : x.val = ⊤
  · simpa [hx, flatRank] using ht
  have hn : degree w B x.val ≠ 5 := by
    intro e
    have h := (degree_eq hw B sep (show x.val ≤ ⊤ from le_top)).1 (ht.trans e.symm)
    rw [x.property] at h
    exact hx (top_unique h)
  rw [flatRank, if_neg hx]
  have := caps B x.val
  unfold degree at hn ⊢
  omega

end Collapse

abbrev Ambient (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

abbrev Params (K : Type*) := K × K × K × K

abbrev Line (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {U : Submodule F (K × K) // Module.finrank F U = 1}

abbrev Ground (F K : Type*) [Field F] [Field K] [Algebra F K] := Line F K ⊕ K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def weight (x : Ambient F K) : ℕ := Module.finrank F x.1 + x.2.ncard

def pointBox : Ground F K → Ambient F K
  | .inl l => (l.val, ∅)
  | .inr t => (⊥, {t})

def value (q : ℕ) (c : Params K) (t : K) : K :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

variable (F K) [Fintype F]

def block (c : Params K) : Ambient F K :=
  (Submodule.span F {z : K × K | z.2 = value (Fintype.card F) c z.1}, {c.1})

abbrev Family := Fixed (weight (F := F) (K := K)) (block F K)

variable {F K}

private theorem add_p_power (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

private def wordMap (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (c : Params K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (n : ℕ) :
      (x + y) ^ (q ^ n) = x ^ (q ^ n) + y ^ (q ^ n) := by
    rw [show q = p ^ e from hq, ← pow_mul]
    exact add_p_power p (e * n) x y
  refine { toFun := value q c, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x + y) ^ q = x ^ q + y ^ q := by simpa only [pow_one] using ha x y 1
    simp only [value, h₁, ha x y 2, ha x y 3]
    ring
  · intro b x
    have fixed (n : ℕ) : b ^ (q ^ n) = b := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ q n, pow_mul, ih]
        exact FiniteField.pow_card b
    have hk (n : ℕ) : (algebraMap F K b) ^ (q ^ n) = algebraMap F K b := by
      simpa only [map_pow] using congrArg (algebraMap F K) (fixed n)
    have h₁ : (algebraMap F K b) ^ q = algebraMap F K b := by
      simpa only [pow_one] using hk 1
    change value q c (b • x) = b • value q c x
    simp only [value, Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graphSpace (f : K →ₗ[F] K) : Submodule F (K × K) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := by
    rintro ⟨x, s⟩ ⟨y, t⟩ hs ht
    change s = f x at hs
    change t = f y at ht
    change s + t = f (x + y)
    rw [hs, ht, map_add]
  smul_mem' := by
    rintro b ⟨x, s⟩ hs
    change s = f x at hs
    change b • s = f (b • x)
    rw [hs, map_smul]

private theorem on_graph (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (c : Params K) {z : K × K} (hz : z ∈ (block F K c).1) :
    z.2 = value (Fintype.card F) c z.1 := by
  have h : (block F K c).1 ≤ graphSpace (wordMap p e hq c) :=
    Submodule.span_le.mpr fun _ h => h
  exact h hz

section Separation

open Polynomial

private def poly (q : ℕ) (c : Params K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q ^ 2) c.2.2.2 + monomial (q ^ 3) c.1

private theorem powers {q : ℕ} (hq : 1 < q) : q < q ^ 2 ∧ q ^ 2 < q ^ 3 := by
  have h (n : ℕ) : q ^ n < q ^ (n + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_lt_mul_of_pos_left hq (pow_pos (by omega : 0 < q) n)
  exact ⟨by simpa using h 1, h 2⟩

private theorem poly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (poly (K := K) q) := by
  obtain ⟨h₂, h₃⟩ := powers hq
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have hq₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have ha := congrArg (fun P : Polynomial K => P.coeff (q ^ 3)) h
  have hu := congrArg (fun P : Polynomial K => P.coeff 1) h
  have hv := congrArg (fun P : Polynomial K => P.coeff q) h
  have hw := congrArg (fun P : Polynomial K => P.coeff (q ^ 2)) h
  simp [poly, Polynomial.coeff_monomial, hq.ne, hq.ne',
    h₂.ne, h₂.ne', h₃.ne, h₃.ne', h₁₂.ne, h₁₃.ne, hq₃.ne, hq₃.ne']
    at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {q D : ℕ} {c d : Params K}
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

private theorem root_bound {I : Type*} [Fintype I] {P : Polynomial K}
    (hp : P ≠ 0) (f : I → K) (hf : Function.Injective f)
    (hz : ∀ i, P.eval (f i) = 0) : Fintype.card I ≤ P.natDegree := by
  classical
  let s := (Finset.univ : Finset I).map ⟨f, hf⟩
  have hs : s ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz i))
  calc
    Fintype.card I = s.card := by simp [s]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _

private theorem separated [Fintype K] [FiniteDimensional F K]
    (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e)
    (x : Ambient F K) (hx : 4 ≤ weight x) (c d : Params K)
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : c = d := by
  classical
  by_contra hn
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂, h₃⟩ := powers hq'
  have eqc (z : x.1) : z.val.2 = value q c z.val.1 :=
    on_graph p e hq c (hc.1 z.2)
  have eqd (z : x.1) : z.val.2 = value q d z.val.1 :=
    on_graph p e hq d (hd.1 z.2)
  let f (z : x.1) := z.val.1
  have inj : Function.Injective f := by
    intro z t ht
    exact Subtype.ext (Prod.ext ht ((eqc z).trans ((congrArg (value q c) ht).trans (eqc t).symm)))
  have hp : poly q c - poly q d ≠ 0 := sub_ne_zero.mpr (fun h => hn (poly_injective hq' h))
  have roots := root_bound hp f inj (by
    intro z
    rw [Polynomial.eval_sub, sub_eq_zero]
    simpa only [poly, Polynomial.eval_add, Polynomial.eval_monomial, pow_one, value, f]
      using (eqc z).symm.trans (eqd z))
  have card : Fintype.card x.1 = q ^ Module.finrank F x.1 := Module.card_eq_pow_finrank
  rw [card] at roots
  change 4 ≤ Module.finrank F x.1 + x.2.ncard at hx
  have haux : x.2 ⊆ ({c.1} : Set K) := hc.2
  by_cases tag : c.1 = d.1
  · have sz := Set.ncard_le_ncard haux
    rw [Set.ncard_singleton] at sz
    have bound := diff_degree (c := c) (d := d) (q := q) (D := q ^ 2)
      (by omega) h₂.le le_rfl (Or.inr tag)
    exact (not_lt_of_ge (roots.trans bound)) (Nat.pow_lt_pow_right hq' (by omega))
  · have empty : x.2 = ∅ := by
      apply le_antisymm _ (Set.empty_subset _)
      intro t ht
      have h1 : t = c.1 := haux ht
      have h2 : t = d.1 := hd.2 ht
      exact (tag (h1.symm.trans h2)).elim
    rw [empty, Set.ncard_empty, Nat.add_zero] at hx
    have bound := diff_degree (c := c) (d := d) (q := q) (D := q ^ 3)
      (by omega) (by omega) h₃.le (Or.inl le_rfl)
    exact (not_lt_of_ge (roots.trans bound)) (Nat.pow_lt_pow_right hq' (by omega))

end Separation

section Points

variable [Fintype K] [FiniteDimensional F K]

private instance finiteLines : Finite (Line F K) :=
  Finite.of_injective (fun l : Line F K => (l.val : Set (K × K)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

private theorem spans_points (x : Ambient F K) :
    support pointBox (points pointBox x) = x := by
  apply le_antisymm ((support_le ..).2 Subset.rfl)
  constructor
  · intro v hv
    by_cases hz : v = 0
    · subst v
      exact Submodule.zero_mem _
    let l : Line F K := ⟨Submodule.span F {v}, by
      first | exact finrank_span_singleton F hz | exact finrank_span_singleton hz | exact?⟩
    have h : (Sum.inl l : Ground F K) ∈ points pointBox x :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    have hs : l.val ≤ (support pointBox (points pointBox x)).1 := (atom_le pointBox h).1
    exact hs (Submodule.subset_span (Set.mem_singleton v))
  · intro t ht
    have h : (Sum.inr t : Ground F K) ∈ points pointBox x :=
      ⟨bot_le, Set.singleton_subset_iff.mpr ht⟩
    exact (atom_le pointBox h).2 (Set.mem_singleton t)

private theorem weight_strict : StrictMono (weight (F := F) (K := K)) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hlt := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold weight
    omega
  · have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold weight
    omega

private theorem weight_step (p : Ground F K) (x : Ambient F K) :
    weight (pointBox p ⊔ x) ≤ weight x + 1 := by
  rcases p with l | t
  · have hd : Module.finrank F ↥(l.val ⊔ x.1 : Submodule F (K × K)) +
          Module.finrank F ↥(l.val ⊓ x.1 : Submodule F (K × K)) =
        Module.finrank F l.val + Module.finrank F x.1 :=
      Submodule.finrank_sup_add_finrank_inf_eq _ _
    have hl := l.property
    change Module.finrank F ↥(l.val ⊔ x.1 : Submodule F (K × K)) +
        (∅ ∪ x.2 : Set K).ncard ≤ Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.empty_union]
    omega
  · change Module.finrank F ↥(⊥ ⊔ x.1 : Submodule F (K × K)) +
        (({t} : Set K) ∪ x.2).ncard ≤ Module.finrank F x.1 + x.2.ncard + 1
    rw [bot_sup_eq, Set.singleton_union]
    by_cases hm : t ∈ x.2
    · rw [Set.insert_eq_of_mem hm]
      omega
    · rw [insert_card hm]
      omega

end Points

end StageThreeMatroid

open StageThreeMatroid

theorem family_is_matroid (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [FiniteDimensional F K] (hd : Module.finrank F K = 4)
    (p e : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ e) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      ∃ f : Family F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (f x).val = points pointBox x.val ∧
          M.eRk (f x).val = (flatRank weight x.val : ENat) := by
  classical
  apply coalescence pointBox weight (block F K) spans_points weight_strict
  · change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
    simp
  · exact weight_step
  · have h : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
      simp [Module.finrank_prod, hd]
    change 5 ≤ Module.finrank F (⊤ : Submodule F (K × K)) + (Set.univ : Set K).ncard
    omega
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ := exists_ne c.1
    exact ht (hc.2 (Set.mem_univ t))
  · exact separated p e hq

end

#print axioms StageThreeMatroid.coalescence
#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage-3 lattice, rank for rank, with the flats of a rank-five matroid on the projective and auxiliary points; compilation was not available here.
