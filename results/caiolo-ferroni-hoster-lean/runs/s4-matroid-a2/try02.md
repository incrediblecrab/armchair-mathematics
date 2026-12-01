```lean
import Mathlib

noncomputable section

open scoped Classical
open Set

set_option maxHeartbeats 4000000

namespace StageThreeMatroid

/-- Finite matroid rank, stated in terms of Mathlib bases. The existence
clause makes the specification nonvacuous even when used on an arbitrary set. -/
def HasRank {E : Type*} (M : Matroid E) (X : Set E) (n : ℕ) : Prop :=
  (∃ I, M.IsBasis I X) ∧ ∀ I, M.IsBasis I X → I.ncard = n

structure RankData (E : Type*) where
  r : Set E → ℕ
  cl : Set E → Set E
  zero : r ∅ = 0
  extensive : ∀ I, I ⊆ cl I
  mono : Monotone cl
  bound : ∀ {I J}, I ⊆ cl J → r I ≤ r J
  step : ∀ I e, r (insert e I) = if e ∈ cl I then r I else r I + 1

namespace RankData

variable {E : Type*} [Finite E] (D : RankData E)

private def Good (I : Set E) := ∀ J ⊆ I, D.r J = J.ncard

private theorem cardIns {I : Set E} {e : E} (h : e ∉ I) :
    (insert e I).ncard = I.ncard + 1 :=
  Set.ncard_insert_of_notMem h (Set.toFinite I)

private theorem emptyGood : D.Good ∅ := by
  intro J hJ
  have he : J = ∅ := le_antisymm hJ (Set.empty_subset _)
  simpa [he] using D.zero

private theorem down {I J : Set E} (h : D.Good J) (hIJ : I ⊆ J) : D.Good I :=
  fun _ hT => h _ (hT.trans hIJ)

private theorem grow {I : Set E} {e : E} (hI : D.Good I) (he : e ∉ D.cl I) :
    D.Good (insert e I) := by
  intro J hJ
  by_cases h : e ∈ J
  · let T := J \ {e}
    have hT : T ⊆ I := by
      intro a ha
      exact (Set.mem_insert_iff.mp (hJ ha.1)).resolve_left
        (show a ≠ e from ha.2)
    have hJT : insert e T = J := by
      ext a
      simp only [T, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      by_cases ha : a = e
      · subst a
        simp [h]
      · simp [ha]
    have h₁ : e ∉ D.cl T := fun ha => he (D.mono hT ha)
    have h₂ : e ∉ T := by simp [T]
    rw [← hJT, D.step, if_neg h₁, hI T hT, cardIns h₂]
  · apply hI
    intro a ha
    exact (Set.mem_insert_iff.mp (hJ ha)).resolve_left (fun eq => h (eq ▸ ha))

private theorem cardAug {I J : Set E} (hi : D.Good I) (hj : D.Good J)
    (hlt : I.ncard < J.ncard) : ∃ e ∈ J \ I, D.Good (insert e I) := by
  have hn : ¬ J ⊆ D.cl I := by
    intro h
    have hle := D.bound h
    rw [hi I Subset.rfl, hj J Subset.rfl] at hle
    omega
  obtain ⟨e, he, hn⟩ : ∃ e ∈ J, e ∉ D.cl I := by
    by_contra! h
    exact hn h
  exact ⟨e, ⟨he, fun h => hn (D.extensive I h)⟩, D.grow hi hn⟩

private theorem maxBack {P : Set E → Prop} {I J : Set E}
    (hm : Maximal P I) (hj : P J) (hle : I ⊆ J) : J ⊆ I :=
  hm.2 hj hle

private theorem aug {I B : Set E} (hi : D.Good I)
    (hn : ¬ Maximal D.Good I) (hb : Maximal D.Good B) :
    ∃ e ∈ B \ I, D.Good (insert e I) := by
  apply D.cardAug hi hb.1
  by_contra! hle
  apply hn
  refine ⟨hi, ?_⟩
  intro J hj hIJ
  by_contra hback
  have hlt := Set.ncard_lt_ncard (lt_of_le_not_ge hIJ hback) (Set.toFinite J)
  obtain ⟨e, he, hgood⟩ := D.cardAug hb.1 hj (hle.trans_lt hlt)
  exact he.2 (maxBack hb hgood (Set.subset_insert e B) (Set.mem_insert e B))

private theorem finiteMax (P : Set E → Prop) (I X : Set E)
    (hI : P I) (hIX : I ⊆ X) :
    ∃ J, I ⊆ J ∧ Maximal (fun T => P T ∧ T ⊆ X) J := by
  classical
  letI : Fintype E := Fintype.ofFinite E
  let s := (Finset.univ : Finset (Set E)).filter (fun T => I ⊆ T ∧ P T ∧ T ⊆ X)
  have hm (T : Set E) : T ∈ s ↔ I ⊆ T ∧ P T ∧ T ⊆ X := by simp [s]
  obtain ⟨J, hJ, hmax⟩ := s.exists_max_image (fun T => T.ncard)
    ⟨I, (hm I).2 ⟨Subset.rfl, hI, hIX⟩⟩
  obtain ⟨hIJ, hj, hjX⟩ := (hm J).1 hJ
  refine ⟨J, hIJ, ⟨hj, hjX⟩, ?_⟩
  intro T ht hJT
  by_contra hn
  have hlt := Set.ncard_lt_ncard (lt_of_le_not_ge hJT hn) (Set.toFinite T)
  have hle := hmax T ((hm T).2 ⟨hIJ.trans hJT, ht⟩)
  omega

private def independenceSystem : IndepMatroid E := by
  apply IndepMatroid.mk (E := Set.univ) (Indep := D.Good)
  all_goals first
    | exact D.emptyGood
    | exact fun _ _ h hs => D.down h hs
    | exact fun _ _ hs h => D.down h hs
    | exact fun _ _ hi hn hb => D.aug hi hn hb
    | exact fun _ _ hi hj hlt => D.cardAug hi hj hlt
    | exact fun _ _ => Set.subset_univ _
    | solve
      | intro X hX I h₁ h₂
        obtain ⟨J, hIJ, hm⟩ := finiteMax D.Good I X (by assumption) (by assumption)
        exact ⟨J, hIJ, hm⟩

private theorem basisOfMax {M : Matroid E} {I X : Set E}
    (hm : Maximal (fun J : Set E => M.Indep J ∧ J ⊆ X) I)
    (hX : X ⊆ M.E) : M.IsBasis I X := by
  have hi := hm.1.1
  have hs := hm.1.2
  have hm' : Maximal (fun J : Set E => J ⊆ X ∧ M.Indep J) I := by
    simpa only [and_comm] using hm
  first
  | exact ⟨hm, hX⟩
  | exact ⟨hX, hm⟩
  | exact ⟨hm', hX⟩
  | exact ⟨hX, hm'⟩
  | exact hm
  | exact hm'
  | have hex : ∃ J, I ⊆ J ∧ M.IsBasis J X := by
      first
      | obtain ⟨J, h₁, h₂⟩ := hi.subset_isBasis_of_subset hs hX
        exact ⟨J, by assumption, by assumption⟩
      | obtain ⟨J, h₁, h₂⟩ := hi.subset_isBasis_of_subset hs
        exact ⟨J, by assumption, by assumption⟩
      | exact?
      | have h : ∃ J, M.IsBasis J X ∧ I ⊆ J := by exact?
        obtain ⟨J, hJ, hIJ⟩ := h
        exact ⟨J, hIJ, hJ⟩
    obtain ⟨J, hIJ, hJ⟩ := hex
    have he : I = J := le_antisymm hIJ (hm.2 ⟨hJ.indep, hJ.subset⟩ hIJ)
    rwa [he]

private theorem realization :
    ∃ M : Matroid E, M.E = Set.univ ∧ (∀ X, HasRank M X (D.r X)) ∧
      ∀ X, M.IsFlat X ↔ D.cl X = X := by
  let M := D.independenceSystem.matroid
  have hE : M.E = Set.univ := rfl
  have hind (I : Set E) : M.Indep I ↔ D.Good I := Iff.rfl
  have groundSub (S : Set E) : S ⊆ M.E := by simp [hE]
  have existsBasis (X : Set E) : ∃ I, M.IsBasis I X := by
    have hX := groundSub X
    first | exact M.exists_isBasis X hX | exact M.exists_isBasis X | exact?
  have spans {I X : Set E} (hI : M.IsBasis I X) : X ⊆ D.cl I := by
    intro e he
    by_contra hn
    have hi' := (hind (insert e I)).2 (D.grow ((hind I).1 hI.indep) hn)
    have heI : e ∈ I := by
      first
      | exact hI.mem_of_insert_indep he hi'
      | exact hI.mem_of_insert_indep hi' he
      | exact?
      | have hm : Maximal (fun T => M.Indep T ∧ T ⊆ X) I := by
          first | exact hI.1 | exact hI | exact hI.maximal | exact?
        exact maxBack hm ⟨hi', Set.insert_subset he hI.subset⟩ (Set.subset_insert e I)
          (Set.mem_insert e I)
    exact hn (D.extensive I heI)
  have basisRank {I X : Set E} (hI : M.IsBasis I X) : D.r X = I.ncard := calc
    D.r X = D.r I := le_antisymm (D.bound (spans hI))
      (D.bound (hI.subset.trans (D.extensive X)))
    _ = I.ncard := (hind I).1 hI.indep I Subset.rfl
  have same {I X : Set E} (hi : M.IsBasis I X) : M.closure I = M.closure X := by
    first
    | exact hi.closure_eq_closure
    | exact hi.closure_eq_closure.symm
    | exact?
    | symm; exact?
  refine ⟨M, hE, fun X => ⟨existsBasis X, fun _ hi => (basisRank hi).symm⟩, ?_⟩
  intro X
  obtain ⟨I, hI⟩ := existsBasis X
  -- The same independent set is a basis of X and of the proposed closure.
  have hm : Maximal (fun J : Set E => M.Indep J ∧ J ⊆ D.cl X) I := by
    refine ⟨⟨hI.indep, hI.subset.trans (D.extensive X)⟩, ?_⟩
    intro J hJ hIJ
    have hc : J.ncard ≤ I.ncard := calc
      J.ncard = D.r J := ((hind J).1 hJ.1 J Subset.rfl).symm
      _ ≤ D.r X := D.bound hJ.2
      _ = I.ncard := basisRank hI
    by_contra hn
    exact (not_lt_of_ge hc) (Set.ncard_lt_ncard (lt_of_le_not_ge hIJ hn) (Set.toFinite J))
  have hIC := basisOfMax hm (groundSub (D.cl X))
  have hc : M.closure X = D.cl X := by
    apply le_antisymm
    · have hI' : M.IsBasis I (M.closure X) := by
        first
        | exact hI.isBasis_closure_right
        | exact hI.isBasis_closure
        | rw [← same hI]
          first | exact hI.indep.isBasis_closure | exact?
        | exact?
      exact (spans hI').trans (D.mono hI.subset)
    · have hY := groundSub (D.cl X)
      have hsub : D.cl X ⊆ M.closure (D.cl X) := by
        first | exact M.subset_closure _ hY | exact M.subset_closure _ | exact?
      rw [← same hIC, same hI] at hsub
      exact hsub
  rw [← hc]
  exact Matroid.isFlat_iff_closure_eq

end RankData

section Coalescence

variable {L C E : Type*} [CompleteLattice L]

def cuts (w : L → ℕ) (b : C → L) (x : L) : Prop :=
  w x < 4 ∨ (w x = 4 ∧ ¬ ∃ i, x ≤ b i) ∨ ∃ i, x = b i

def hull (G : L → Prop) (x : L) := sInf {z | G z ∧ x ≤ z}

private theorem extensive (G : L → Prop) (x : L) : x ≤ hull G x :=
  le_sInf fun _ h => h.2

private theorem hullLe {G : L → Prop} {x y : L} (hg : G y) (h : x ≤ y) :
    hull G x ≤ y :=
  sInf_le (show y ∈ {z | G z ∧ x ≤ z} from ⟨hg, h⟩)

private theorem hullMono (G : L → Prop) : Monotone (hull G) :=
  fun _ _ h => le_sInf fun _ hz => hullLe hz.1 (h.trans hz.2)

private theorem idem (G : L → Prop) (x : L) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ hz => hullLe hz.1 (hullLe hz.1 hz.2)) (extensive G _)

private theorem fixed {G : L → Prop} {x : L} (hx : G x) : hull G x = x :=
  le_antisymm (hullLe hx le_rfl) (extensive G _)

def level (w : L → ℕ) (x : L) := if x = ⊤ then 5 else min 4 (w x)

def points (a : E → L) (x : L) : Set E := {e | a e ≤ x}

def generatedBy (a : E → L) (S : Set E) : L := sSup (a '' S)

private theorem span_le (a : E → L) (S : Set E) (x : L) :
    generatedBy a S ≤ x ↔ S ⊆ points a x := by
  constructor
  · intro h e he
    exact (le_sSup (show a e ∈ a '' S from ⟨e, he, rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨e, he, rfl⟩
    exact h he

private theorem spanInsert (a : E → L) (S : Set E) (e : E) :
    generatedBy a (insert e S) = generatedBy a S ⊔ a e := by
  apply le_antisymm
  · apply (span_le ..).2
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact le_sup_right
    · exact (show a t ≤ generatedBy a S from le_sSup ⟨t, ht, rfl⟩).trans le_sup_left
  · apply sup_le
    · apply (span_le ..).2
      intro t ht
      exact le_sSup ⟨t, Set.mem_insert_of_mem _ ht, rfl⟩
    · exact le_sSup ⟨e, Set.mem_insert _ _, rfl⟩

private structure Packing (w : L → ℕ) (b : C → L) : Prop where
  strict : StrictMono w
  zero : w ⊥ = 0
  large : 5 < w ⊤
  five : ∀ i, w (b i) = 5
  unique : ∀ {x i j}, 4 ≤ w x → x ≤ b i → x ≤ b j → i = j

variable {w : L → ℕ} {b : C → L}

private theorem captured (P : Packing w b) {x : L} {i : C}
    (hx : 4 ≤ w x) (hi : x ≤ b i) : hull (cuts w b) x = b i := by
  refine le_antisymm (hullLe (G := cuts w b) (Or.inr (Or.inr ⟨i, rfl⟩)) hi) ?_
  apply le_sInf
  rintro z ⟨hz, hle⟩
  rcases hz with hz | ⟨hz, hn⟩ | ⟨j, rfl⟩
  · have := P.strict.monotone hle
    omega
  · have he : x = z := by
      by_contra h
      have := P.strict (lt_of_le_of_ne hle h)
      omega
    exact (hn ⟨i, he ▸ hi⟩).elim
  · rw [P.unique hx hi hle]

private theorem levelMono (P : Packing w b) : Monotone (level w) := by
  intro x y h
  have := P.strict.monotone h
  by_cases hy : y = ⊤
  · simp only [level, if_pos hy]
    split <;> omega
  · have hx : x ≠ ⊤ := fun he => hy (top_unique (he ▸ h))
    simp only [level, if_neg hx, if_neg hy]
    omega

private theorem strictClosed (P : Packing w b) {x y : L}
    (fx : hull (cuts w b) x = x) (fy : hull (cuts w b) y = y) (h : x < y) :
    level w x < level w y := by
  have hx : x ≠ ⊤ := fun he => h.not_ge (he ▸ le_top)
  by_cases hy : y = ⊤
  · simp only [level, if_neg hx, if_pos hy]
    omega
  have hw := P.strict h
  by_cases lo : w x < 4
  · simp only [level, if_neg hx, if_neg hy]
    omega
  exfalso
  obtain ⟨z, hg, hz⟩ : ∃ z, cuts w b z ∧ y ≤ z := by
    by_contra hn
    apply hy
    rw [← fy]
    exact top_unique (le_sInf fun z hz => (hn ⟨z, hz⟩).elim)
  have hh := P.strict (h.trans_le hz)
  rcases hg with low | ⟨four, _⟩ | ⟨i, rfl⟩
  · omega
  · omega
  · have he := fx.symm.trans (captured P (by omega) (h.le.trans hz))
    exact h.not_ge (he.symm ▸ hz)

private theorem levelBound (P : Packing w b) (x : L) :
    level w (hull (cuts w b) x) ≤ w x := by
  have small (hg : cuts w b x) (h : w x ≤ 4) :
      level w (hull (cuts w b) x) ≤ w x := by
    have hn : x ≠ ⊤ := by
      rintro rfl
      have := P.large
      omega
    rw [fixed hg, level, if_neg hn]
    exact min_le_right _ _
  rcases lt_trichotomy (w x) 4 with hlo | he | hhi
  · exact small (Or.inl hlo) hlo.le
  · by_cases hb : ∃ i, x ≤ b i
    · obtain ⟨i, hi⟩ := hb
      have hn : b i ≠ ⊤ := by
        intro e
        have h₁ := P.five i
        rw [e] at h₁
        have := P.large
        omega
      rw [captured P he.ge hi, level, if_neg hn, he]
      exact min_le_left _ _
    · exact small (Or.inr (Or.inl ⟨he, hb⟩)) he.le
  · unfold level
    split <;> omega

private theorem realizePacking [Finite E] (P : Packing w b) (a : E → L)
    (generate : ∀ x, generatedBy a (points a x) = x)
    (unitStep : ∀ x e, w (x ⊔ a e) ≤ w x + 1) :
    ∃ M : Matroid E, M.E = Set.univ ∧ HasRank M M.E 5 ∧
      ∃ f : {x : L // hull (cuts w b) x = x} ≃o {S : Set E // M.IsFlat S},
        ∀ x, (f x).1 = points a x.1 ∧ HasRank M (f x).1 (level w x.1) := by
  let G := cuts w b
  let H (S : Set E) := hull G (generatedBy a S)
  have extH (S : Set E) : S ⊆ points a (H S) := (span_le ..).1 (extensive G _)
  have boundH {S T : Set E} (h : S ⊆ points a (H T)) : H S ≤ H T :=
    (hullMono G ((span_le ..).2 h)).trans_eq (idem G _)
  have monoH {S T : Set E} (h : S ⊆ T) : H S ≤ H T := boundH (h.trans (extH T))
  have h0 : H ∅ = ⊥ := by
    change hull G (sSup (a '' ∅)) = ⊥
    rw [Set.image_empty, sSup_empty]
    exact fixed (G := G) (Or.inl (by rw [P.zero]; decide))
  have hnt : (⊥ : L) ≠ ⊤ := by
    intro h
    have hs := P.zero
    rw [h] at hs
    have := P.large
    omega
  let D : RankData E := {
    r := fun S => level w (H S)
    cl := fun S => points a (H S)
    zero := by rw [h0, level, if_neg hnt, P.zero]; decide
    extensive := extH
    mono := fun _ _ h _ he => le_trans he (monoH h)
    bound := fun h => levelMono P (boundH h)
    step := by
      intro S e
      have hle := monoH (Set.subset_insert e S)
      by_cases he : e ∈ points a (H S)
      · rw [if_pos he]
        exact congrArg (level w) (le_antisymm (boundH (Set.insert_subset he (extH S))) hle)
      rw [if_neg he]
      have hlt : H S < H (insert e S) := lt_of_le_not_ge hle (fun h =>
        he ((show a e ≤ H (insert e S) from extH _ (Set.mem_insert _ _)).trans h))
      have lower : level w (H S) < level w (H (insert e S)) :=
        strictClosed P (x := H S) (y := H (insert e S)) (idem G _) (idem G _) hlt
      have upper : level w (H (insert e S)) ≤ 5 := by unfold level; split <;> omega
      change level w (H (insert e S)) = level w (H S) + 1
      by_cases lo : level w (H S) < 4
      · have old : w (H S) = level w (H S) := by
          unfold level at lo ⊢
          split at lo <;> simp_all <;> omega
        have hs : w (generatedBy a S) ≤ w (H S) :=
          P.strict.monotone (extensive G (generatedBy a S))
        have hu : level w (H (insert e S)) ≤ w (generatedBy a S ⊔ a e) := calc
          _ ≤ w (generatedBy a (insert e S)) := levelBound P _
          _ = _ := congrArg w (spanInsert a S e)
        have hstep := unitStep (generatedBy a S) e
        omega
      · omega }
  obtain ⟨M, ground, ranks, flats⟩ := D.realization
  change ∀ S, HasRank M S (level w (H S)) at ranks
  change ∀ S, M.IsFlat S ↔ points a (H S) = S at flats
  have ht : points a (⊤ : L) = Set.univ := Set.eq_univ_of_forall fun _ => le_top
  have htop : H Set.univ = ⊤ := by
    change hull G (generatedBy a Set.univ) = ⊤
    rw [← ht, generate]
    exact top_unique (extensive G _)
  refine ⟨M, ground, ?_, ?_⟩
  · have hr := ranks M.E
    rw [ground, htop] at hr
    simpa only [ground, level, if_pos rfl] using hr
  · have recover (x : {x : L // hull G x = x}) : H (points a x.1) = x.1 := by
      change hull G (generatedBy a (points a x.1)) = x.1
      rw [generate, x.2]
    let f : {x : L // hull G x = x} ≃o {S : Set E // M.IsFlat S} := {
      toFun := fun x => ⟨points a x.1, (flats _).2 (congrArg (points a) (recover x))⟩
      invFun := fun S => ⟨H S.1, idem G _⟩
      left_inv := fun x => Subtype.ext (recover x)
      right_inv := fun S => Subtype.ext ((flats _).1 S.2)
      map_rel_iff' := by
        intro x y
        change points a x.1 ⊆ points a y.1 ↔ x.1 ≤ y.1
        exact ⟨fun h => (generate x.1) ▸ (span_le a _ y.1).2 h,
          fun h _ he => le_trans he h⟩ }
    refine ⟨f, fun x => ⟨rfl, ?_⟩⟩
    change HasRank M (points a x.1) (level w x.1)
    simpa only [recover x] using ranks (points a x.1)

end Coalescence

section Geometry

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K]

abbrev Box := Submodule F (K × K) × Set K
abbrev Ray := {U : Submodule F (K × K) // Module.finrank F U = 1}
abbrev Ground := Ray F K ⊕ K
abbrev Code (k : Type*) := k × k × k × k

def wt (x : Box F K) := Module.finrank F x.1 + x.2.ncard

def atomBox : Ground F K → Box F K
  | .inl U => (U.1, ∅)
  | .inr t => (⊥, {t})

def value (q : ℕ) (c : Code K) (t : K) :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

def block (c : Code K) : Box F K :=
  (Submodule.span F (Set.range fun t : K => (t, value K (Fintype.card F) c t)), {c.1})

/-- Stage 3's intersection presentation, ordered by inclusion in both coordinates. -/
abbrev Family := {x : Box F K // hull (cuts (wt F K) (block F K)) x = x}

private instance [Finite K] : Finite (Ray F K) :=
  Finite.of_injective (fun U : Ray F K => (U.1 : Set (K × K)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

private theorem atomsGenerate (x : Box F K) :
    generatedBy (atomBox F K) (points (atomBox F K) x) = x := by
  let a := atomBox F K
  let z := generatedBy a (points a x)
  have below {e : Ground F K} (h : a e ≤ x) : a e ≤ z :=
    le_sSup (show a e ∈ a '' points a x from ⟨e, h, rfl⟩)
  apply le_antisymm ((span_le ..).2 Subset.rfl)
  change x ≤ z
  constructor
  · intro v hv
    by_cases hn : v = 0
    · subst v; exact z.1.zero_mem
    let U := Submodule.span F ({v} : Set (K × K))
    have hd : Module.finrank F U = 1 := by
      first | exact finrank_span_singleton F hn | exact finrank_span_singleton hn
    let e : Ground F K := .inl ⟨U, hd⟩
    have h : a e ≤ x :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    exact (below h).1 (show v ∈ U from Submodule.subset_span (Set.mem_singleton v))
  · intro t ht
    have h : a (.inr t) ≤ x := ⟨bot_le, Set.singleton_subset_iff.mpr ht⟩
    exact (below h).2 (Set.mem_singleton t)

variable [Fintype K] [FiniteDimensional F K]

private theorem weightStrict : StrictMono (wt F K) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc := Set.ncard_le_ncard hs
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    unfold wt
    omega
  · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    unfold wt
    omega

private theorem atomStep (x : Box F K) (e : Ground F K) :
    wt F K (x ⊔ atomBox F K e) ≤ wt F K x + 1 := by
  cases e with
  | inl U =>
    have h := Submodule.finrank_sup_add_finrank_inf_eq x.1 U.1
    rw [U.2] at h
    change Module.finrank F ↥(x.1 ⊔ U.1) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  | inr t =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {t}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [sup_bot_eq]
    have h : (x.2 ∪ {t}).ncard ≤ x.2.ncard + ({t} : Set K).ncard :=
      Set.ncard_union_le _ _
    rw [Set.ncard_singleton] at h
    omega

private theorem addPower (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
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
    exact addPower K p (n * i) x y
  refine { toFun := value K q c, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x + y) ^ q = x ^ q + y ^ q := by simpa using ha x y 1
    unfold value
    rw [h₁, ha x y 2, ha x y 3]
    ring
  · intro a x
    have hs (i : ℕ) : a ^ (q ^ i) = a := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ q i, pow_mul, ih]
        exact FiniteField.pow_card a
    have hk (i : ℕ) : (algebraMap F K a) ^ (q ^ i) = algebraMap F K a := by
      simpa only [map_pow] using congrArg (algebraMap F K) (hs i)
    have h₁ : (algebraMap F K a) ^ q = algebraMap F K a := by simpa using hk 1
    change value K q c (a • x) = a • value K q c x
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
    rintro a ⟨x, s⟩ hs
    change s = f x at hs
    change a • s = f (a • x)
    rw [hs, map_smul]

private def graphDom (f : K →ₗ[F] K) : graphSpace F K f ≃ₗ[F] K where
  toFun z := z.1.1
  invFun t := ⟨(t, f t), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem graph_eq (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (c : Code K) : (block F K c).1 = graphSpace F K (wordMap F K p n hq c) := by
  let f := wordMap F K p n hq c
  change Submodule.span F (Set.range fun t : K => (t, f t)) = graphSpace F K f
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact rfl
  · rintro ⟨x, y⟩ hy
    change y = f x at hy
    exact Submodule.subset_span ⟨x, Prod.ext rfl hy.symm⟩

open Polynomial

private def poly (q : ℕ) (c : Code K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q ^ 2) c.2.2.2 + monomial (q ^ 3) c.1

private theorem powers {q : ℕ} (hq : 1 < q) :
    q < q ^ 2 ∧ q ^ 2 < q ^ 3 := by
  have step (i : ℕ) : q ^ i < q ^ (i + 1) := Nat.pow_lt_pow_right hq (by omega)
  exact ⟨by simpa using step 1, step 2⟩

private theorem poly_injective {q : ℕ} (hq : 1 < q) :
    Function.Injective (poly K q) := by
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
    h₂.ne, h₂.ne', h₃.ne, h₃.ne', h₁₂.ne, h₁₃.ne, hq₃.ne, hq₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q ^ 2 ≤ D)
    (h₄ : q ^ 3 ≤ D ∨ c.1 = d.1) :
    (poly K q c - poly K q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1n := (lt_of_le_of_lt h₁ hn).ne
  have hqn := (lt_of_le_of_lt h₂ hn).ne
  have h2n := (lt_of_le_of_lt h₃ hn).ne
  rcases h₄ with h | h
  · have h3n := (lt_of_le_of_lt h hn).ne
    simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h3n]
  · simp [poly, Polynomial.coeff_monomial, h1n, hqn, h2n, h]

private theorem rootBound {I : Type*} [Fintype I] {P : Polynomial K}
    (hn : P ≠ 0) (f : I → K) (hf : Function.Injective f)
    (hz : ∀ i, P.eval (f i) = 0) : Fintype.card I ≤ P.natDegree := by
  classical
  let s := (Finset.univ : Finset I).map ⟨f, hf⟩
  have hs : s ⊆ P.roots.toFinset := by
    rintro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ht
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr (hz i))
  calc
    _ = s.card := by simp [s]
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _

private theorem separation (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    {x : Box F K} {c d : Code K} (hw : 4 ≤ wt F K x)
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : c = d := by
  classical
  by_contra hne
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂, h₃⟩ := powers hq'
  have graph (k : Code K) (hk : x ≤ block F K k) (v : x.1) :
      v.1.2 = value K q k v.1.1 := by
    have hm := hk.1 v.2
    rw [graph_eq F K p n hq k] at hm
    exact hm
  let proj (v : x.1) := v.1.1
  have hi : Function.Injective proj := by
    intro v z h
    exact Subtype.ext (Prod.ext h ((graph c hc v).trans
      ((congrArg (value K q c) h).trans (graph c hc z).symm)))
  let P := poly K q c - poly K q d
  have hn : P ≠ 0 := sub_ne_zero.mpr (fun h => hne (poly_injective K hq' h))
  have hr := rootBound K hn proj hi (by
    intro z
    have he := (graph c hc z).symm.trans (graph d hd z)
    simpa [P, proj, poly, value, Polynomial.eval_monomial] using sub_eq_zero.mpr he)
  have hcard : Fintype.card x.1 = q ^ Module.finrank F x.1 := Module.card_eq_pow_finrank
  rw [hcard] at hr
  have dim (i : ℕ) (h : P.natDegree ≤ q ^ i) : Module.finrank F x.1 ≤ i := by
    by_contra! hh
    exact (not_lt_of_ge (hr.trans h)) (Nat.pow_lt_pow_right hq' hh)
  change 4 ≤ Module.finrank F x.1 + x.2.ncard at hw
  have hA : x.2 ⊆ ({c.1} : Set K) := hc.2
  have hB : x.2 ⊆ ({d.1} : Set K) := hd.2
  by_cases h : c.1 = d.1
  · have hsmall := dim 2 (diff_degree K (by omega) h₂.le le_rfl (Or.inr h))
    have haux := Set.ncard_le_ncard hA
    rw [Set.ncard_singleton] at haux
    omega
  · have hsmall := dim 3 (diff_degree K (by omega) (by omega) h₃.le (Or.inl le_rfl))
    have hempty : x.2 = ∅ := by
      ext t
      constructor
      · intro ht
        exact (h ((Set.mem_singleton_iff.mp (hA ht)).symm.trans
          (Set.mem_singleton_iff.mp (hB ht)))).elim
      · intro ht
        exact False.elim ht
    rw [hempty, Set.ncard_empty, Nat.add_zero] at hw
    omega

theorem quartic_realization (dim : Module.finrank F K = 4)
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ HasRank M M.E 5 ∧
      ∃ f : Family F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (f x).1 = points (atomBox F K) x.1 ∧
          HasRank M (f x).1 (level (wt F K) x.1) := by
  apply realizePacking (a := atomBox F K) (generate := atomsGenerate F K)
    (unitStep := atomStep F K)
  refine ⟨weightStrict F K, ?_, ?_, ?_, ?_⟩
  · change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
    simp
  · change 5 < Module.finrank F (⊤ : Submodule F (K × K)) + (Set.univ : Set K).ncard
    have h : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
      simp [Module.finrank_prod, dim]
    omega
  · intro c
    change Module.finrank F (block F K c).1 + ({c.1} : Set K).ncard = 5
    rw [graph_eq F K p n hq, (graphDom F K _).finrank_eq, dim, Set.ncard_singleton]
  · intro x c d hw hc hd
    exact separation F K p n hq hw hc hd

end Geometry
end StageThreeMatroid

open StageThreeMatroid

theorem family_is_matroid (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [FiniteDimensional F K] (dim : Module.finrank F K = 4)
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ HasRank M M.E 5 ∧
      ∃ f : Family F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (f x).1 = points (atomBox F K) x.1 ∧
          HasRank M (f x).1 (level (wt F K) x.1) :=
  quartic_realization F K dim p n hq

end

#print axioms StageThreeMatroid.quartic_realization
#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage-3 lattice with the flats of a rank-five Mathlib matroid, preserving both point sets and flag ranks; I could not run `lake env lean` here.
