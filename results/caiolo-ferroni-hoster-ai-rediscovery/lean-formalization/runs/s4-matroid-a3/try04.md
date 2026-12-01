```lean
import Mathlib

noncomputable section

open scoped Classical

namespace StageThreeMatroid

structure RankData (α : Type*) where
  r : Set α → ℕ
  cl : Set α → Set α
  zero_r : r ∅ = 0
  mono_r : Monotone r
  step : ∀ X e, r (insert e X) ≤ r X + 1
  extensive : ∀ X, X ⊆ cl X
  stable : ∀ X, r (cl X) = r X
  test : ∀ X e, r (insert e X) = r X ↔ e ∈ cl X

private theorem insertSub {α : Type*} {A X : Set α} {e : α}
    (he : e ∈ X) (h : A ⊆ X) : insert e A ⊆ X := by
  rintro y (rfl | hy)
  · exact he
  · exact h hy

private theorem insertCard {α : Type*} [Finite α] {A : Set α} {e : α}
    (h : e ∉ A) : (insert e A).ncard = A.ncard + 1 :=
  Set.ncard_insert_of_notMem h

namespace RankData

variable {α : Type*} [Finite α]

private def IsI (D : RankData α) (I : Set α) := D.r I = I.ncard

private def IsB (D : RankData α) (B : Set α) :=
  D.IsI B ∧ D.r B = D.r Set.univ

private theorem defect (D : RankData α) (A X : Set α) (h : A ⊆ X) :
    D.r X + A.ncard ≤ D.r A + X.ncard := by
  by_cases hb : X ⊆ A
  · rw [le_antisymm h hb]
  obtain ⟨e, he, hn⟩ := Set.not_subset.mp hb
  have hs := insertSub he h
  have hc := insertCard hn
  have hi := defect D (insert e A) X hs
  have hu := D.step A e
  omega
termination_by X.ncard - A.ncard
decreasing_by
  have := Set.ncard_le_ncard hs
  omega

private theorem hereditary (D : RankData α) {I J : Set α}
    (hi : I ⊆ J) (hj : D.IsI J) : D.IsI I := by
  have h₀ := D.defect ∅ I (Set.empty_subset _)
  rw [Set.ncard_empty, D.zero_r] at h₀
  have h₁ := D.defect I J hi
  change D.r J = J.ncard at hj
  change D.r I = I.ncard
  omega

omit [Finite α] in
private theorem fresh (D : RankData α) {A J : Set α} (h : D.r A < D.r J) :
    ∃ e ∈ J, e ∉ D.cl A ∧ D.r (insert e A) = D.r A + 1 := by
  have hn : ¬ J ⊆ D.cl A := by
    intro hs
    have hh := D.mono_r hs
    rw [D.stable] at hh
    omega
  obtain ⟨e, he, hc⟩ := Set.not_subset.mp hn
  have hne := mt (D.test A e).mp hc
  have hl := D.mono_r (Set.subset_insert e A)
  have hu := D.step A e
  exact ⟨e, he, hc, by omega⟩

private theorem extendIn (D : RankData α) (A X : Set α) (hi : D.IsI A)
    (hs : A ⊆ X) :
    ∃ J, A ⊆ J ∧ J ⊆ X ∧ D.IsI J ∧ D.r J = D.r X := by
  by_cases he : D.r A = D.r X
  · exact ⟨A, le_rfl, hs, hi, he⟩
  have hl := lt_of_le_of_ne (D.mono_r hs) he
  obtain ⟨e, hex, hn, hr⟩ := D.fresh hl
  have hnot : e ∉ A := fun h => hn (D.extensive A h)
  have hi' : D.IsI (insert e A) := hr.trans (by
    rw [show D.r A = A.ncard from hi, insertCard hnot])
  obtain ⟨J, hJ, hX, hI, hR⟩ := extendIn D (insert e A) X hi' (insertSub hex hs)
  exact ⟨J, (Set.subset_insert e A).trans hJ, hX, hI, hR⟩
termination_by D.r X - D.r A
decreasing_by omega

private theorem saturated (D : RankData α) {I X : Set α}
    (hi : D.IsI I) (hs : I ⊆ X) (hr : D.r I = D.r X) :
    Maximal (fun J => D.IsI J ∧ J ⊆ X) I := by
  refine ⟨⟨hi, hs⟩, ?_⟩
  intro J h₁ h₂
  have hj : D.IsI J ∧ J ⊆ X := by assumption
  have hij : I ⊆ J := by assumption
  have hc : J.ncard ≤ I.ncard := calc
    J.ncard = D.r J := hj.1.symm
    _ ≤ D.r X := D.mono_r hj.2
    _ = I.ncard := hr.symm.trans hi
  have eqIJ : I = J := by
    by_contra hn
    exact (not_lt_of_ge hc)
      (Set.ncard_lt_ncard (lt_of_le_of_ne hij hn) (Set.toFinite _))
  exact eqIJ.ge

private theorem baseExchange (D : RankData α) {B C : Set α}
    (hb : D.IsB B) (hc : D.IsB C) {e : α} (he : e ∈ B \ C) :
    ∃ f ∈ C \ B, D.IsB (insert f (B \ {e})) := by
  let A := B \ {e}
  have ha : D.IsI A := D.hereditary (show A ⊆ B from fun _ h => h.1) hb.1
  have hnot : e ∉ A := fun h => h.2 rfl
  have hback : insert e A = B := by
    ext x
    by_cases h : x = e <;> simp [A, h, he.1]
  have hcard := insertCard hnot
  rw [hback] at hcard
  have hA : D.r A = A.ncard := ha
  have hB : D.r B = B.ncard := hb.1
  have hC : D.r B = D.r C := hb.2.trans hc.2.symm
  obtain ⟨f, hf, hn, hr⟩ := D.fresh (show D.r A < D.r C by omega)
  have hfA : f ∉ A := fun h => hn (D.extensive A h)
  have hfB : f ∉ B := by
    intro h
    by_cases hfe : f = e
    · exact he.2 (hfe ▸ hf)
    · exact hfA ⟨h, hfe⟩
  refine ⟨f, ⟨hf, hfB⟩, ?_, ?_⟩
  · change D.r (insert f A) = (insert f A).ncard
    rw [hr, hA, insertCard hfA]
  · change D.r (insert f A) = D.r Set.univ
    rw [← hb.2]
    omega

private theorem exchangeProperty (D : RankData α) : Matroid.ExchangeProperty D.IsB := by
  unfold Matroid.ExchangeProperty
  first
  | intros
    apply D.baseExchange <;> solve_by_elim [And.intro]
  | intro B C
    intros
    have swap {e : α} (he : e ∈ B \ C) {P : α → Prop}
        (finish : ∀ f ∈ C \ B, f ≠ e → D.IsB (insert f (B \ {e})) → P f) :
        ∃ f ∈ C \ B, P f := by
      obtain ⟨f, hf, hnew⟩ := D.baseExchange (B := B) (C := C)
        (by assumption) (by assumption) he
      exact ⟨f, hf, finish f hf (fun h => he.2 (h ▸ hf.1)) hnew⟩
    apply swap (by first | assumption | exact ⟨by assumption, by assumption⟩)
    intro f hf hne hnew
    convert hnew using 1 <;> ext z <;>
      simp only [Set.mem_insert_iff, Set.mem_diff, Set.mem_union, Set.mem_singleton_iff] <;>
      grind

private theorem maximalSubset (D : RankData α) (X : Set α) :
    Matroid.ExistsMaximalSubsetProperty D.IsI X := by
  unfold Matroid.ExistsMaximalSubsetProperty
  intro I
  intros
  have hi : D.IsI I := by first | assumption | tauto
  have hs : I ⊆ X := by first | assumption | tauto
  obtain ⟨J, hij, hjx, hj, hr⟩ := D.extendIn I X hi hs
  have hm := D.saturated hj hjx hr
  have hm' : Maximal (fun T : Set α => T ⊆ X ∧ D.IsI T) J := by
    simpa only [and_comm] using hm
  refine ⟨J, ?_⟩
  first
  | solve_by_elim [And.intro]
  | grind [Maximal, Set.mem_Icc, Set.mem_Iic]
  | simp only [Maximal, Set.mem_setOf_eq, Set.mem_Icc, Set.mem_Iic] at hm ⊢
    aesop

private theorem makeMatroid (D : RankData α) :
    ∃ M : Matroid α, M.E = Set.univ ∧ ∀ I, M.Indep I ↔ D.IsI I := by
  have h₀ : D.IsI ∅ := by simp [IsI, D.zero_r]
  have hB : ∃ B, D.IsB B := by
    obtain ⟨B, _, _, hi, hr⟩ := D.extendIn ∅ Set.univ h₀ (Set.empty_subset _)
    exact ⟨B, hi, hr⟩
  have ib (I : Set α) : D.IsI I ↔ ∃ B, D.IsB B ∧ I ⊆ B := by
    constructor
    · intro hi
      obtain ⟨B, hs, _, hb, hr⟩ := D.extendIn I Set.univ hi (Set.subset_univ _)
      exact ⟨B, ⟨hb, hr⟩, hs⟩
    · rintro ⟨B, hb, hs⟩
      exact D.hereditary hs hb.1
  let M : Matroid α := {
    E := Set.univ
    IsBase := D.IsB
    Indep := D.IsI
    indep_iff' := by intro I; exact ib I
    exists_isBase := hB
    isBase_exchange := D.exchangeProperty
    maximality := fun X _ => D.maximalSubset X
    subset_ground := fun B _ => Set.subset_univ B }
  exact ⟨M, rfl, fun _ => Iff.rfl⟩

private theorem realize (D : RankData α) :
    ∃ M : Matroid α, M.E = Set.univ ∧
      (∀ X, M.eRk X = (D.r X : ENat)) ∧
      (∀ X, M.IsFlat X ↔ D.cl X = X) := by
  obtain ⟨M, hE, hInd⟩ := D.makeMatroid
  have ground (X : Set α) : X ⊆ M.E := hE ▸ Set.subset_univ X
  have basis {I X : Set α} (hi : D.IsI I) (hs : I ⊆ X) (hr : D.r I = D.r X) :
      M.IsBasis I X := by
    have hm : Maximal (fun J => M.Indep J ∧ J ⊆ X) I := by
      simpa only [hInd] using D.saturated hi hs hr
    exact ⟨hm, ground X⟩
  have getBasis (X : Set α) : ∃ I, I ⊆ X ∧ D.IsI I ∧ D.r I = D.r X := by
    obtain ⟨I, _, hs, hi, hr⟩ := D.extendIn ∅ X
      (show D.IsI ∅ by simp [IsI, D.zero_r]) (Set.empty_subset _)
    exact ⟨I, hs, hi, hr⟩
  have rankEq (X : Set α) : M.eRk X = (D.r X : ENat) := by
    obtain ⟨I, hs, hi, hr⟩ := getBasis X
    have hb := basis hi hs hr
    calc
      M.eRk X = I.encard := hb.encard_eq_eRk.symm
      _ = (I.ncard : ENat) := (Set.toFinite I).cast_ncard_eq.symm
      _ = _ := congrArg (fun n : ℕ => (n : ENat)) (hi.symm.trans hr)
  have subCl (X : Set α) : X ⊆ M.closure X := by
    have hx := ground X
    exact M.subset_closure X
  have closureEq (X : Set α) : M.closure X = D.cl X := by
    apply le_antisymm
    · intro e he
      apply (D.test X e).mp
      apply le_antisymm _ (D.mono_r (Set.subset_insert e X))
      have hs := insertSub he (subCl X)
      have hm := M.eRk_mono hs
      have hc : M.eRk (M.closure X) = M.eRk X := M.eRk_closure_eq X
      rw [hc, rankEq, rankEq] at hm
      exact_mod_cast hm
    · obtain ⟨I, hs, hi, hr⟩ := getBasis X
      have h₁ := basis hi hs hr
      have h₂ := basis hi (hs.trans (D.extensive X)) (hr.trans (D.stable X).symm)
      have e₁ : M.closure I = M.closure X := h₁.closure_eq_closure
      have e₂ : M.closure I = M.closure (D.cl X) := h₂.closure_eq_closure
      rw [← e₁, e₂]
      exact subCl _
  refine ⟨M, hE, rankEq, fun X => ?_⟩
  rw [← closureEq]
  have hX := ground X
  exact Matroid.isFlat_iff_closure_eq

end RankData

section Cutting

variable {D ι : Type*} [CompleteLattice D]

def caught (B : ι → D) (x : D) := ∃ c, x ≤ B c

def generators (w : D → ℕ) (B : ι → D) (x : D) : Prop :=
  w x < 4 ∨ (w x = 4 ∧ ¬ caught B x) ∨ ∃ c, x = B c

def hull (G : D → Prop) (x : D) := sInf {y | G y ∧ x ≤ y}

private theorem up (G : D → Prop) (x : D) : x ≤ hull G x :=
  le_sInf fun _ h => h.2

private theorem belowGen {G : D → Prop} {x y : D} (hg : G y) (h : x ≤ y) :
    hull G x ≤ y :=
  sInf_le (show y ∈ {z | G z ∧ x ≤ z} from ⟨hg, h⟩)

private theorem fixedGen {G : D → Prop} {x : D} (h : G x) : hull G x = x :=
  le_antisymm (belowGen h le_rfl) (up _ _)

private theorem idem (G : D → Prop) (x : D) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ h => belowGen h.1 (belowGen h.1 h.2)) (up _ _)

/-- Truncate at five, except that a set inside a block is capped at four. -/
def score (w : D → ℕ) (B : ι → D) (x : D) :=
  min (w x) (if caught B x then 4 else 5)

private theorem caughtDown {B : ι → D} {x y : D} (h : x ≤ y) :
    caught B y → caught B x :=
  fun ⟨c, hc⟩ => ⟨c, h.trans hc⟩

private theorem scoreMono {w : D → ℕ} (hw : StrictMono w) (B : ι → D) :
    Monotone (score w B) := by
  intro x y h
  have hm := hw.monotone h
  have hd := caughtDown (B := B) h
  unfold score
  split_ifs <;> first | omega | contradiction | tauto

private theorem scoreStep {w : D → ℕ} (B : ι → D) {x y : D}
    (h : w y ≤ w x + 1) : score w B y ≤ score w B x + 1 := by
  unfold score
  split_ifs <;> omega

/-- The intersection hull is the largest extension with the same score. -/
private theorem cutSpec {w : D → ℕ} {B : ι → D} (hw : StrictMono w)
    (hb : ∀ c, w (B c) = 5)
    (hu : ∀ x, 4 ≤ w x → ∀ c d, x ≤ B c → x ≤ B d → c = d) (x : D) :
    score w B (hull (generators w B) x) = score w B x ∧
    ∀ y, x ≤ y → score w B y = score w B x → y ≤ hull (generators w B) x := by
  have back {y : D} (h : x ≤ y) (hn : w y ≤ w x) : y ≤ x := by
    by_contra hh
    exact (not_lt_of_ge hn) (hw (lt_of_le_not_ge h hh))
  by_cases low : w x < 4
  · rw [fixedGen (show generators w B x from Or.inl low)]
    refine ⟨rfl, ?_⟩
    intro y hxy he
    apply back hxy
    unfold score at he
    split_ifs at he <;> omega
  by_cases cap : caught B x
  · obtain ⟨c, hc⟩ := cap
    have he : hull (generators w B) x = B c := by
      apply le_antisymm (belowGen (show generators w B (B c) from
        Or.inr (Or.inr ⟨c, rfl⟩)) hc)
      apply le_sInf
      rintro y ⟨hg, hxy⟩
      have hm := hw.monotone hxy
      rcases hg with hy | ⟨hy, hn⟩ | ⟨d, rfl⟩
      · omega
      · exact (hn ⟨c, (back hxy (by omega)).trans hc⟩).elim
      · rw [hu x (by omega) c d hc hxy]
    have h4 : score w B x = 4 := by
      simp only [score, if_pos (show caught B x from ⟨c, hc⟩)]
      omega
    rw [he, h4]
    refine ⟨by simp [score, hb, show caught B (B c) from ⟨c, le_rfl⟩], ?_⟩
    intro y hxy hy
    by_cases cy : caught B y
    · obtain ⟨d, hd⟩ := cy
      rw [hu x (by omega) c d hc (hxy.trans hd)]
      exact hd
    · simp only [score, if_neg cy] at hy
      exact (back hxy (by omega)).trans hc
  · by_cases hx : w x = 4
    · rw [fixedGen (show generators w B x from Or.inr (Or.inl ⟨hx, cap⟩))]
      refine ⟨rfl, ?_⟩
      intro y hxy he
      have hn : ¬ caught B y := fun hy => cap (caughtDown hxy hy)
      simp only [score, if_neg hn, if_neg cap, hx] at he
      apply back hxy
      omega
    · have he : hull (generators w B) x = ⊤ := by
        apply top_unique
        apply le_sInf
        rintro y ⟨hg, hxy⟩
        have hm := hw.monotone hxy
        rcases hg with hy | ⟨hy, _⟩ | ⟨c, rfl⟩
        · omega
        · omega
        · exact (cap ⟨c, hxy⟩).elim
      rw [he]
      have ht : ¬ caught B ⊤ := fun h => cap (caughtDown le_top h)
      have hm := hw.monotone (le_top : x ≤ ⊤)
      refine ⟨?_, fun _ _ _ => le_top⟩
      simp only [score, if_neg cap, if_neg ht]
      omega

private theorem fixedScore {w : D → ℕ} {B : ι → D} (hw : StrictMono w)
    (hb : ∀ c, w (B c) = 5) (ht : 5 < w ⊤) {x : D}
    (hf : hull (generators w B) x = x) :
    score w B x = if x = ⊤ then 5 else min 4 (w x) := by
  by_cases he : x = ⊤
  · subst x
    have hn : ¬ caught B ⊤ := by
      rintro ⟨c, hc⟩
      have h := hw.monotone hc
      rw [hb] at h
      omega
    simp [score, hn, min_eq_right ht.le]
  rw [if_neg he]
  by_cases h : caught B x
  · simp [score, h, min_comm]
  have hle : w x ≤ 4 := by
    by_contra! hl
    apply he
    rw [← hf]
    apply top_unique
    apply le_sInf
    rintro y ⟨hg, hxy⟩
    have hm := hw.monotone hxy
    rcases hg with hy | ⟨hy, _⟩ | ⟨c, rfl⟩
    · omega
    · omega
    · exact (h ⟨c, hxy⟩).elim
  simp only [score, if_neg h]
  omega

end Cutting

abbrev Ambient (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

abbrev Line (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {L : Submodule F (K × K) // Module.finrank F L = 1}

abbrev Ground (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Line F K ⊕ K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

private instance [Finite K] : Finite (Line F K) :=
  Finite.of_injective (fun L : Line F K => (L.1 : Set (K × K)))
    (fun _ _ h => Subtype.ext (SetLike.coe_injective h))

def atom : Ground F K → Ambient F K
  | .inl L => (L.1, ∅)
  | .inr a => (⊥, {a})

def carrier (x : Ambient F K) : Set (Ground F K) := {p | atom p ≤ x}

def box (S : Set (Ground F K)) : Ambient F K := sSup (atom '' S)

private theorem adj (S : Set (Ground F K)) (x : Ambient F K) :
    box S ≤ x ↔ S ⊆ carrier x := by
  constructor
  · intro h p hp
    exact (le_sSup (show atom p ∈ atom '' S from ⟨p, hp, rfl⟩)).trans h
  · intro h
    apply sSup_le
    rintro _ ⟨p, hp, rfl⟩
    exact h hp

private theorem boxMono : Monotone (box (F := F) (K := K)) := by
  intro S T h
  exact (adj S _).mpr (h.trans ((adj T _).mp le_rfl))

theorem carrier_le {x y : Ambient F K} : carrier x ⊆ carrier y ↔ x ≤ y := by
  constructor
  · intro h
    constructor
    · intro v hv
      by_cases hz : v = 0
      · simpa only [hz] using y.1.zero_mem
      let L := Submodule.span F ({v} : Set (K × K))
      have hd : Module.finrank F L = 1 := by
        change Module.finrank F ↥(Submodule.span F ({v} : Set (K × K))) = 1
        first | exact finrank_span_singleton F hz | exact finrank_span_singleton hz
      let p : Ground F K := .inl ⟨L, hd⟩
      have hp : p ∈ carrier x :=
        ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
      exact (h hp).1 (Submodule.subset_span (Set.mem_singleton v))
    · intro a ha
      have hp : (Sum.inr a : Ground F K) ∈ carrier x :=
        ⟨bot_le, Set.singleton_subset_iff.mpr ha⟩
      exact (h hp).2 (Set.mem_singleton a)
  · exact fun h _ hp => (show atom _ ≤ _ from hp).trans h

private theorem boxCarrier (x : Ambient F K) : box (carrier x) = x :=
  le_antisymm ((adj _ _).mpr le_rfl) (carrier_le.mp ((adj _ _).mp le_rfl))

private theorem boxInsert (S : Set (Ground F K)) (e : Ground F K) :
    box (insert e S) = box S ⊔ atom e := by
  apply le_antisymm
  · apply (adj _ _).mpr
    exact insertSub (show atom e ≤ box S ⊔ atom e from le_sup_right)
      ((adj S _).mp (le_sup_left : box S ≤ box S ⊔ atom e))
  · apply sup_le (boxMono (Set.subset_insert e S))
    exact ((adj (insert e S) _).mp le_rfl) (Set.mem_insert _ _)

def weight (x : Ambient F K) := Module.finrank F x.1 + x.2.ncard

private theorem weightStrict [FiniteDimensional F K] [Fintype K] :
    StrictMono (weight (F := F) (K := K)) := by
  intro x y h
  have hu : x.1 ≤ y.1 := h.le.1
  have hs : x.2 ≤ y.2 := h.le.2
  have hd := Submodule.finrank_mono hu
  have hc : x.2.ncard ≤ y.2.ncard := Set.ncard_le_ncard hs
  unfold weight
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have hh := Set.ncard_lt_ncard (lt_of_le_of_ne hs hn) (Set.toFinite _)
    omega
  · have hh := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hu he)
    omega

private theorem weightStep [FiniteDimensional F K] [Fintype K]
    (x : Ambient F K) (e : Ground F K) : weight (x ⊔ atom e) ≤ weight x + 1 := by
  cases e with
  | inl L =>
    have h := Submodule.finrank_sup_add_finrank_inf_eq x.1 L.1
    rw [L.2] at h
    change Module.finrank F ↥(x.1 ⊔ L.1) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  | inr e =>
    change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {e}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    have heq : x.2 ∪ {e} = insert e x.2 := by ext; simp
    rw [sup_bot_eq, heq]
    by_cases he : e ∈ x.2
    · rw [Set.insert_eq_of_mem he]
      omega
    · rw [insertCard he]
      omega

abbrev Params (K : Type*) := K × K × K × K

def value {k : Type*} [Field k] (q : ℕ) (c : Params k) (t : k) :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

def block (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F]
    (c : Params K) : Ambient F K :=
  (Submodule.span F {z : K × K | z.2 = value (Fintype.card F) c z.1}, {c.1})

private theorem addPower (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

variable [Fintype F]

private def wordMap (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (c : Params K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (i : ℕ) :
      (x + y) ^ (q ^ i) = x ^ (q ^ i) + y ^ (q ^ i) := by
    rw [show q = p ^ n from hq, ← pow_mul]
    exact addPower p (n*i) x y
  refine { toFun := value q c, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x+y)^q = x^q + y^q := by simpa only [pow_one] using ha x y 1
    simp only [value, h₁, ha x y 2, ha x y 3]
    ring
  · intro s x
    have hs (i : ℕ) : s ^ (q ^ i) = s := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [pow_succ q i, pow_mul, ih]
        exact FiniteField.pow_card s
    have hk (i : ℕ) : (algebraMap F K s) ^ (q ^ i) = algebraMap F K s := by
      simpa only [map_pow] using congrArg (algebraMap F K) (hs i)
    have h₁ : (algebraMap F K s)^q = algebraMap F K s := by
      simpa only [pow_one] using hk 1
    change value q c (s • x) = s • value q c x
    simp only [value, Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graph (f : K →ₗ[F] K) : Submodule F (K × K) where
  carrier := {z | z.2 = f z.1}
  zero_mem' := (map_zero f).symm
  add_mem' := by
    rintro ⟨x,s⟩ ⟨y,t⟩ hs ht
    change s = f x at hs
    change t = f y at ht
    change s+t = f (x+y)
    rw [hs, ht, map_add]
  smul_mem' := by
    rintro a ⟨x,s⟩ hs
    change s = f x at hs
    change a • s = f (a • x)
    rw [hs, map_smul]

private def graphDom (f : K →ₗ[F] K) : graph f ≃ₗ[F] K where
  toFun z := z.1.1
  invFun x := ⟨(x, f x), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.2.symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem graphEq (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (c : Params K) : (block F K c).1 = graph (wordMap p n hq c) := by
  change Submodule.span F {z : K × K | z.2 = value (Fintype.card F) c z.1} = _
  exact le_antisymm (Submodule.span_le.mpr fun _ h => h)
    (fun _ h => Submodule.subset_span h)

open Polynomial

private def codePoly {k : Type*} [Field k] (q : ℕ) (c : Params k) : Polynomial k :=
  monomial 1 c.2.1 + monomial q c.2.2.1 +
    monomial (q ^ 2) c.2.2.2 + monomial (q ^ 3) c.1

private theorem powers {q : ℕ} (hq : 1 < q) :
    q < q ^ 2 ∧ q ^ 2 < q ^ 3 := by
  have step (i : ℕ) : q^i < q^(i+1) := Nat.pow_lt_pow_right hq (Nat.lt_succ_self _)
  exact ⟨by simpa using step 1, step 2⟩

private theorem poly_injective {k : Type*} [Field k] {q : ℕ} (hq : 1 < q) :
    Function.Injective (codePoly (k := k) q) := by
  obtain ⟨h₂,h₃⟩ := powers hq
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have hq₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,l⟩ h
  have ha := congrArg (fun P : Polynomial k => P.coeff (q^3)) h
  have hu := congrArg (fun P : Polynomial k => P.coeff 1) h
  have hv := congrArg (fun P : Polynomial k => P.coeff q) h
  have hw := congrArg (fun P : Polynomial k => P.coeff (q^2)) h
  simp [codePoly, coeff_monomial, hq.ne, hq.ne', h₂.ne, h₂.ne', h₃.ne, h₃.ne',
    h₁₂.ne, h₁₃.ne, hq₃.ne, hq₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem diff_degree {k : Type*} [Field k] {q D : ℕ} {c d : Params k}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q^2 ≤ D) (h₄ : q^3 ≤ D ∨ c.1 = d.1) :
    (codePoly q c - codePoly q d).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h1n := (lt_of_le_of_lt h₁ hn).ne
  have hqn := (lt_of_le_of_lt h₂ hn).ne
  have h2n := (lt_of_le_of_lt h₃ hn).ne
  rcases h₄ with h | h
  · have h3n := (lt_of_le_of_lt h hn).ne
    simp [codePoly, coeff_monomial, h1n, hqn, h2n, h3n]
  · simp [codePoly, coeff_monomial, h1n, hqn, h2n, h]

variable [Fintype K] [FiniteDimensional F K]

/-- At weight four the containing block is unique. Sharing the auxiliary
point cancels the highest coefficient of the difference polynomial. -/
private theorem separate (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (x : Ambient F K) (hx : 4 ≤ weight x) (c d : Params K)
    (hc : x ≤ block F K c) (hd : x ≤ block F K d) : c = d := by
  classical
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂,h₃⟩ := powers hq'
  let proj (z : x.1) := z.1.1
  have onGraph (b : Params K) (h : x ≤ block F K b) (z : x.1) :
      z.1.2 = value q b (proj z) := by
    have hm := h.1 z.2
    rw [graphEq p n hq] at hm
    exact hm
  have hinj : Function.Injective proj := by
    intro z t ht
    exact Subtype.ext (Prod.ext ht ((onGraph c hc z).trans
      ((congrArg (value q c) ht).trans (onGraph c hc t).symm)))
  by_contra hn
  let P := codePoly q c - codePoly q d
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun he => hn (poly_injective hq' he))
  let s := Finset.univ.image proj
  have hs : s ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    have hv := (onGraph c hc z).symm.trans (onGraph d hd z)
    simpa [P, codePoly, value, eval_monomial] using sub_eq_zero.mpr hv
  have bound : q ^ Module.finrank F x.1 ≤ P.natDegree := calc
    _ = Fintype.card x.1 := (Module.card_eq_pow_finrank :
      Fintype.card x.1 = Fintype.card F ^ Module.finrank F x.1).symm
    _ = s.card := by simp [s, Finset.card_image_of_injective _ hinj]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
  have dimBound (j : ℕ) (h : P.natDegree ≤ q^j) : Module.finrank F x.1 ≤ j := by
    by_contra! hl
    exact (not_lt_of_ge (bound.trans h)) (Nat.pow_lt_pow_right hq' hl)
  change 4 ≤ Module.finrank F x.1 + x.2.ncard at hx
  have hsc : x.2 ⊆ {c.1} := hc.2
  have hsd : x.2 ⊆ {d.1} := hd.2
  by_cases tag : c.1 = d.1
  · have hh := dimBound 2 (diff_degree (by omega) h₂.le le_rfl (Or.inr tag))
    have ht := Set.ncard_le_ncard hsc
    rw [Set.ncard_singleton] at ht
    omega
  · have hh := dimBound 3 (diff_degree (by omega) (by omega) h₃.le (Or.inl le_rfl))
    have hempty : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact tag ((show t = c.1 from hsc ht).symm.trans (show t = d.1 from hsd ht))
    rw [hempty, Set.ncard_empty] at hx
    omega

abbrev Flat (F K : Type*) [Field F] [Field K] [Algebra F K] [Fintype F] :=
  {x : Ambient F K // hull (generators weight (block F K)) x = x}

def flatRank (x : Flat F K) : ℕ :=
  if x.val = ⊤ then 5 else min 4 (weight x.val)

theorem realization (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (h4 : Module.finrank F K = 4) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      ∃ f : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (f x).1 = carrier x.1 ∧ M.eRk (f x).1 = (flatRank x : ENat) := by
  let B := block F K
  let G := generators weight B
  have hw : StrictMono (weight (F := F) (K := K)) := weightStrict
  have hb (c : Params K) : weight (B c) = 5 := by
    change Module.finrank F (block F K c).1 + ({c.1} : Set K).ncard = 5
    rw [graphEq p n hq, (graphDom _).finrank_eq, h4, Set.ncard_singleton]
  have ht : 5 < weight (⊤ : Ambient F K) := by
    have hd : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
      simp [Module.finrank_prod, h4]
    change 5 < Module.finrank F (⊤ : Submodule F (K × K)) + _
    omega
  have spec := cutSpec hw hb (separate p n hq)
  let D : RankData (Ground F K) := {
    r := fun S => score weight B (box S)
    cl := fun S => carrier (hull G (box S))
    zero_r := by
      have h : box (∅ : Set (Ground F K)) = ⊥ := by simp [box]
      have hz : weight (⊥ : Ambient F K) = 0 := by
        change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
        simp
      simp [h, score, hz]
    mono_r := (scoreMono hw B).comp boxMono
    step := by
      intro S e
      rw [boxInsert]
      exact scoreStep B (weightStep _ _)
    extensive := fun S => (adj S _).mp (up G _)
    stable := by
      intro S
      rw [boxCarrier]
      exact (spec (box S)).1
    test := by
      intro S e
      rw [boxInsert]
      constructor
      · intro he
        exact (le_sup_right : atom e ≤ box S ⊔ atom e).trans
          ((spec (box S)).2 _ le_sup_left he)
      · intro he
        apply le_antisymm _ (scoreMono hw B le_sup_left)
        exact (scoreMono hw B (sup_le (up G (box S)) he)).trans_eq (spec (box S)).1 }
  obtain ⟨M, hE, hr, hf⟩ := D.realize
  have liftFlat (x : Flat F K) : M.IsFlat (carrier x.1) := by
    apply (hf _).mpr
    change carrier (hull G (box (carrier x.1))) = _
    rw [boxCarrier, show hull G x.1 = x.1 from x.2]
  let f : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S} := {
    toFun := fun x => ⟨carrier x.1, liftFlat x⟩
    invFun := fun S => ⟨hull G (box S.1), idem G _⟩
    left_inv := by
      intro x
      exact Subtype.ext ((congrArg (hull G) (boxCarrier x.1)).trans x.2)
    right_inv := fun S => Subtype.ext ((hf S.1).mp S.2)
    map_rel_iff' := by intro x y; exact carrier_le }
  have topCarrier : carrier (⊤ : Ambient F K) = Set.univ :=
    Set.eq_univ_of_forall (fun p => (show atom p ≤ (⊤ : Ambient F K) from le_top))
  have topFixed : hull G (⊤ : Ambient F K) = ⊤ := top_unique (up G _)
  refine ⟨M, hE, ?_, f, ?_⟩
  · rw [hE, hr]
    change (score weight B (box Set.univ) : ENat) = 5
    rw [← topCarrier, boxCarrier, fixedScore hw hb ht topFixed, if_pos rfl] <;> rfl
  · intro x
    refine ⟨rfl, ?_⟩
    change M.eRk (carrier x.1) = _
    rw [hr]
    change (score weight B (box (carrier x.1)) : ENat) = (flatRank x : ENat)
    rw [boxCarrier]
    apply congrArg (fun k : ℕ => (k : ENat))
    have hs := fixedScore hw hb ht x.2
    by_cases hx : x.val = ⊤
    · simpa only [flatRank, if_pos hx] using hs
    · simpa only [flatRank, if_neg hx] using hs

end StageThreeMatroid

open StageThreeMatroid

theorem family_is_matroid (F K : Type*) [Field F] [Fintype F]
    [Field K] [Algebra F K] [Fintype K] [FiniteDimensional F K]
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)
    (h4 : Module.finrank F K = 4) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      ∃ f : Flat F K ≃o {S : Set (Ground F K) // M.IsFlat S},
        ∀ x, (f x).1 = carrier x.1 ∧ M.eRk (f x).1 = (flatRank x : ENat) :=
  realization p n hq h4

#print axioms StageThreeMatroid.carrier_le
#print axioms StageThreeMatroid.realization
#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage-3 closed sets, with their flag-counting ranks, with exactly the flats of a rank-five Mathlib matroid on the projective and auxiliary points.
