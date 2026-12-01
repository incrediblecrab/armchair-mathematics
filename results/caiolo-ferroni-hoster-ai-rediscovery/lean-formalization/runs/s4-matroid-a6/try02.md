```lean
import Mathlib

noncomputable section

open Set
open scoped Classical

namespace Stage3Matroid

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private theorem nc_insert {A : Type*} [Finite A] {s : Set A} {a : A}
    (h : a ∉ s) : (insert a s).ncard = s.ncard + 1 :=
  Set.ncard_insert_of_notMem h

private theorem cast_nc {A : Type*} [Finite A] (s : Set A) :
    (s.ncard : ℕ∞) = s.encard :=
  (Set.toFinite s).cast_ncard_eq

private theorem eq_of_cards {A : Type*} [Finite A] {s t : Set A}
    (h : s ⊆ t) (hc : t.ncard ≤ s.ncard) : s = t := by
  by_contra hn
  exact (not_lt_of_ge hc) (Set.ncard_lt_ncard (lt_of_le_of_ne h hn) (Set.toFinite _))

local macro "fill_indep_axiom" : tactic => `(tactic|
  first
  | assumption
  | exact Set.toFinite _
  | solve | intros; apply Set.subset_univ
  | solve | intros; solve_by_elim
  | solve | intros; exact?
  | solve | intros; aesop)

/-- Realize a finite rank function together with its prescribed closure.
Equal rank on a nested pair is tested by containment in that closure. -/
private theorem realize {A : Type*} [Finite A]
    (r : Set A → ℕ) (cl : Set A → Set A)
    (zero : r ∅ = 0) (mono : Monotone r)
    (step : ∀ X a, r (insert a X) ≤ r X + 1)
    (same : ∀ X Y, X ⊆ Y → (r Y = r X ↔ Y ⊆ cl X)) :
    ∃ M : Matroid A, M.E = univ ∧
      (∀ X, M.eRk X = (r X : ℕ∞)) ∧ ∀ X, M.closure X = cl X := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  let P (I : Set A) := I.ncard = r I
  have emp : P ∅ := by simp [P, zero]
  have extensive (X : Set A) : X ⊆ cl X := (same X X Subset.rfl).mp rfl
  have loss (X : Set A) (s : Finset A) :
      r (X ∪ (s : Set A)) + X.ncard ≤ r X + (X ∪ (s : Set A)).ncard := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have he : X ∪ ((insert a s : Finset A) : Set A) = insert a (X ∪ (s : Set A)) := by
        ext t
        simp [or_left_comm, or_assoc, or_comm]
      rw [he]
      by_cases hm : a ∈ X ∪ (s : Set A)
      · simpa only [Set.insert_eq_of_mem hm] using ih
      · rw [nc_insert hm]
        have := step (X ∪ (s : Set A)) a
        omega
  have loss' {X Y : Set A} (h : X ⊆ Y) :
      r Y + X.ncard ≤ r X + Y.ncard := by
    have e : X ∪ Y = Y := sup_eq_right.mpr h
    simpa [e] using loss X Y.toFinset
  have upper (X : Set A) : r X ≤ X.ncard := by
    simpa [zero] using loss' (Set.empty_subset X)
  have down {I J : Set A} (hj : P J) (h : I ⊆ J) : P I := by
    have := loss' h
    have := upper I
    change J.ncard = r J at hj
    change I.ncard = r I
    omega
  have grow {I Y : Set A} (h : r I < r Y) :
      ∃ a ∈ Y \ I, r (insert a I) = r I + 1 := by
    have hn : ¬ Y ⊆ cl I := by
      intro hy
      have he := (same I (I ∪ Y) Set.subset_union_left).mpr
        (Set.union_subset (extensive I) hy)
      have hm := mono (show Y ⊆ I ∪ Y from Set.subset_union_right)
      omega
    obtain ⟨a, ha, hout⟩ : ∃ a ∈ Y, a ∉ cl I := by
      by_contra! hh
      exact hn hh
    have hne : r (insert a I) ≠ r I :=
      fun he => hout ((same I _ (Set.subset_insert ..)).mp he (Set.mem_insert ..))
    have hm := mono (Set.subset_insert a I)
    have hs := step I a
    exact ⟨a, ⟨ha, fun hi => hout (extensive I hi)⟩, by omega⟩
  have enlarge {I Y : Set A} (hi : P I) (h : r I < r Y) :
      ∃ a ∈ Y \ I, P (insert a I) := by
    obtain ⟨a, ha, he⟩ := grow h
    exact ⟨a, ha, (nc_insert ha.2).trans ((congrArg (· + 1) hi).trans he.symm)⟩
  have aug {I J : Set A} (hi : P I) (hj : P J) (h : I.ncard < J.ncard) :
      ∃ a ∈ J \ I, P (insert a I) := by
    apply enlarge hi
    change I.ncard = r I at hi
    change J.ncard = r J at hj
    omega
  have aug' {I J : Set A} (hi : P I) (hj : P J) (h : I.encard < J.encard) :
      ∃ a ∈ J \ I, P (insert a I) := by
    rw [← cast_nc I, ← cast_nc J] at h
    exact aug hi hj (by exact_mod_cast h)
  have extend (Y I : Set A) (hi : P I) (his : I ⊆ Y) :
      ∃ J, P J ∧ I ⊆ J ∧ J ⊆ Y ∧ r J = r Y := by
    suffices H : ∀ n : ℕ, ∀ L : Set A, P L → L ⊆ Y → r Y ≤ r L + n →
        ∃ J, P J ∧ L ⊆ J ∧ J ⊆ Y ∧ r J = r Y by
      exact H (r Y) I hi his (by omega)
    intro n
    induction n with
    | zero =>
      intro L hl hly hr
      exact ⟨L, hl, Subset.rfl, hly, le_antisymm (mono hly) (by omega)⟩
    | succ n ih =>
      intro L hl hly hr
      rcases (mono hly).lt_or_eq with h | he
      · obtain ⟨a, ha, he⟩ := grow h
        have hp : P (insert a L) :=
          (nc_insert ha.2).trans ((congrArg (· + 1) hl).trans he.symm)
        obtain ⟨J, hj, hsub, hJY, hrJ⟩ :=
          ih (insert a L) hp (Set.insert_subset ha.1 hly) (by omega)
        exact ⟨J, hj, (Set.subset_insert a L).trans hsub, hJY, hrJ⟩
      · exact ⟨L, hl, Subset.rfl, hly, he⟩
  have maxExt (I Y : Set A) (hi : P I) (his : I ⊆ Y) :
      ∃ J, I ⊆ J ∧ Maximal (fun L => P L ∧ L ⊆ Y) J := by
    obtain ⟨J, hj, hij, hjy, he⟩ := extend Y I hi his
    refine ⟨J, hij, ⟨hj, hjy⟩, ?_⟩
    intro L
    intros
    have hL : P L ∧ L ⊆ Y := by assumption
    have hJL : J ⊆ L := by assumption
    have eq := eq_of_cards hJL (show L.ncard ≤ J.ncard from
      hL.1.le.trans ((mono hL.2).trans (he.symm.trans hj.symm).le))
    first | exact eq.ge | exact eq.symm | exact eq
  have full {I : Set A} (hi : P I) (hr : r I = r univ) : Maximal P I := by
    refine ⟨hi, ?_⟩
    intro J
    intros
    have hj : P J := by assumption
    have hij : I ⊆ J := by assumption
    have he := eq_of_cards hij (show J.ncard ≤ I.ncard from
      hj.le.trans ((mono (Set.subset_univ J)).trans (hr.symm.trans hi.symm).le))
    first | exact he.ge | exact he.symm | exact he
  have maxAug {I B : Set A} (hi : P I) (hn : ¬ Maximal P I) (hb : Maximal P B) :
      ∃ a ∈ B \ I, P (insert a I) := by
    have hB : r B = r univ := by
      by_contra hne
      obtain ⟨a, ha, hp⟩ := enlarge hb.1
        (lt_of_le_of_ne (mono (Set.subset_univ B)) hne)
      have hs : insert a B ⊆ B := by
        first
        | exact hb.2 hp (Set.subset_insert ..)
        | exact hb.2 _ hp (Set.subset_insert ..)
        | exact (hb.2 hp (Set.subset_insert ..)).le
      exact ha.2 (hs (Set.mem_insert ..))
    apply enlarge hi
    rw [hB]
    exact lt_of_le_of_ne (mono (Set.subset_univ I)) (fun he => hn (full hi he))
  let D : IndepMatroid A := by
    first
    | apply IndepMatroid.ofFinite (E := (univ : Set A)) (Indep := P) <;> fill_indep_axiom
    | apply IndepMatroid.ofFinite (univ : Set A) P <;> fill_indep_axiom
    | apply IndepMatroid.mk (E := (univ : Set A)) (Indep := P) <;> fill_indep_axiom
  let M := D.matroid
  have hE : M.E = univ := rfl
  have hp (I : Set A) : M.Indep I ↔ P I := by
    first | rfl | exact D.matroid_indep_iff
  have ground (Y : Set A) : Y ⊆ M.E := hE.symm ▸ Set.subset_univ Y
  have basisOf {I Y : Set A} (hi : P I) (hIY : I ⊆ Y) (he : r I = r Y) :
      M.IsBasis I Y := by
    have hind := (hp I).mpr hi
    have hYE := ground Y
    have eqI {J : Set A} (hj : M.Indep J) (hij : I ⊆ J) (hjy : J ⊆ Y) : I = J := by
      apply eq_of_cards hij
      have hcI : I.ncard = r I := hi
      have hcJ : J.ncard = r J := (hp J).mp hj
      have := mono hjy
      omega
    have hm : Maximal (fun J : Set A => M.Indep J ∧ J ⊆ Y) I := by
      refine ⟨⟨hind, hIY⟩, ?_⟩
      intro J h₁ h₂
      have hj : M.Indep J ∧ J ⊆ Y := by assumption
      have hij : I ⊆ J := by assumption
      have e := eqI hj.1 hij hj.2
      first | exact e.ge | exact e.symm | exact e
    first
    | exact ⟨hm, hYE⟩
    | exact ⟨hYE, hm⟩
    | exact hm
    | obtain ⟨J, hJ, hij⟩ : ∃ J, M.IsBasis J Y ∧ I ⊆ J := by
        first
        | exact hind.subset_isBasis_of_subset hIY hYE
        | exact hind.subset_isBasis_of_subset hIY
        | exact?
        | have h : ∃ J, I ⊆ J ∧ M.IsBasis J Y := by exact?
          obtain ⟨J, hsub, hb⟩ := h
          exact ⟨J, hb, hsub⟩
      exact (eqI hJ.indep hij hJ.subset).symm ▸ hJ
  have rank (X : Set A) : M.eRk X = (r X : ℕ∞) := by
    obtain ⟨I, hi, _, hiX, he⟩ := extend X ∅ emp (Set.empty_subset X)
    have hb := basisOf hi hiX he
    have hcard : I.encard = M.eRk X := by
      first | exact hb.encard_eq_eRk | exact? | symm; exact?
    calc
      M.eRk X = I.encard := hcard.symm
      _ = (I.ncard : ℕ∞) := (cast_nc I).symm
      _ = (r X : ℕ∞) := by rw [(show I.ncard = r I from hi).trans he]
  have incl (S : Set A) : S ⊆ M.closure S := by
    have hSE := ground S
    first | exact M.subset_closure S hSE | exact M.subset_closure S | exact?
  refine ⟨M, hE, rank, ?_⟩
  intro X
  apply le_antisymm
  · apply (same X _ (incl X)).mp
    have he : M.eRk (M.closure X) = M.eRk X := by
      first | exact M.eRk_closure_eq X | simpa | exact?
    rw [rank, rank] at he
    exact_mod_cast he
  · obtain ⟨I, hi, _, hiX, he⟩ := extend X ∅ emp (Set.empty_subset X)
    have hcl : r (cl X) = r X := (same X _ (extensive X)).mpr Subset.rfl
    have hb := basisOf hi (hiX.trans (extensive X)) (he.trans hcl.symm)
    have hs : cl X ⊆ M.closure I := by
      first
      | exact hb.subset_closure
      | rw [hb.closure_eq_closure]; exact incl _
      | exact?
    apply hs.trans
    first | exact M.closure_mono hiX | exact?

section Coalescence

variable {L A C : Type*} [CompleteLattice L]

def cuts (w : L → ℕ) (b : C → L) (x : L) : Prop :=
  w x < 4 ∨ (w x = 4 ∧ ¬ ∃ i, x ≤ b i) ∨ ∃ i, x = b i

def hull (G : L → Prop) (x : L) : L := sInf {y | G y ∧ x ≤ y}

abbrev Model (w : L → ℕ) (b : C → L) :=
  {x : L // hull (cuts w b) x = x}

def level (w : L → ℕ) (x : L) : ℕ :=
  if x = ⊤ then 5 else min 4 (w x)

private theorem ext_hull (G : L → Prop) (x : L) : x ≤ hull G x :=
  le_sInf fun _ h => h.2

private theorem hull_le {G : L → Prop} {x y : L} (hy : G y) (h : x ≤ y) :
    hull G x ≤ y := sInf_le (show y ∈ {z | G z ∧ x ≤ z} from ⟨hy, h⟩)

private theorem mono_hull (G : L → Prop) : Monotone (hull G) :=
  fun _ _ h => le_sInf fun _ hz => hull_le hz.1 (h.trans hz.2)

private theorem idem_hull (G : L → Prop) (x : L) : hull G (hull G x) = hull G x :=
  le_antisymm (le_sInf fun _ h => hull_le h.1 (hull_le h.1 h.2)) (ext_hull _ _)

def points (a : A → L) (x : L) : Set A := {e | a e ≤ x}
def boxSpan (a : A → L) (S : Set A) : L := sSup (a '' S)

private theorem adj (a : A → L) (S : Set A) (x : L) :
    boxSpan a S ≤ x ↔ S ⊆ points a x := by
  constructor
  · intro h e he
    exact (le_sSup (show a e ∈ a '' S from ⟨e, he, rfl⟩)).trans h
  · intro h
    exact sSup_le fun _ ⟨e, he, eq⟩ => eq ▸ h he

private theorem span_ins (a : A → L) (S : Set A) (e : A) :
    boxSpan a (insert e S) = boxSpan a S ⊔ a e := by
  apply le_antisymm
  · apply (adj ..).mpr
    intro t ht
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact le_sup_right
    · exact ((adj a S _).mp le_rfl ht : a t ≤ boxSpan a S).trans le_sup_left
  · have hs := (adj a (insert e S) _).mp le_rfl
    exact sup_le ((adj ..).mpr ((Set.subset_insert e S).trans hs)) (hs (Set.mem_insert ..))

private theorem coalesce [Finite A] (a : A → L) (w : L → ℕ) (b : C → L)
    (generate : ∀ x, boxSpan a (points a x) = x)
    (strict : StrictMono w) (bottom : w ⊥ = 0) (top : 5 < w ⊤)
    (addPoint : ∀ x e, w (x ⊔ a e) ≤ w x + 1)
    (bw : ∀ i, w (b i) = 5)
    (uniqueBlock : ∀ x, 4 ≤ w x → ∀ i j, x ≤ b i → x ≤ b j → i = j) :
    ∃ M : Matroid A, M.E = univ ∧ M.eRk M.E = 5 ∧
      ∃ φ : Model w b ≃o {S : Set A // M.closure S = S},
        ∀ x, (φ x).1 = points a x.1 ∧ M.eRk (φ x).1 = (level w x.1 : ℕ∞) := by
  let G := cuts w b
  let H := hull G
  have fixed {x : L} (h : G x) : H x = x :=
    le_antisymm (hull_le h le_rfl) (ext_hull _ _)
  have casesH (x : L) :
      (w x < 4 ∧ H x = x) ∨
      (4 ≤ w x ∧ ∃ i, x ≤ b i ∧ H x = b i) ∨
      (w x = 4 ∧ (¬ ∃ i, x ≤ b i) ∧ H x = x) ∨
      (4 < w x ∧ H x = ⊤) := by
    by_cases small : w x < 4
    · exact Or.inl ⟨small, fixed (Or.inl small)⟩
    right
    have four : 4 ≤ w x := by omega
    have eqOrd {y : L} (h : x ≤ y) (hy : w y ≤ 4) : x = y := by
      by_contra hn
      have := strict (lt_of_le_of_ne h hn)
      omega
    by_cases captured : ∃ i, x ≤ b i
    · obtain ⟨i, hi⟩ := captured
      refine Or.inl ⟨four, i, hi, le_antisymm
        (hull_le (G := G) (Or.inr (Or.inr ⟨i, rfl⟩)) hi) ?_⟩
      apply le_sInf
      rintro y ⟨hg, hxy⟩
      rcases hg with low | ⟨hy, hn⟩ | ⟨j, rfl⟩
      · have := strict.monotone hxy
        omega
      · exact (hn ⟨i, (eqOrd hxy hy.le).symm ▸ hi⟩).elim
      · rw [uniqueBlock x four i j hi hxy]
    right
    by_cases eq4 : w x = 4
    · exact Or.inl ⟨eq4, captured, fixed (Or.inr (Or.inl ⟨eq4, captured⟩))⟩
    refine Or.inr ⟨by omega, top_unique ?_⟩
    apply le_sInf
    rintro y ⟨hg, hxy⟩
    have hm := strict.monotone hxy
    rcases hg with low | ⟨hy, _⟩ | ⟨i, rfl⟩
    · omega
    · omega
    · exact (captured ⟨i, hxy⟩).elim
  have listed (x : L) : H x = ⊤ ∨ G (H x) := by
    rcases casesH x with ⟨h, e⟩ | ⟨_, i, _, e⟩ | ⟨h, hn, e⟩ | ⟨_, e⟩
    · exact Or.inr (e.symm ▸ (show G x from Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨i, e⟩))
    · exact Or.inr (e.symm ▸ (show G x from Or.inr (Or.inl ⟨h, hn⟩)))
    · exact Or.inl e
  have levelStrict {x y : L} (hx : x = ⊤ ∨ G x) (hy : y = ⊤ ∨ G y)
      (h : x < y) : level w x < level w y := by
    have hxt : x ≠ ⊤ := fun he => (not_lt_of_ge le_top) (he ▸ h : ⊤ < y)
    rw [level, if_neg hxt]
    by_cases hyt : y = ⊤
    · rw [level, if_pos hyt]; omega
    rw [level, if_neg hyt]
    have hw := strict h
    have gx := hx.resolve_left hxt
    have gy := hy.resolve_left hyt
    by_cases low : w x < 4
    · omega
    rcases gy with ly | ⟨hy4, _⟩ | ⟨j, rfl⟩
    · omega
    · omega
    · rcases gx with lx | ⟨_, hn⟩ | ⟨i, rfl⟩
      · omega
      · exact (hn ⟨j, h.le⟩).elim
      · rw [bw, bw] at hw
        omega
  have bounds (x : L) :
      min 4 (w x) ≤ level w (H x) ∧ level w (H x) ≤ w x ∧ level w (H x) ≤ 5 := by
    have nt {y : L} (hy : w y ≤ 5) : y ≠ ⊤ := fun he => by rw [he] at hy; omega
    rcases casesH x with ⟨h, e⟩ | ⟨h, i, _, e⟩ | ⟨h, _, e⟩ | ⟨h, e⟩
    · rw [e, level, if_neg (nt (by omega))]
      omega
    · rw [e, level, if_neg (nt (bw i).le), bw]
      omega
    · rw [e, level, if_neg (nt (by omega))]
      omega
    · simp [e, level] <;> omega
  let c (S : Set A) := H (boxSpan a S)
  let r (S : Set A) := level w (c S)
  have cm : Monotone c := by
    intro S T h
    exact mono_hull G ((adj ..).mpr (h.trans ((adj a T _).mp le_rfl)))
  have rm : Monotone r := by
    intro S T h
    rcases (cm h).lt_or_eq with lt | eq
    · exact (levelStrict (listed _) (listed _) lt).le
    · exact (congrArg (level w) eq).le
  have same (S T : Set A) (h : S ⊆ T) :
      r T = r S ↔ T ⊆ points a (c S) := by
    constructor
    · intro he
      have eq : c S = c T := by
        by_contra hn
        exact (levelStrict (listed _) (listed _) (lt_of_le_of_ne (cm h) hn)).ne he.symm
      exact (adj ..).mp ((ext_hull G (boxSpan a T)).trans_eq eq.symm)
    · intro ht
      have h' := mono_hull G ((adj ..).mpr ht)
      have hc : c T ≤ c S := h'.trans_eq (idem_hull G _)
      exact congrArg (level w) (le_antisymm hc (cm h))
  have unit (S : Set A) (e : A) : r (insert e S) ≤ r S + 1 := by
    have h₁ := bounds (boxSpan a S)
    have h₂ := bounds (boxSpan a (insert e S))
    have h₃ := addPoint (boxSpan a S) e
    rw [← span_ins] at h₃
    change level w (H (boxSpan a (insert e S))) ≤ level w (H (boxSpan a S)) + 1
    omega
  have empty : r ∅ = 0 := by
    have eq : boxSpan a ∅ = ⊥ := le_antisymm ((adj ..).mpr (Set.empty_subset _)) bot_le
    have hh := (bounds (boxSpan a ∅)).2.1
    rw [eq, bottom] at hh
    change level w (H (boxSpan a ∅)) = 0
    rw [eq]
    omega
  obtain ⟨M, hE, rank, closure⟩ :=
    realize r (fun S => points a (c S)) empty rm unit same
  have allPts : points a ⊤ = univ := Set.eq_univ_of_forall (fun _ => le_top)
  have whole : boxSpan a univ = ⊤ := allPts ▸ generate ⊤
  have ht : H ⊤ = ⊤ := top_unique (ext_hull G ⊤)
  let φ : Model w b ≃o {S : Set A // M.closure S = S} :=
    { toFun := fun x => ⟨points a x.1, by
        rw [closure]
        change points a (H (boxSpan a (points a x.1))) = _
        rw [generate, show H x.1 = x.1 from x.2]⟩
      invFun := fun S => ⟨c S.1, idem_hull G _⟩
      left_inv := fun x => Subtype.ext (by
        change H (boxSpan a (points a x.1)) = x.1
        rw [generate]
        exact x.2)
      right_inv := fun S => Subtype.ext ((closure S.1).symm.trans S.2)
      map_rel_iff' := by
        intro x y
        change points a x.1 ⊆ points a y.1 ↔ x.1 ≤ y.1
        rw [← adj, generate] }
  refine ⟨M, hE, ?_, φ, ?_⟩
  · rw [hE, rank]
    simp [r, c, whole, ht, level]
  · intro x
    refine ⟨rfl, ?_⟩
    change M.eRk (points a x.1) = _
    rw [rank]
    change (level w (H (boxSpan a (points a x.1))) : ℕ∞) = _
    rw [generate, show H x.1 = x.1 from x.2]

end Coalescence

abbrev Ambient (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  Submodule F (K × K) × Set K

/-- A geometric point is a line, not a choice of nonzero vector on the line. -/
abbrev Ground (F K : Type*) [Field F] [Field K] [Algebra F K] :=
  {U : Submodule F (K × K) // Module.finrank F U = 1} ⊕ K

abbrev Code (K : Type*) := K × K × K × K

variable {F K : Type*} [Field F] [Field K] [Algebra F K]

def weight (x : Ambient F K) := Module.finrank F x.1 + Nat.card x.2

def atomBox : Ground F K → Ambient F K
  | .inl U => (U.1, ∅)
  | .inr a => (⊥, {a})

private theorem generates (x : Ambient F K) :
    boxSpan atomBox (points atomBox x) = x := by
  let S := points atomBox x
  have incl := (adj atomBox S _).mp le_rfl
  refine le_antisymm ((adj ..).mpr Subset.rfl) ⟨?_, ?_⟩
  · intro v hv
    by_cases hz : v = 0
    · exact hz.symm ▸ (boxSpan atomBox S).1.zero_mem
    let L := Submodule.span F ({v} : Set (K × K))
    have hd : Module.finrank F L = 1 := by
      first | exact finrank_span_singleton F hz | exact finrank_span_singleton hz | exact?
    let e : Ground F K := .inl ⟨L, hd⟩
    have hm : e ∈ S :=
      ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv), Set.empty_subset _⟩
    have he : atomBox e ≤ boxSpan atomBox S := incl hm
    exact he.1 (Submodule.subset_span (Set.mem_singleton v))
  · intro t ht
    let e : Ground F K := .inr t
    have hm : e ∈ S := ⟨bot_le, Set.singleton_subset_iff.mpr ht⟩
    have he : atomBox e ≤ boxSpan atomBox S := incl hm
    exact he.2 (Set.mem_singleton t)

variable [Fintype F] [Fintype K] [FiniteDimensional F K]

private instance : Finite (Submodule F (K × K)) :=
  Finite.of_injective (fun U : Submodule F (K × K) => (U : Set (K × K)))
    SetLike.coe_injective

private theorem weight_eq (x : Ambient F K) :
    weight x = Module.finrank F x.1 + x.2.ncard := by
  classical
  unfold weight
  apply congrArg (Module.finrank F x.1 + ·)
  first
  | rfl
  | exact Nat.card_coe_set_eq _
  | exact?
  | let s := x.2.toFinset
    have he : (s : Set K) = x.2 := by ext; simp [s]
    rw [← he, Set.ncard_coe_finset]
    change Nat.card ↥s = s.card
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem strict_weight : StrictMono (weight (F := F) (K := K)) := by
  intro x y h
  have hd := Submodule.finrank_mono h.le.1
  have hs := Set.ncard_le_ncard h.le.2
  by_cases he : x.1 = y.1
  · have hn : x.2 ≠ y.2 := fun e => h.ne (Prod.ext he e)
    have := Set.ncard_lt_ncard (lt_of_le_of_ne h.le.2 hn) (Set.toFinite _)
    simp only [weight_eq]
    omega
  · have := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne h.le.1 he)
    simp only [weight_eq]
    omega

private theorem point_step (x : Ambient F K) (e : Ground F K) :
    weight (x ⊔ atomBox e) ≤ weight x + 1 := by
  simp only [weight_eq]
  rcases e with U | a
  · have hd : Module.finrank F ↥(x.1 ⊔ U.1) + Module.finrank F ↥(x.1 ⊓ U.1) =
        Module.finrank F x.1 + Module.finrank F U.1 := by
      first | exact Submodule.finrank_sup_add_finrank_inf_eq .. | exact?
    rw [U.2] at hd
    change Module.finrank F ↥(x.1 ⊔ U.1) + (x.2 ∪ ∅).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    rw [Set.union_empty]
    omega
  · change Module.finrank F ↥(x.1 ⊔ ⊥) + (x.2 ∪ {a}).ncard ≤
      Module.finrank F x.1 + x.2.ncard + 1
    have he : x.2 ∪ {a} = insert a x.2 := by ext; simp [or_comm]
    rw [sup_bot_eq, he]
    by_cases hm : a ∈ x.2
    · rw [Set.insert_eq_of_mem hm]; omega
    · rw [nc_insert hm]; omega

section Graphs

open Polynomial

private def poly (q : ℕ) (c : Code K) : Polynomial K :=
  monomial 1 c.2.1 + monomial q c.2.2.1 + monomial (q ^ 2) c.2.2.2 +
    monomial (q ^ 3) c.1

def value (q : ℕ) (c : Code K) (t : K) :=
  c.2.1 * t + c.2.2.1 * t ^ q + c.2.2.2 * t ^ (q ^ 2) + c.1 * t ^ (q ^ 3)

private theorem ev (q : ℕ) (c : Code K) (t : K) : (poly q c).eval t = value q c t := by
  simp [poly, value, eval_monomial]

def block (F : Type*) [Field F] [Fintype F] [Algebra F K] (c : Code K) : Ambient F K :=
  (Submodule.span F (Set.range fun t : K => (t, value (Fintype.card F) c t)), {c.1})

private theorem add_power (p : ℕ) [ExpChar K p] (n : ℕ) (x y : K) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p n]
    simp only [pow_mul, ih]
    exact map_add (frobenius K p) _ _

variable (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n)

private def word (c : Code K) : K →ₗ[F] K := by
  let q := Fintype.card F
  have ha (x y : K) (i : ℕ) :
      (x+y)^(q^i) = x^(q^i) + y^(q^i) := by
    rw [show q = p^n from hq, ← pow_mul]
    exact add_power p (n*i) x y
  refine { toFun := value q c, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    have h₁ : (x+y)^q = x^q + y^q := by simpa using ha x y 1
    simp only [value, h₁, ha x y 2, ha x y 3]
    ring
  · intro s x
    have hs (i : ℕ) : s ^ (q ^ i) = s := by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ q i, pow_mul, ih]; exact FiniteField.pow_card s
    have hk (i : ℕ) : (algebraMap F K s)^(q^i) = algebraMap F K s := by
      simpa only [map_pow] using congrArg (algebraMap F K) (hs i)
    have h₁ : (algebraMap F K s)^q = algebraMap F K s := by simpa using hk 1
    change value q c (s • x) = s • value q c x
    simp only [value, Algebra.smul_def, mul_pow, h₁, hk 2, hk 3]
    ring

private def graph (c : Code K) : K →ₗ[F] K × K :=
  (LinearMap.id : K →ₗ[F] K).prod (word p n hq c)

private theorem graph_range (c : Code K) : (block F c).1 = (graph p n hq c).range := by
  change Submodule.span F ((graph p n hq c).range : Set (K × K)) = _
  exact Submodule.span_eq _

include hq in
private theorem on_graph (c : Code K) {z : K × K} (hz : z ∈ (block F c).1) :
    z.2 = value (Fintype.card F) c z.1 := by
  rw [graph_range p n hq] at hz
  obtain ⟨t, rfl⟩ := hz
  rfl

include hq in
private theorem weight_block (hd : Module.finrank F K = 4) (c : Code K) :
    weight (block F c) = 5 := by
  have hi : Function.Injective (graph p n hq c) := fun _ _ h => congrArg Prod.fst h
  rw [weight_eq]
  change Module.finrank F (block F c).1 + ({c.1} : Set K).ncard = 5
  rw [graph_range p n hq, ← (LinearEquiv.ofInjective _ hi).finrank_eq, hd, Set.ncard_singleton]

private theorem powers {q : ℕ} (h : 1 < q) : q < q^2 ∧ q^2 < q^3 := by
  have H (i : ℕ) : q^i < q^(i+1) := Nat.pow_lt_pow_right h (Nat.lt_succ_self _)
  exact ⟨by simpa using H 1, H 2⟩

private theorem poly_inj {q : ℕ} (hq : 1 < q) : Function.Injective (poly (K := K) q) := by
  obtain ⟨h₂,h₃⟩ := powers hq
  have h₁₂ := hq.trans h₂
  have h₁₃ := h₁₂.trans h₃
  have hq₃ := h₂.trans h₃
  rintro ⟨a,u,v,w⟩ ⟨b,i,j,k⟩ h
  have coef (m : ℕ) := congrArg (fun P : Polynomial K => P.coeff m) h
  have ha := coef (q^3)
  have hu := coef 1
  have hv := coef q
  have hw := coef (q^2)
  simp [poly, coeff_monomial, hq.ne, hq.ne', h₂.ne, h₂.ne', h₃.ne, h₃.ne',
    h₁₂.ne, h₁₂.ne', h₁₃.ne, h₁₃.ne', hq₃.ne, hq₃.ne'] at ha hu hv hw
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hw))

private theorem degree_bound {q D : ℕ} {c d : Code K}
    (h₁ : 1 ≤ D) (h₂ : q ≤ D) (h₃ : q^2 ≤ D) (h₄ : q^3 ≤ D ∨ c.1 = d.1) :
    (poly q c - poly q d).natDegree ≤ D := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  have h1m := (lt_of_le_of_lt h₁ hm).ne
  have hqm := (lt_of_le_of_lt h₂ hm).ne
  have h2m := (lt_of_le_of_lt h₃ hm).ne
  rcases h₄ with h | h
  · have h3m := (lt_of_le_of_lt h hm).ne
    simp [poly, coeff_monomial, h1m, hqm, h2m, h3m]
  · simp [poly, coeff_monomial, h1m, hqm, h2m, h]

include hq in
private theorem separated (x : Ambient F K) (hx : 4 ≤ weight x)
    (c d : Code K) (hc : x ≤ block F c) (hd : x ≤ block F d) : c = d := by
  classical
  by_contra hn
  let q := Fintype.card F
  have hq' : 1 < q := Fintype.one_lt_card
  obtain ⟨h₂,h₃⟩ := powers hq'
  let P := poly q c - poly q d
  have hp : P ≠ 0 := sub_ne_zero.mpr (fun he => hn (poly_inj hq' he))
  let f : x.1 → K := fun z => z.1.1
  have eqc (z : x.1) : z.1.2 = value q c (f z) := on_graph p n hq c (hc.1 z.2)
  have eqd (z : x.1) : z.1.2 = value q d (f z) := on_graph p n hq d (hd.1 z.2)
  have inj : Function.Injective f := by
    intro z t ht
    exact Subtype.ext (Prod.ext ht ((eqc z).trans ((congrArg (value q c) ht).trans (eqc t).symm)))
  let s := Finset.univ.image f
  have card : s.card = q ^ Module.finrank F x.1 := by
    rw [show s = Finset.univ.image f from rfl, Finset.card_image_of_injective _ inj,
      Finset.card_univ]
    exact Module.card_eq_pow_finrank
  have sub : s ⊆ P.roots.toFinset := by
    intro t ht
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    change (poly q c - poly q d).eval (f z) = 0
    rw [eval_sub, ev, ev, ← eqc z, ← eqd z, sub_self]
  have bound : q ^ Module.finrank F x.1 ≤ P.natDegree := by
    rw [← card]
    exact (Finset.card_le_card sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
  rw [weight_eq] at hx
  have hsc : x.2 ⊆ ({c.1} : Set K) := hc.2
  have hsd : x.2 ⊆ ({d.1} : Set K) := hd.2
  by_cases tag : c.1 = d.1
  · have ht := Set.ncard_le_ncard hsc
    rw [Set.ncard_singleton] at ht
    have hdim : 2 < Module.finrank F x.1 := by omega
    exact (Nat.pow_lt_pow_right hq' hdim).not_ge
      (bound.trans (degree_bound (by omega) h₂.le le_rfl (Or.inr tag)))
  · have empty : x.2 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact tag ((show t = c.1 from hsc ht).symm.trans (show t = d.1 from hsd ht))
    rw [empty, Set.ncard_empty, Nat.add_zero] at hx
    exact (Nat.pow_lt_pow_right hq' (show 3 < Module.finrank F x.1 by omega)).not_ge
      (bound.trans (degree_bound (by omega) (by omega) h₃.le (Or.inl le_rfl)))

end Graphs

/-- The subspace/auxiliary-set intersection presentation used in stage 3. -/
abbrev Family (F K : Type*) [Field F] [Fintype F] [Field K] [Algebra F K] :=
  Model (weight (F := F) (K := K)) (block F)

end Stage3Matroid

open Stage3Matroid

/-- The same order isomorphism identifies the underlying point sets and
their ranks, so it preserves flags with any prescribed list of ranks. -/
theorem family_is_matroid (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K]
    [Algebra F K] [FiniteDimensional F K] (hd : Module.finrank F K = 4)
    (p n : ℕ) [ExpChar K p] (hq : Fintype.card F = p ^ n) :
    ∃ M : Matroid (Ground F K), M.E = Set.univ ∧ M.eRk M.E = 5 ∧
      ∃ φ : Family F K ≃o {S : Set (Ground F K) // M.closure S = S},
        ∀ x, (φ x).1 = points atomBox x.1 ∧
          M.eRk (φ x).1 = (level weight x.1 : ℕ∞) := by
  classical
  apply Stage3Matroid.coalesce atomBox weight (block F) Stage3Matroid.generates
    Stage3Matroid.strict_weight
  · rw [Stage3Matroid.weight_eq]
    change Module.finrank F (⊥ : Submodule F (K × K)) + (∅ : Set K).ncard = 0
    simp
  · rw [Stage3Matroid.weight_eq]
    change 5 < Module.finrank F (⊤ : Submodule F (K × K)) + (Set.univ : Set K).ncard
    have h : Module.finrank F (⊤ : Submodule F (K × K)) = 8 := by
      simp [Module.finrank_prod, hd]
    omega
  · exact Stage3Matroid.point_step
  · exact Stage3Matroid.weight_block p n hq hd
  · exact Stage3Matroid.separated p n hq

end

#print axioms family_is_matroid
```

`family_is_matroid` identifies the stage‑3 lattice, preserving point sets and flag ranks, with the flats of a rank‑five Mathlib matroid; the revised file was not compiler-checked here.
