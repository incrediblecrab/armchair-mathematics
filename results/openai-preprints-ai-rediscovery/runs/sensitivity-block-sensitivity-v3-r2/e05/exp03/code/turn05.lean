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
theorem independent_certificates_le_sensitivityAt
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (cert : Finset I → Finset I)
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, ∀ y : I → Bool,
      (∀ i ∈ cert B, y i = flip x B i) → f y ≠ f x)
    (hind : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint (cert A) B) :
    ∃ y : I → Bool, f y = f x ∧ J.card ≤ sensitivityAt f y := by
  classical
  let U := J.biUnion id
  let Z := U.powerset.filter fun S => f (flip x S) = f x
  have hflip0 : flip x ∅ = x := by
    funext i
    simp [flip]
  have hZ : (∅ : Finset I) ∈ Z :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by rw [hflip0]⟩
  obtain ⟨S, hSZ, hmax⟩ := Z.exists_max_image Finset.card ⟨∅, hZ⟩
  have hs : S ⊆ U ∧ f (flip x S) = f x := by simpa [Z] using hSZ
  have hmiss (B : {B // B ∈ J}) : ∃ i, i ∈ B.val ∧ i ∉ S := by
    by_contra! h
    apply hc B.val B.property (flip x S) ?_ hs.2
    intro i hi
    by_cases hib : i ∈ B.val
    · simp [flip, hib, h i hib]
    · have his : i ∉ S := by
        intro his
        have hiU : i ∈ J.biUnion id := hs.1 his
        obtain ⟨A, hA, hiA⟩ := Finset.mem_biUnion.mp hiU
        have hne : B.val ≠ A := by
          intro he
          exact hib (he.symm ▸ hiA)
        exact Finset.disjoint_left.mp (hind B.val B.property A hA hne) hi hiA
      simp [flip, hib, his]
  choose g hg hn using hmiss
  have hsing (i : I) (hiU : i ∈ U) (his : i ∉ S) :
      f (flip (flip x S) {i}) ≠ f (flip x S) := by
    have hiZ : insert i S ∉ Z := by
      intro hm
      have hle := hmax (insert i S) hm
      simp [his] at hle
    have hne : f (flip x (insert i S)) ≠ f x := by
      intro he
      exact hiZ (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiU hs.1), he⟩)
    have hflip : flip (flip x S) {i} = flip x (insert i S) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [flip, his]
      · simp [flip, hk]
    rwa [hflip, hs.2]
  let D : Finset I :=
    Finset.univ.filter fun i => f (flip (flip x S) {i}) ≠ f (flip x S)
  let F : ↥J → ↥D :=
    fun B => ⟨g B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hsing _ (Finset.mem_biUnion.mpr ⟨B.val, B.property, hg B⟩) (hn B)⟩⟩
  have hF : Function.Injective F := by
    intro A B hab
    have he : g A = g B := congrArg Subtype.val hab
    by_contra hAB
    have hne : A.val ≠ B.val := fun h => hAB (Subtype.ext h)
    exact Finset.disjoint_left.mp (hd A.val A.property B.val B.property hne)
      (hg A) (he.symm ▸ hg B)
  refine ⟨flip x S, hs.2, ?_⟩
  change J.card ≤ D.card
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective F hF

noncomputable def bdDeriv {I : Type} (f : (I → Bool) → Bool) (i : I)
    (x : I → Bool) : Bool :=
  decide (f (flip x {i}) ≠ f x)

def bdDegLE {I : Type} : ℕ → ((I → Bool) → Bool) → Prop
  | 0, f => ∀ x y, f x = f y
  | d + 1, f => ∀ i, bdDegLE d (bdDeriv f i)

noncomputable def bdMon {I : Type} (A : Finset I) (x : I → Bool) : Bool :=
  decide (∀ i ∈ A, x i = true)

noncomputable def bdEval {I : Type} : List (Finset I) → (I → Bool) → Bool
  | [], _ => false
  | A :: p, x => Bool.xor (bdMon A x) (bdEval p x)

def bdHasANF {I : Type} (d : ℕ) (f : (I → Bool) → Bool) : Prop :=
  ∃ p : List (Finset I), (∀ A ∈ p, A.card ≤ d) ∧ ∀ x, f x = bdEval p x

theorem bd_deg_const {I : Type} (d : ℕ) (b : Bool) :
    bdDegLE d (fun _ : I → Bool => b) := by
  induction d generalizing b with
  | zero => intro x y; rfl
  | succ d ih =>
    intro i
    have hz : bdDeriv (fun _ : I → Bool => b) i = fun _ => false := by
      funext x
      simp [bdDeriv]
    rw [hz]
    exact ih false

theorem bd_deriv_xor {I : Type} (f g : (I → Bool) → Bool) (i : I) :
    bdDeriv (fun x => Bool.xor (f x) (g x)) i =
      fun x => Bool.xor (bdDeriv f i x) (bdDeriv g i x) := by
  have key (a b c e : Bool) :
      decide (Bool.xor a c ≠ Bool.xor b e) =
        Bool.xor (decide (a ≠ b)) (decide (c ≠ e)) := by
    cases a <;> cases b <;> cases c <;> cases e <;> simp [Bool.xor]
  funext x
  exact key (f (flip x {i})) (f x) (g (flip x {i})) (g x)

theorem bd_deg_xor {I : Type} (d : ℕ) (f g : (I → Bool) → Bool)
    (hf : bdDegLE d f) (hg : bdDegLE d g) :
    bdDegLE d (fun x => Bool.xor (f x) (g x)) := by
  induction d generalizing f g with
  | zero =>
    intro x y
    change Bool.xor (f x) (g x) = Bool.xor (f y) (g y)
    rw [hf x y, hg x y]
  | succ d ih =>
    intro i
    rw [bd_deriv_xor]
    exact ih _ _ (hf i) (hg i)

theorem bd_mon_insert {I : Type} (i : I) (A : Finset I) (x : I → Bool) :
    bdMon (insert i A) x = (x i && bdMon A x) := by
  classical
  cases h : x i <;> simp [bdMon, h]

theorem bd_mon_flip_out {I : Type} (A : Finset I) (i : I) (hi : i ∉ A)
    (x : I → Bool) : bdMon A (flip x {i}) = bdMon A x := by
  classical
  have hn (j : I) (hj : j ∈ A) : j ≠ i := fun e => hi (e ▸ hj)
  have he : (∀ j ∈ A, flip x {i} j = true) ↔ ∀ j ∈ A, x j = true := by
    constructor <;> intro h j hj <;> simpa [flip, hn j hj] using h j hj
  simp [bdMon, he]

theorem bd_mon_deriv_in {I : Type} (A : Finset I) (i : I) (hi : i ∈ A) :
    bdDeriv (bdMon A) i = bdMon (A.erase i) := by
  classical
  funext x
  have h (z : I → Bool) : bdMon A z = (z i && bdMon (A.erase i) z) := by
    simpa only [Finset.insert_erase hi] using bd_mon_insert i (A.erase i) z
  rw [bdDeriv, h (flip x {i}), h x, bd_mon_flip_out (A.erase i) i (by simp) x]
  have he : flip x {i} i = !(x i) := by simp [flip]
  rw [he]
  cases x i <;> cases bdMon (A.erase i) x <;> simp

theorem bd_deg_mon {I : Type} (d : ℕ) (A : Finset I) (hA : A.card ≤ d) :
    bdDegLE d (bdMon A) := by
  classical
  induction d generalizing A with
  | zero =>
    have he : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst A
    intro x y
    simp [bdMon]
  | succ d ih =>
    intro i
    by_cases hi : i ∈ A
    · rw [bd_mon_deriv_in A i hi]
      apply ih
      have hh := Finset.card_erase_lt_of_mem hi
      omega
    · have he : bdDeriv (bdMon A) i = fun _ => false := by
        funext x
        simp [bdDeriv, bd_mon_flip_out A i hi x]
      rw [he]
      exact bd_deg_const d false

theorem bd_deg_eval {I : Type} (p : List (Finset I)) (d : ℕ)
    (hp : ∀ A ∈ p, A.card ≤ d) : bdDegLE d (bdEval p) := by
  induction p with
  | nil => exact bd_deg_const d false
  | cons A p ih =>
    exact bd_deg_xor d _ _ (bd_deg_mon d A (hp A (by simp)))
      (ih (fun B hB => hp B (List.mem_cons_of_mem _ hB)))

theorem bd_deg_of_anf {I : Type} (d : ℕ) (f : (I → Bool) → Bool)
    (h : bdHasANF d f) : bdDegLE d f := by
  obtain ⟨p, hp, he⟩ := h
  rw [funext he]
  exact bd_deg_eval p d hp

theorem bd_eval_append {I : Type} (p q : List (Finset I)) (x : I → Bool) :
    bdEval (p ++ q) x = Bool.xor (bdEval p x) (bdEval q x) := by
  induction p with
  | nil => simp [bdEval]
  | cons A p ih =>
    simp only [List.cons_append, bdEval, ih]
    cases bdMon A x <;> cases bdEval p x <;> cases bdEval q x <;> rfl

theorem bd_eval_var {I : Type} (i : I) (p : List (Finset I)) (x : I → Bool) :
    bdEval (p.map (insert i)) x = (x i && bdEval p x) := by
  classical
  induction p with
  | nil => simp [bdEval]
  | cons A p ih =>
    simp only [List.map_cons, bdEval, bd_mon_insert, ih]
    cases x i <;> simp

theorem bd_anf_const {I : Type} (d : ℕ) (b : Bool) :
    bdHasANF d (fun _ : I → Bool => b) := by
  cases b
  · exact ⟨[], by simp, fun _ => rfl⟩
  · refine ⟨[∅], by simp, ?_⟩
    intro x
    simp [bdEval, bdMon]

theorem bd_anf_xor {I : Type} {d : ℕ} {f g : (I → Bool) → Bool}
    (hf : bdHasANF d f) (hg : bdHasANF d g) :
    bdHasANF d (fun x => Bool.xor (f x) (g x)) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hh⟩ := hg
  refine ⟨p ++ q, ?_, ?_⟩
  · intro A hA
    rcases List.mem_append.mp hA with h | h
    · exact hp A h
    · exact hq A h
  · intro x
    change Bool.xor (f x) (g x) = bdEval (p ++ q) x
    rw [bd_eval_append, he x, hh x]

theorem bd_anf_var {I : Type} {d : ℕ} {f : (I → Bool) → Bool}
    (i : I) (hf : bdHasANF d f) :
    bdHasANF (d + 1) (fun x => x i && f x) := by
  classical
  obtain ⟨p, hp, he⟩ := hf
  refine ⟨p.map (insert i), ?_, ?_⟩
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hp _ hA) 1)
  · intro x
    change (x i && f x) = bdEval (p.map (insert i)) x
    rw [bd_eval_var, he x]

noncomputable def bdMask {I : Type} (S : Finset I) (x : I → Bool) (i : I) : Bool :=
  if i ∈ S then x i else false

theorem bd_mask_step {I : Type} (f : (I → Bool) → Bool) (S : Finset I)
    (i : I) (hi : i ∉ S) (x : I → Bool) :
    f (bdMask (insert i S) x) =
      Bool.xor (f (bdMask S x)) (x i && bdDeriv f i (bdMask S x)) := by
  classical
  cases hx : x i with
  | false =>
    have he : bdMask (insert i S) x = bdMask S x := by
      funext j
      by_cases hj : j = i
      · subst j; simp [bdMask, hi, hx]
      · simp [bdMask, hj]
    simp [he]
  | true =>
    have he : bdMask (insert i S) x = flip (bdMask S x) {i} := by
      funext j
      by_cases hj : j = i
      · subst j; simp [bdMask, hi, hx, flip]
      · simp [bdMask, hj, flip]
    rw [he]
    simp only [Bool.true_and, bdDeriv]
    cases f (flip (bdMask S x) {i}) <;> cases f (bdMask S x) <;> simp

theorem bd_anf_on_mask {I : Type} (d : ℕ) (f : (I → Bool) → Bool)
    (hf : bdDegLE d f) (S : Finset I) :
    bdHasANF d (fun x => f (bdMask S x)) := by
  classical
  induction d generalizing f S with
  | zero =>
    have he : (fun x => f (bdMask S x)) = fun _ => f (fun _ => false) := by
      funext x
      exact hf _ _
    rw [he]
    exact bd_anf_const 0 _
  | succ d ih =>
    induction S using Finset.induction_on with
    | empty =>
      have he (x : I → Bool) : bdMask ∅ x = fun _ => false := by
        funext j
        simp [bdMask]
      simpa only [he] using bd_anf_const (I := I) (d + 1) (f (fun _ => false))
    | @insert i S hi hs =>
      simpa only [bd_mask_step f S i hi] using
        bd_anf_xor hs (bd_anf_var i (ih (bdDeriv f i) (hf i) S))

theorem bd_iff_anf {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool) :
    bdDegLE d f ↔ bdHasANF d f := by
  constructor
  · intro h
    have he (x : I → Bool) : bdMask Finset.univ x = x := by
      funext j
      simp [bdMask]
    simpa only [he] using bd_anf_on_mask d f h (Finset.univ : Finset I)
  · exact bd_deg_of_anf d f

noncomputable def bdSupp {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset (I → Bool) :=
  Finset.univ.filter fun x => f x = true

noncomputable def bdStar {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) : Finset I :=
  Finset.univ.filter fun i => f (flip x {i}) ≠ f x

noncomputable def bdRel {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    Finset I :=
  Finset.univ.filter fun i => ∃ x, i ∈ bdStar f x

@[simp] theorem bd_mem_star {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) :
    i ∈ bdStar f x ↔ f (flip x {i}) ≠ f x := by
  classical
  simp [bdStar]

theorem bd_star_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (bdStar f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem bd_star_sub_rel {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    bdStar f x ⊆ bdRel f := by
  classical
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi⟩

theorem bd_flip_insert {I : Type} (x : I → Bool) (B : Finset I) (i : I)
    (hi : i ∉ B) : flip x (insert i B) = flip (flip x B) {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem bd_flip_twice {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext j
  by_cases h : j = i <;> simp [flip, h]

theorem bd_flip_comm {I : Type} (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  by_cases h : i = j
  · subst j
    rfl
  · funext a
    by_cases ha : a = i
    · subst a
      simp [flip, h]
    · by_cases hb : a = j
      · subst a
        simp [flip, Ne.symm h]
      · simp [flip, ha, hb]

theorem bd_flip_inert {I : Type} (f : (I → Bool) → Bool) (B : Finset I)
    (h : ∀ i ∈ B, ∀ x, f (flip x {i}) = f x) (x : I → Bool) :
    f (flip x B) = f x := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he : flip x ∅ = x := by funext j; simp [flip]
    rw [he]
  | @insert i B hi ih =>
    rw [bd_flip_insert _ _ _ hi, h i (Finset.mem_insert_self _ _)]
    exact ih (fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem bd_const_of_no_cross {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (h : ∀ i x, f (flip x {i}) = f x) : ∀ x y, f x = f y := by
  classical
  intro x y
  let B := Finset.univ.filter fun j => x j ≠ y j
  have he : flip x B = y := by
    funext j
    cases hx : x j <;> cases hy : y j <;> simp [flip, B, hx, hy]
  exact he ▸ (bd_flip_inert f B (fun i _ => h i) x).symm

theorem bd_deriv_supp_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (i : I) :
    (bdSupp (bdDeriv f i)).card ≤ 2 * (bdSupp f).card := by
  classical
  let S := bdSupp f
  let T := S.image (fun x => flip x {i})
  have hsub : bdSupp (bdDeriv f i) ⊆ S ∪ T := by
    intro x hx
    have hc : f (flip x {i}) ≠ f x := by
      simpa [bdSupp, bdDeriv] using hx
    cases he : f x with
    | true => exact Finset.mem_union_left _ (by simpa [S, bdSupp] using he)
    | false =>
      have ht : f (flip x {i}) = true := by
        cases hh : f (flip x {i}) <;> simp_all
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨flip x {i}, by simpa [S, bdSupp] using ht, bd_flip_twice x i⟩)
  calc
    _ ≤ (S ∪ T).card := Finset.card_le_card hsub
    _ ≤ S.card + T.card := Finset.card_union_le S T
    _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
    _ = _ := by simp [S, two_mul]

theorem bd_full_supp {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hn : ∃ x, f x = true) (hc : ∀ x y, f x = f y) :
    bdSupp f = Finset.univ := by
  classical
  obtain ⟨y, hy⟩ := hn
  ext x
  simp [bdSupp, hc x y, hy]

theorem bd_min_weight {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (hd : bdDegLE d f) (hn : ∃ x, f x = true) :
    Fintype.card (I → Bool) ≤ 2 ^ d * (bdSupp f).card := by
  classical
  induction d generalizing f with
  | zero => simp [bd_full_supp f hn hd]
  | succ d ih =>
    by_cases h : ∃ i x, f (flip x {i}) ≠ f x
    · obtain ⟨i, x, hx⟩ := h
      have hw := ih (bdDeriv f i) (hd i) ⟨x, by simpa [bdDeriv] using hx⟩
      calc
        _ ≤ 2 ^ d * (bdSupp (bdDeriv f i)).card := hw
        _ ≤ 2 ^ d * (2 * (bdSupp f).card) :=
          Nat.mul_le_mul_left _ (bd_deriv_supp_le f i)
        _ = _ := by rw [pow_succ]; ring
    · push Not at h
      rw [bd_full_supp f hn (bd_const_of_no_cross f h), Finset.card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)

theorem bd_relevant_bound {I : Type} [Fintype I] (d : ℕ) (f : (I → Bool) → Bool)
    (hd : bdDegLE (d + 1) f) : (bdRel f).card ≤ 2 ^ d * sensitivity f := by
  classical
  let T := Fintype.card (I → Bool)
  have he : (∑ i : I, (bdSupp (bdDeriv f i)).card) =
      ∑ x : I → Bool, sensitivityAt f x := by
    simp only [bdSupp, sensitivityAt, Finset.card_eq_sum_ones, Finset.sum_filter,
      bdDeriv, decide_eq_true_eq]
    exact Finset.sum_comm
  have ht : 0 < T := Fintype.card_pos
  have hsum : (bdRel f).card * T ≤ (2 ^ d * sensitivity f) * T := calc
    _ = ∑ _i ∈ bdRel f, T := by simp
    _ ≤ ∑ i ∈ bdRel f, 2 ^ d * (bdSupp (bdDeriv f i)).card := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hi).2
      exact bd_min_weight d _ (hd i) ⟨x, by simpa [bdDeriv] using (bd_mem_star f x i).mp hx⟩
    _ ≤ ∑ i : I, 2 ^ d * (bdSupp (bdDeriv f i)).card := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intros
      exact Nat.zero_le _
    _ = 2 ^ d * ∑ x : I → Bool, sensitivityAt f x := by rw [← Finset.mul_sum, he]
    _ ≤ 2 ^ d * ∑ _x : I → Bool, sensitivity f :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum fun x _ => bd_star_le f x)
    _ = _ := by simp [T, Nat.mul_comm, Nat.mul_left_comm]
  by_contra! h
  exact (not_lt_of_ge hsum) (Nat.mul_lt_mul_of_pos_right h ht)

theorem bd_core {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (h : f (flip x B) ≠ f x) :
    ∃ A : Finset I, A ⊆ B ∧ A.Nonempty ∧ f (flip x A) ≠ f x ∧
      A ⊆ bdStar f (flip x A) := by
  classical
  let Z := B.powerset.filter fun A => f (flip x A) ≠ f x
  have hb : B ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), h⟩
  obtain ⟨A, hA, hmin⟩ := Z.exists_min_image Finset.card ⟨B, hb⟩
  obtain ⟨hpow, hcross⟩ := Finset.mem_filter.mp hA
  have hsub := Finset.mem_powerset.mp hpow
  refine ⟨A, hsub, Finset.nonempty_iff_ne_empty.mpr ?_, hcross, ?_⟩
  · rintro rfl
    have he : flip x ∅ = x := by funext j; simp [flip]
    exact hcross (congrArg f he)
  · intro i hi
    have hs : f (flip x (A.erase i)) = f x := by
      by_contra hn
      have hh := hmin (A.erase i) (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hn⟩)
      have hlt := Finset.card_erase_lt_of_mem hi
      omega
    have he : flip (flip x A) {i} = flip x (A.erase i) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [flip, hi]
      · simp [flip, hj]
    rw [bd_mem_star, he, hs]
    exact Ne.symm hcross

theorem bd_block_cost {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (B : Finset I) (h : f (flip x B) ≠ f x) :
    2 ≤ (B ∩ bdRel f).card + (B ∩ bdStar f x).card := by
  classical
  obtain ⟨A, hAB, hn, hc, hstar⟩ := bd_core f x B h
  have hsub : A ⊆ B ∩ bdRel f := fun i hi =>
    Finset.mem_inter.mpr ⟨hAB hi, bd_star_sub_rel f _ (hstar hi)⟩
  have hle := Finset.card_le_card hsub
  by_cases htwo : 2 ≤ A.card
  · omega
  · have hp := Finset.card_pos.mpr hn
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
    have hi : i ∈ B ∩ bdStar f x := Finset.mem_inter.mpr
      ⟨hAB (Finset.mem_singleton_self _), (bd_mem_star f x i).mpr hc⟩
    have hs := Finset.card_pos.mpr (show (B ∩ bdStar f x).Nonempty from ⟨i, hi⟩)
    simp only [Finset.card_singleton] at hle
    omega

theorem bd_inter_budget {I : Type} (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) (T : Finset I) :
    (∑ B ∈ J, (B ∩ T).card) ≤ T.card := by
  classical
  calc
    _ = (J.biUnion fun B => B ∩ T).card := by
      symm
      apply Finset.card_biUnion
      intro A hA B hB hne
      exact (hd A hA B hB hne).mono (fun _ hi => (Finset.mem_inter.mp hi).1)
        (fun _ hi => (Finset.mem_inter.mp hi).1)
    _ ≤ T.card := Finset.card_le_card (by
      intro i hi
      obtain ⟨B, _, hiB⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_inter.mp hiB).2)

theorem bd_pack_bound {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool)
    (J : Finset (Finset I)) (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, f (flip x B) ≠ f x) :
    2 * J.card ≤ (bdRel f).card + (bdStar f x).card := by
  classical
  calc
    2 * J.card = ∑ _B ∈ J, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ J, ((B ∩ bdRel f).card + (B ∩ bdStar f x).card) :=
      Finset.sum_le_sum fun B hB => bd_block_cost f x B (hc B hB)
    _ = _ := Finset.sum_add_distrib
    _ ≤ _ := Nat.add_le_add (bd_inter_budget J hd _) (bd_inter_budget J hd _)

theorem bd_global {I : Type} [Fintype I] (f : (I → Bool) → Bool) (t : ℕ)
    (h : ∀ x (J : Finset (Finset I)),
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) →
      (∀ B ∈ J, f (flip x B) ≠ f x) → J.card ≤ t) :
    blockSensitivity f ≤ t := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro J _
  split_ifs with hJ
  · exact h x J hJ.1 (fun B hB => (hJ.2 B hB).2)
  · omega

theorem bd_degree_cutoff {I : Type} [Fintype I] (d k : ℕ) (f : (I → Bool) → Bool)
    (hf : bdDegLE (d + 1) f) (hs : sensitivity f ≤ k)
    (hv : k ^ 2 < blockSensitivity f) :
    2 * k ^ 2 + 2 ≤ 2 ^ d * k + k := by
  have hr := (bd_relevant_bound d f hf).trans (Nat.mul_le_mul_left _ hs)
  have hh := bd_global f ((2 ^ d * k + k) / 2) (by
    intro x J hd hc
    have hp := bd_pack_bound f x J hd hc
    have hx := (bd_star_le f x).trans hs
    omega)
  omega

theorem bd_hitting {I : Type} (J : Finset (Finset I))
    (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B) (T : Finset I)
    (hh : ∀ B ∈ J, (B ∩ T).Nonempty) : J.card ≤ T.card := by
  classical
  calc
    J.card = ∑ _B ∈ J, 1 := by simp
    _ ≤ ∑ B ∈ J, (B ∩ T).card :=
      Finset.sum_le_sum fun B hB => Finset.card_pos.mpr (hh B hB)
    _ ≤ _ := bd_inter_budget J hd T

theorem bd_cap_one {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hk : sensitivity f ≤ 1) : blockSensitivity f ≤ sensitivity f := by
  classical
  apply bd_global
  intro x J hd hc
  apply le_trans (bd_hitting J hd (bdStar f x) ?_) (bd_star_le f x)
  intro B hB
  obtain ⟨A, hs, hn, hcross, ha⟩ := bd_core f x B (hc B hB)
  have hu := (Finset.card_le_card ha).trans ((bd_star_le f _).trans hk)
  have hl := Finset.card_pos.mpr hn
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  exact ⟨i, Finset.mem_inter.mpr ⟨hs (Finset.mem_singleton_self _),
    (bd_mem_star f x i).mpr hcross⟩⟩

theorem bd_saturated_two {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hk : sensitivity f ≤ 2) (x : I → Bool) (hfull : (bdStar f x).card = 2)
    (J : Finset (Finset I)) (hd : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → Disjoint A B)
    (hc : ∀ B ∈ J, f (flip x B) ≠ f x) : J.card ≤ 4 := by
  classical
  let T := (bdStar f x).biUnion fun t => bdStar f (flip x {t})
  have hits (B : Finset I) (hB : B ∈ J) : (B ∩ T).Nonempty := by
    by_cases h : ∃ t ∈ B, t ∈ bdStar f x
    · obtain ⟨t, htB, ht⟩ := h
      refine ⟨t, Finset.mem_inter.mpr ⟨htB, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩⟩⟩
      rw [bd_mem_star, bd_flip_twice]
      exact Ne.symm ((bd_mem_star f x t).mp ht)
    · have hstay (i : I) (hi : i ∈ B) : f (flip x {i}) = f x := by
        by_contra hne
        exact h ⟨i, hi, (bd_mem_star f x i).mpr hne⟩
      obtain ⟨A, hs, hn, hcross, ha⟩ := bd_core f x B (hc B hB)
      have hu := (Finset.card_le_card ha).trans ((bd_star_le f _).trans hk)
      have hl := Finset.card_pos.mpr hn
      have h1 : A.card ≠ 1 := by
        intro he
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp he
        exact hcross (hstay i (hs (Finset.mem_singleton_self _)))
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (show A.card = 2 by omega)
      have hiB := hs (show i ∈ ({i,j} : Finset I) by simp)
      have hjB := hs (show j ∈ ({i,j} : Finset I) by simp)
      have hj : j ∈ bdStar f (flip x {i}) := by
        rw [bd_mem_star, ← bd_flip_insert x {i} j (by simpa using hij.symm),
          Finset.pair_comm j i, hstay i hiB]
        exact hcross
      have hnot : ¬ bdStar f x ⊆ bdStar f (flip x {i}) := by
        intro hsub
        have he := Finset.eq_of_subset_of_card_le hsub
          (((bd_star_le f _).trans hk).trans_eq hfull.symm)
        exact h ⟨j, hjB, he.symm ▸ hj⟩
      obtain ⟨s, hsx, hsi⟩ := Finset.not_subset.mp hnot
      have he : f (flip (flip x {i}) {s}) = f (flip x {i}) := by simpa using hsi
      refine ⟨i, Finset.mem_inter.mpr ⟨hiB, Finset.mem_biUnion.mpr ⟨s, hsx, ?_⟩⟩⟩
      rw [bd_mem_star, bd_flip_comm x s i, he, hstay i hiB]
      exact Ne.symm ((bd_mem_star f x s).mp hsx)
  calc
    J.card ≤ T.card := bd_hitting J hd T hits
    _ ≤ ∑ t ∈ bdStar f x, (bdStar f (flip x {t})).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ bdStar f x, 2 := Finset.sum_le_sum fun t _ => (bd_star_le f _).trans hk
    _ = 4 := by simp [hfull]

theorem bd_cubic_square {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hf : bdDegLE 3 f) : blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  by_cases h1 : sensitivity f ≤ 1
  · apply (bd_cap_one f h1).trans
    have h : sensitivity f = 0 ∨ sensitivity f = 1 := by omega
    rcases h with h | h <;> simp [h]
  have hr := bd_relevant_bound 2 f hf
  norm_num at hr
  apply bd_global
  intro x J hd hc
  have hp := bd_pack_bound f x J hd hc
  have hx := bd_star_le f x
  by_cases h2 : sensitivity f = 2
  · rw [h2]
    by_cases hfull : (bdStar f x).card = 2
    · exact bd_saturated_two f h2.le x hfull J hd hc
    · omega
  · have hh := Nat.mul_le_mul_right (sensitivity f) (show 5 ≤ 2 * sensitivity f by omega)
    nlinarith

theorem bd_anf_cubic_square {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (hf : bdHasANF 3 f) : blockSensitivity f ≤ sensitivity f ^ 2 :=
  bd_cubic_square f (bd_deg_of_anf 3 f hf)

theorem bd_anf_degree_cutoff {I : Type} [Fintype I] (d k : ℕ) (f : (I → Bool) → Bool)
    (hf : bdHasANF (d + 1) f) (hs : sensitivity f ≤ k)
    (hv : k ^ 2 < blockSensitivity f) :
    2 * k ^ 2 + 2 ≤ 2 ^ d * k + k :=
  bd_degree_cutoff d k f (bd_deg_of_anf (d + 1) f hf) hs hv



end Problem
