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

def wRows {I J : Type} (g : (J → Bool) → Bool) (x : I × J → Bool) : I → Bool :=
  fun i => g (fun j => x (i, j))

def wComp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (I × J → Bool) → Bool :=
  fun x => f (wRows g x)

noncomputable def edgeLoad {I : Type} [Fintype I] (w : Bool → ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) : ℝ :=
  ∑ i : I, if f (flip x {i}) ≠ f x then w (x i) else 0

theorem edgeLoad_one {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    edgeLoad (fun _ => 1) f x = (sensitivityAt f x : ℝ) := by
  classical
  unfold edgeLoad
  rw [← Finset.sum_filter]
  simp [sensitivityAt]

theorem wRows_flip {I J : Type} (g : (J → Bool) → Bool) (x : I × J → Bool)
    (i : I) (j : J) :
    wRows g (flip x {(i, j)}) =
      if g (flip (fun b => x (i, b)) {j}) = wRows g x i then wRows g x
      else flip (wRows g x) {i} := by
  classical
  have hr : (fun b => flip x {(i, j)} (i, b)) = flip (fun b => x (i, b)) {j} := by
    funext b
    simp [flip]
  by_cases h : g (flip (fun b => x (i, b)) {j}) = wRows g x i
  · rw [if_pos h]
    funext a
    by_cases ha : a = i
    · subst a
      change g (fun b => flip x {(i, j)} (i, b)) = _
      rwa [hr]
    · simp [wRows, flip, ha]
  · rw [if_neg h]
    funext a
    by_cases ha : a = i
    · subst a
      have hn {v z : Bool} (hz : v ≠ z) : v = !z := by
        cases v <;> cases z <;> simp_all
      change g (fun b => flip x {(i, j)} (i, b)) = _
      rw [hr]
      simpa [flip] using hn h
    · simp [wRows, flip, ha]

theorem edgeLoad_comp {I J : Type} [Fintype I] [Fintype J] (w : Bool → ℝ)
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) (x : I × J → Bool) :
    edgeLoad w (wComp f g) x =
      ∑ i : I, if f (flip (wRows g x) {i}) ≠ f (wRows g x)
        then edgeLoad w g (fun j => x (i, j)) else 0 := by
  classical
  have he (i : I) (j : J) :
      (wComp f g (flip x {(i, j)}) ≠ wComp f g x) ↔
        (f (flip (wRows g x) {i}) ≠ f (wRows g x)) ∧
        (g (flip (fun b => x (i, b)) {j}) ≠ wRows g x i) := by
    by_cases h : g (flip (fun b => x (i, b)) {j}) = wRows g x i <;>
      simp [wComp, wRows_flip, h]
  unfold edgeLoad
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : f (flip (wRows g x) {i}) ≠ f (wRows g x)
  · rw [if_pos h]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (if wComp f g (flip x {(i, j)}) ≠ wComp f g x then w (x (i, j)) else 0) =
      (if g (flip (fun b => x (i, b)) {j}) ≠ wRows g x i then w (x (i, j)) else 0)
    by_cases hj : g (flip (fun b => x (i, b)) {j}) ≠ wRows g x i
    · rw [if_pos ((he i j).2 ⟨h, hj⟩), if_pos hj]
    · rw [if_neg (fun H => hj ((he i j).1 H).2), if_neg hj]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun j _ => if_neg (fun H => h ((he i j).1 H).1)

theorem edgeLoad_comp_bound {I J : Type} [Fintype I] [Fintype J]
    (w u v : Bool → ℝ) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    {K L : ℝ} (hK : 0 ≤ K)
    (hg : ∀ y, edgeLoad w g y ≤ K * u (g y))
    (hf : ∀ z, edgeLoad u f z ≤ L * v (f z)) (x : I × J → Bool) :
    edgeLoad w (wComp f g) x ≤ (K * L) * v (wComp f g x) := by
  classical
  let z := wRows g x
  rw [edgeLoad_comp]
  calc
    _ ≤ ∑ i : I, if f (flip z {i}) ≠ f z then K * u (z i) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      change (if f (flip z {i}) ≠ f z then _ else 0) ≤ _
      by_cases h : f (flip z {i}) ≠ f z
      · simp only [if_pos h]
        change edgeLoad w g (fun j => x (i, j)) ≤ K * u (g (fun j => x (i, j)))
        exact hg _
      · simp [h]
    _ = K * edgeLoad u f z := by
      rw [edgeLoad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ ≤ K * (L * v (f z)) := mul_le_mul_of_nonneg_left (hf z) hK
    _ = _ := by simp [wComp, z, mul_assoc]

def wIterIndex (I J : Type) : ℕ → Type
  | 0 => J
  | k + 1 => I × wIterIndex I J k

instance wIndexFintype (I J : Type) [Fintype I] [Fintype J] :
    (k : ℕ) → Fintype (wIterIndex I J k)
  | 0 => ‹Fintype J›
  | k + 1 => by
      letI : Fintype (wIterIndex I J k) := wIndexFintype I J k
      change Fintype (I × wIterIndex I J k)
      infer_instance

def wIter {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    (k : ℕ) → (wIterIndex I J k → Bool) → Bool
  | 0 => g
  | k + 1 => wComp f (wIter f g k)

theorem sensitivityAt_wIter_bound {I J : Type} [Fintype I] [Fintype J]
    (u : Bool → ℝ) (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hg : ∀ y, (sensitivityAt g y : ℝ) ≤ K * u (g y))
    (hf : ∀ z, edgeLoad u f z ≤ L * u (f z)) (k : ℕ)
    (x : wIterIndex I J k → Bool) :
    (sensitivityAt (wIter f g k) x : ℝ) ≤ (K * L ^ k) * u (wIter f g k x) := by
  induction k with
  | zero => simpa [wIter] using hg x
  | succ k ih =>
      have hin (y : wIterIndex I J k → Bool) :
          edgeLoad (fun _ => 1) (wIter f g k) y ≤ (K * L ^ k) * u (wIter f g k y) := by
        rw [edgeLoad_one]
        exact ih y
      have hs := edgeLoad_comp_bound (fun _ => 1) u u f (wIter f g k)
        (mul_nonneg hK (pow_nonneg hL k)) hin hf x
      rw [edgeLoad_one] at hs
      simpa only [wIter, pow_succ, ← mul_assoc] using hs



end Problem
