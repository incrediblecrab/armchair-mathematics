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

def wPacking {I : Type} (f : (I → Bool) → Bool) (t : ℕ) : Prop :=
  ∃ B : Fin t → I → Bool, (∀ p, f (B p) = true) ∧
    ∀ i p q, B p i = true → B q i = true → p = q

def wSlots {I : Type} (f : (I → Bool) → Bool) (m d : ℕ) : Prop :=
  ∃ (A : Fin m → I → Bool) (slot : I → Fin m → Fin d),
    (∀ p, f (A p) = true) ∧
    ∀ i p q, A p i = true → A q i = true → slot i p = slot i q → p = q

theorem wPacking_comp {I J : Type} {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {m d t b : ℕ} (hA : wSlots f m d) (hB : wPacking g t)
    (hg : g (fun _ => false) = false) (hb : b * d ≤ t) :
    wPacking (wComp f g) (b * m) := by
  classical
  obtain ⟨A, slot, ha, hs⟩ := hA
  obtain ⟨B, hp, hu⟩ := hB
  let batch : Fin (b * m) ≃ Fin b × Fin m := finProdFinEquiv.symm
  let ix : Fin b × Fin d ↪ Fin t :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hb)
  let C (z : Fin (b * m)) (ij : I × J) : Bool :=
    A (batch z).2 ij.1 && B (ix ((batch z).1, slot ij.1 (batch z).2)) ij.2
  refine ⟨C, ?_, ?_⟩
  · intro z
    have hr : wRows g (C z) = A (batch z).2 := by
      funext i
      change g (fun j => A (batch z).2 i && B (ix ((batch z).1, slot i (batch z).2)) j) =
        A (batch z).2 i
      cases h : A (batch z).2 i with
      | false => simpa [h] using hg
      | true => simpa [h] using hp (ix ((batch z).1, slot i (batch z).2))
    simpa only [wComp, hr] using ha (batch z).2
  · rintro ⟨i,j⟩ z z' hz hz'
    change (_ && _) = true at hz hz'
    obtain ⟨az, bz⟩ := Bool.and_eq_true_iff.mp hz
    obtain ⟨az', bz'⟩ := Bool.and_eq_true_iff.mp hz'
    have he := ix.injective (hu j _ _ bz bz')
    have h₁ := congrArg (fun p : Fin b × Fin d => p.1) he
    have h₂ := congrArg (fun p : Fin b × Fin d => p.2) he
    exact batch.injective (Prod.ext h₁ (hs i _ _ az az' h₂))

noncomputable def wSupport {I : Type} [Fintype I] (y : I → Bool) : Finset I :=
  Finset.univ.filter fun i => y i = true

theorem wPacking_le_bs {I : Type} [Fintype I] {f : (I → Bool) → Bool} {t : ℕ}
    (h0 : f (fun _ => false) = false) (hp : wPacking f t) :
    t ≤ blockSensitivity f := by
  classical
  obtain ⟨B, hB, hu⟩ := hp
  have hm (p : Fin t) (i : I) : i ∈ wSupport (B p) ↔ B p i = true := by
    simp [wSupport]
  have hn (p : Fin t) : (wSupport (B p)).Nonempty := by
    by_contra h
    have he : B p = fun _ => false := by
      funext i
      cases hi : B p i with
      | false => rfl
      | true => exact (h ⟨i, (hm p i).2 hi⟩).elim
    have hh := hB p
    rw [he, h0] at hh
    contradiction
  let emb : Fin t ↪ Finset I :=
    ⟨fun p => wSupport (B p), by
      intro p q he
      change wSupport (B p) = wSupport (B q) at he
      obtain ⟨i, hi⟩ := hn p
      exact hu i p q ((hm p i).1 hi) ((hm q i).1 (by rwa [← he]))⟩
  let U := Finset.univ.map emb
  have hd : ∀ A ∈ U, ∀ D ∈ U, A ≠ D → Disjoint A D := by
    intro A hA D hD hne
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨q, _, rfl⟩ := Finset.mem_map.mp hD
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact hne (congrArg emb (hu i p q ((hm p i).1 hi) ((hm q i).1 hj)))
  have ht : ∀ A ∈ U, A.Nonempty ∧ f (flip (fun _ => false) A) ≠ f (fun _ => false) := by
    intro A hA
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hA
    have he : flip (fun _ => false) (emb p) = B p := by
      funext i
      change (if i ∈ wSupport (B p) then !false else false) = B p i
      cases hi : B p i <;> simp [hm, hi]
    exact ⟨hn p, by rw [he, hB, h0]; decide⟩
  calc
    t = U.card := by simp [U]
    _ ≤ blockSensitivityAt f (fun _ => false) := by
      unfold blockSensitivityAt
      refine le_trans ?_ (Finset.le_sup (Finset.mem_univ U))
      rw [if_pos (And.intro hd ht)]
    _ ≤ blockSensitivity f := Finset.le_sup (Finset.mem_univ _)

def wRename {I J : Type} (e : I ≃ J) (f : (I → Bool) → Bool) :
    (J → Bool) → Bool := fun x => f (fun i => x (e i))

theorem wPacking_rename {I J : Type} (e : I ≃ J) {f : (I → Bool) → Bool}
    {t : ℕ} (hp : wPacking f t) : wPacking (wRename e f) t := by
  obtain ⟨B,hB,hu⟩ := hp
  refine ⟨fun p j => B p (e.symm j), ?_, fun j => hu (e.symm j)⟩
  intro p
  simpa [wRename] using hB p

theorem sensitivityAt_wRename {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (I → Bool) → Bool) (x : J → Bool) :
    sensitivityAt (wRename e f) x = sensitivityAt f (fun i => x (e i)) := by
  classical
  have hs (i : I) : (fun a => flip x {e i} (e a)) = flip (fun a => x (e a)) {i} := by
    funext a
    simp [flip]
  have he (i : I) : (wRename e f (flip x {e i}) ≠ wRename e f x) ↔
      f (flip (fun a => x (e a)) {i}) ≠ f (fun a => x (e a)) := by
    unfold wRename
    rw [hs]
  unfold sensitivityAt
  symm
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).2 (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ hij
    exact e.injective hij
  · intro j hj
    obtain ⟨i,rfl⟩ := e.surjective j
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i).1 (Finset.mem_filter.mp hj).2⟩,
      rfl⟩

noncomputable def wSeed (n : ℕ) (x : Fin n → Bool) : Bool := decide (∃ i, x i = true)

theorem wPacking_seed (n : ℕ) : wPacking (wSeed n) n := by
  classical
  refine ⟨fun p i => decide (i = p), ?_, ?_⟩
  · intro p
    apply decide_eq_true
    exact ⟨p, by simp⟩
  · intro i p q hp hq
    exact (of_decide_eq_true hp).symm.trans (of_decide_eq_true hq)

theorem sensitivityAt_seed_le (n : ℕ) (x : Fin n → Bool) :
    sensitivityAt (wSeed n) x ≤ n := by
  unfold sensitivityAt
  simpa using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
    (fun i => wSeed n (flip x {i}) ≠ wSeed n x)

theorem wGrowth_gap (F : ℕ → ℝ → Prop) {m d : ℕ} {A L : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (hgap : (d : ℝ) * L ^ 2 < m)
    (seed : ∀ n : ℕ, F n ((n : ℝ) * A))
    (step : ∀ (t : ℕ) (K : ℝ), 0 ≤ K → F t K → F (t / d * m) (K * L))
    (hA : 0 ≤ A) (C : ℝ) :
    ∃ (t : ℕ) (K : ℝ), 0 ≤ K ∧ F t K ∧ C * K ^ 2 < t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hL' : 0 < L := by linarith
  have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL'
  let μ : ℝ := ((m : ℝ) / d + L ^ 2) / 2
  have hdiv : L ^ 2 < (m : ℝ) / d := (lt_div_iff₀ hd').2 (by linarith)
  have hlo : L ^ 2 < μ := by dsimp [μ]; linarith
  have hhi : μ < (m : ℝ) / d := by dsimp [μ]; linarith
  have hδ : 0 < (m : ℝ) - d * μ := by
    have := (lt_div_iff₀ hd').1 hhi
    linarith
  have hμ : 1 ≤ μ := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (show 0 ≤ L+1 by linarith)]
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((m : ℝ) * d / (m - d * μ)))
  have hN0 : (0 : ℝ) < N := lt_trans (by norm_num : (0 : ℝ) < 1)
    (lt_of_le_of_lt (le_max_left _ _) hN)
  have hNδ : (m : ℝ) * d < N * (m - d * μ) :=
    (div_lt_iff₀ hδ).1 (lt_of_le_of_lt (le_max_right _ _) hN)
  have grow (t : ℕ) (hnt : N ≤ t) : μ * t ≤ ((t / d * m : ℕ) : ℝ) := by
    have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
    have h₁ := hNδ.le.trans (mul_le_mul_of_nonneg_right hnt' hδ.le)
    have hfloor : t ≤ d * (t / d) + d := by
      have := Nat.mod_add_div t d
      have := Nat.mod_lt t hd
      omega
    have hfloor' : (t : ℝ) ≤ (d : ℝ) * (t / d : ℕ) + d := by exact_mod_cast hfloor
    have h₂ := mul_le_mul_of_nonneg_right hfloor' (Nat.cast_nonneg (α := ℝ) m)
    push_cast
    apply le_of_mul_le_mul_left (a := (d : ℝ)) _ hd'
    nlinarith only [h₁, h₂]
  have iter (k : ℕ) : ∃ t : ℕ, N ≤ t ∧
      (N : ℝ) * μ ^ k ≤ t ∧ F t (((N : ℝ) * A) * L ^ k) := by
    induction k with
    | zero => exact ⟨N, le_rfl, by simp, by simpa using seed N⟩
    | succ k ih =>
      obtain ⟨t, hnt, hmass, hF⟩ := ih
      have hg := grow t hnt
      have ht' : (t : ℝ) ≤ ((t / d * m : ℕ) : ℝ) :=
        (le_mul_of_one_le_left (Nat.cast_nonneg t) hμ).trans hg
      refine ⟨t / d * m, hnt.trans (by exact_mod_cast ht'), ?_, ?_⟩
      · rw [pow_succ]
        calc
          _ = μ * ((N : ℝ) * μ ^ k) := by ring
          _ ≤ μ * t := mul_le_mul_of_nonneg_left hmass (by linarith)
          _ ≤ _ := hg
      · simpa only [pow_succ, ← mul_assoc] using
          step t _ (mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k)) hF
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C * ((N : ℝ) * A) ^ 2 / N)
    ((one_lt_div hL2).2 hlo)
  rw [div_pow] at hk
  have hcross := (div_lt_div_iff₀ hN0 (pow_pos hL2 k)).1 hk
  obtain ⟨t, _, ht, hF⟩ := iter k
  refine ⟨t, _, mul_nonneg (mul_nonneg hN0.le hA) (pow_nonneg hL'.le k), hF, ?_⟩
  have hs : (L ^ k) ^ 2 = (L ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, Nat.mul_comm k 2]
  calc
    _ = (C * ((N : ℝ) * A) ^ 2) * (L ^ 2) ^ k := by rw [mul_pow, hs]; ring
    _ < μ ^ k * N := hcross
    _ ≤ t := by simpa only [mul_comm (μ ^ k)] using ht

def wRealize (u : Bool → ℝ) (t : ℕ) (K : ℝ) : Prop :=
  ∃ (n : ℕ) (g : (Fin n → Bool) → Bool), g (fun _ => false) = false ∧
    wPacking g t ∧ ∀ x, (sensitivityAt g x : ℝ) ≤ K * u (g x)

theorem wRealize_seed (u : Bool → ℝ) {A : ℝ} (ha : ∀ b, 1 ≤ A * u b) (n : ℕ) :
    wRealize u n ((n : ℝ) * A) := by
  refine ⟨n, wSeed n, by simp [wSeed], wPacking_seed n, ?_⟩
  intro x
  calc
    (sensitivityAt (wSeed n) x : ℝ) ≤ (n : ℝ) := by exact_mod_cast sensitivityAt_seed_le n x
    _ = (n : ℝ) * 1 := by rw [mul_one]
    _ ≤ (n : ℝ) * (A * u (wSeed n x)) := mul_le_mul_of_nonneg_left (ha _) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem wRealize_step {I : Type} [Fintype I] (u : Bool → ℝ)
    (f : (I → Bool) → Bool) {m d : ℕ} {L : ℝ} (h0 : f (fun _ => false) = false)
    (hp : wSlots f m d) (hf : ∀ x, edgeLoad u f x ≤ L * u (f x))
    (t : ℕ) (K : ℝ) (hK : 0 ≤ K) (hr : wRealize u t K) :
    wRealize u (t / d * m) (K * L) := by
  classical
  obtain ⟨n,g,hg0,hp',hs⟩ := hr
  let e := Fintype.equivFin (I × Fin n)
  have hp'' := wPacking_comp hp hp' hg0 (Nat.div_mul_le_self t d)
  have hz : wComp f g (fun _ => false) = false := by
    change f (fun _ => g (fun _ => false)) = false
    simpa only [hg0] using h0
  refine ⟨_, wRename e (wComp f g), hz, wPacking_rename e hp'', ?_⟩
  intro x
  rw [sensitivityAt_wRename]
  have hin (y : Fin n → Bool) : edgeLoad (fun _ => 1) g y ≤ K * u (g y) := by
    rw [edgeLoad_one]
    exact hs y
  have hout := edgeLoad_comp_bound (fun _ => 1) u u f g hK hin hf (fun i => x (e i))
  simpa only [edgeLoad_one, wRename] using hout

theorem notP_of_weighted_slots {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (u : Bool → ℝ) (hu : ∀ b, 0 < u b) {m d : ℕ} {L : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (h0 : f (fun _ => false) = false)
    (hp : wSlots f m d) (hf : ∀ x, edgeLoad u f x ≤ L * u (f x))
    (hgap : (d : ℝ) * L ^ 2 < m) : ¬ P := by
  classical
  rintro ⟨C,hC⟩
  let A := max (1 / u false) (1 / u true)
  let U := max (u false) (u true)
  have ha (b : Bool) : 1 ≤ A * u b := by
    apply (div_le_iff₀ (hu b)).1
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hA : 0 ≤ A := (div_nonneg zero_le_one (hu false).le).trans (le_max_left _ _)
  have hU (b : Bool) : u b ≤ U := by
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  obtain ⟨t,K,hK,⟨n,g,hg0,ht,hs⟩,hlt⟩ :=
    wGrowth_gap (wRealize u) hd hL hgap (wRealize_seed u ha) (wRealize_step u f h0 hp hf)
      hA (max C 0 * U ^ 2)
  obtain ⟨x,_,hx⟩ := (Finset.univ : Finset (Fin n → Bool)).exists_max_image
    (sensitivityAt g) Finset.univ_nonempty
  have hmax : sensitivity g ≤ sensitivityAt g x :=
    Finset.sup_le (fun y _ => hx y (Finset.mem_univ y))
  have hbound : (sensitivity g : ℝ) ≤ K * U := calc
    _ ≤ (sensitivityAt g x : ℝ) := by exact_mod_cast hmax
    _ ≤ K * u (g x) := hs x
    _ ≤ _ := mul_le_mul_of_nonneg_left (hU _) hK
  apply (not_lt_of_ge ?_) hlt
  calc
    (t : ℝ) ≤ (blockSensitivity g : ℝ) := by exact_mod_cast wPacking_le_bs hg0 ht
    _ ≤ C * (sensitivity g : ℝ) ^ 2 := hC n g
    _ ≤ max C 0 * (sensitivity g : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max C 0 * (K * U) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hbound 2) (le_max_right _ _)
    _ = _ := by ring

theorem wSlots_of_congestion {I : Type} (f : (I → Bool) → Bool) {m d : ℕ}
    (hd : 0 < d) (A : Fin m → I → Bool) (hA : ∀ p, f (A p) = true)
    (hc : ∀ i, (Finset.univ.filter fun p => A p i = true).card ≤ d) :
    wSlots f m d := by
  classical
  let S (i : I) := Finset.univ.filter fun p => A p i = true
  have hcard (i : I) : Fintype.card ↥(S i) ≤ d := by
    rw [Fintype.card_coe]
    exact hc i
  let e (i : I) : ↥(S i) ↪ Fin d :=
    (Fintype.equivFin ↥(S i)).toEmbedding.trans (Fin.castLEEmb (hcard i))
  let slot (i : I) (p : Fin m) :=
    if h : p ∈ S i then e i ⟨p,h⟩ else (⟨0,hd⟩ : Fin d)
  refine ⟨A, slot, hA, ?_⟩
  intro i p q hp hq he
  have hp' : p ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have hq' : q ∈ S i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
  have hij : e i ⟨p,hp'⟩ = e i ⟨q,hq'⟩ := by simpa only [slot, dif_pos hp', dif_pos hq'] using he
  exact congrArg Subtype.val ((e i).injective hij)

theorem notP_of_weighted_congestion {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (u : Bool → ℝ) (hu : ∀ b, 0 < u b) {m d : ℕ} {L : ℝ}
    (hd : 0 < d) (hL : 1 ≤ L) (h0 : f (fun _ => false) = false)
    (A : Fin m → I → Bool) (hA : ∀ p, f (A p) = true)
    (hc : ∀ i, (Finset.univ.filter fun p => A p i = true).card ≤ d)
    (hf : ∀ x, edgeLoad u f x ≤ L * u (f x))
    (hgap : (d : ℝ) * L ^ 2 < m) : ¬ P :=
  notP_of_weighted_slots f u hu hd hL h0 (wSlots_of_congestion f hd A hA hc) hf hgap



end Problem
