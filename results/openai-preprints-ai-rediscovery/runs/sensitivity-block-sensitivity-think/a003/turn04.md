```lean
private def bpFace {I : Type} (t : List I) (x y : I → Bool) : Prop :=
  ∀ k, k ∉ t → y k = x k

private noncomputable def bpAvg {I : Type} (p : ℝ) (g : (I → Bool) → ℝ) :
    List I → (I → Bool) → ℝ
  | [], x => g x
  | i :: t, x =>
    (1 - p) * bpAvg p g t (Function.update x i false) +
      p * bpAvg p g t (Function.update x i true)

private def bpBit (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

private noncomputable def bpFactor {I : Type} (p : ℝ)
    (f : (I → Bool) → Bool) (x : I → Bool) (i : I) : ℝ :=
  if f (flip x {i}) = false then bpBit p (x i) else 1

private theorem bpBit_bounds (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) :
    0 ≤ bpBit p b ∧ bpBit p b ≤ 1 := by
  cases b <;> simp only [bpBit, Bool.false_eq_true, ↓reduceIte] <;>
    constructor <;> linarith

private theorem bpFactor_bounds {I : Type} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : (I → Bool) → Bool) (x : I → Bool) (i : I) :
    0 ≤ bpFactor p f x i ∧ bpFactor p f x i ≤ 1 := by
  unfold bpFactor
  split
  · exact bpBit_bounds p hp hp' _
  · norm_num

private theorem bpLift {I : Type} {t : List I} {x y : I → Bool} {i : I} {b : Bool}
    (h : bpFace t (Function.update x i b) y) : bpFace (i :: t) x y := by
  classical
  intro k hk
  have hn : k ≠ i := fun e => hk (by simp [e])
  have ht : k ∉ t := fun hkt => hk (List.mem_cons_of_mem _ hkt)
  simpa [Function.update, hn] using h k ht

private theorem bpDown {I : Type} {t : List I} {x y : I → Bool} {i : I}
    (h : bpFace (i :: t) x y) : bpFace t (Function.update x i (y i)) y := by
  classical
  intro k hk
  by_cases e : k = i
  · subst k
    simp
  · simpa [Function.update, e] using h k (by simp [e, hk])

private theorem bpAvg_nonneg {I : Type} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (g : (I → Bool) → ℝ) (hg : ∀ y, 0 ≤ g y) (t : List I) (x : I → Bool) :
    0 ≤ bpAvg p g t x := by
  induction t generalizing x with
  | nil => exact hg x
  | cons i t ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp') (ih _)) (mul_nonneg hp (ih _))

/-- Biased subcube density lemma. In every nonempty Boolean section there is
an accepting point where the product of the probabilities of its sensitive
bit values is at most the section's biased measure. -/
private theorem bpDensity {I : Type} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (f : (I → Bool) → Bool) (t : List I) (x : I → Bool) (hnd : t.Nodup)
    (hlive : ∃ y, bpFace t x y ∧ f y = true) :
    ∃ y, bpFace t x y ∧ f y = true ∧
      (∏ k ∈ t.toFinset, bpFactor p f y k) ≤
        bpAvg p (fun v => if f v = true then 1 else 0) t x := by
  classical
  induction t generalizing x with
  | nil =>
    obtain ⟨y, h, hy⟩ := hlive
    have e : y = x := funext fun k => h k (by simp)
    subst y
    exact ⟨x, h, hy, by simp [bpAvg, hy]⟩
  | cons i t ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hnd
    let C (b : Bool) := Function.update x i b
    let H (v : I → Bool) : ℝ := if f v = true then 1 else 0
    let M (b : Bool) := bpAvg p H t (C b)
    let live (b : Bool) := ∃ v, bpFace t (C b) v ∧ f v = true
    have he : ∃ b, live b := by
      obtain ⟨v, h, hv⟩ := hlive
      exact ⟨v i, v, bpDown h, hv⟩
    obtain ⟨b, hb, hmin⟩ : ∃ b, live b ∧ (live (!b) → M b ≤ M (!b)) := by
      obtain ⟨b, hb⟩ := he
      by_cases ho : live (!b)
      · rcases le_total (M b) (M (!b)) with h | h
        · exact ⟨b, hb, fun _ => h⟩
        · exact ⟨!b, ho, fun _ => by simpa using h⟩
      · exact ⟨b, hb, fun h => (ho h).elim⟩
    obtain ⟨y, hcell, hy, hprod⟩ := ih (x := C b) ht hb
    let V := ∏ k ∈ t.toFinset, bpFactor p f y k
    change V ≤ M b at hprod
    have hV : 0 ≤ V :=
      Finset.prod_nonneg fun k _ => (bpFactor_bounds p hp hp' f y k).1
    have hm (c : Bool) : 0 ≤ M c :=
      bpAvg_nonneg p hp hp' H (fun v => by dsimp [H]; split <;> norm_num) t (C c)
    have hbi : y i = b := by simpa [C] using hcell i hi
    have havg : bpAvg p H (i :: t) x =
        bpBit p b * M b + bpBit p (!b) * M (!b) := by
      cases b <;> simp [bpAvg, bpBit, M, C, add_comm]
    refine ⟨y, bpLift hcell, hy, ?_⟩
    change (∏ k ∈ (i :: t).toFinset, bpFactor p f y k) ≤ bpAvg p H (i :: t) x
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hi), havg]
    change bpFactor p f y i * V ≤ _
    by_cases ho : live (!b)
    · calc
        _ ≤ 1 * V := mul_le_mul_of_nonneg_right (bpFactor_bounds p hp hp' f y i).2 hV
        _ ≤ M b := by simpa only [one_mul] using hprod
        _ = bpBit p b * M b + bpBit p (!b) * M b := by
          cases b <;> simp [bpBit] <;> ring
        _ ≤ _ := add_le_add_left
          (mul_le_mul_of_nonneg_left (hmin ho) (bpBit_bounds p hp hp' _).1) _
    · have hoff : f (flip y {i}) = false := by
        cases hh : f (flip y {i}) with
        | false => rfl
        | true =>
          apply False.elim
          apply ho
          refine ⟨flip y {i}, ?_, hh⟩
          intro k hk
          by_cases hki : k = i
          · subst k
            simp [flip, C, hbi]
          · simpa [flip, C, Function.update, hki] using hcell k hk
      have hf : bpFactor p f y i = bpBit p b := by simp [bpFactor, hoff, hbi]
      rw [hf]
      exact (mul_le_mul_of_nonneg_left hprod (bpBit_bounds p hp hp' _).1).trans
        (le_add_of_nonneg_right (mul_nonneg (bpBit_bounds p hp hp' _).1 (hm _)))

private theorem bpSum {I J : Type} (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (U : Finset J) (g : J → (I → Bool) → ℝ) (L : ℝ) (t : List I) (x : I → Bool)
    (h : ∀ y, bpFace t x y → (∑ j ∈ U, g j y) ≤ L) :
    (∑ j ∈ U, bpAvg p (g j) t x) ≤ L := by
  classical
  induction t generalizing x with
  | nil => exact h x (fun _ _ => rfl)
  | cons i t ih =>
    have child (b : Bool) : (∑ j ∈ U, bpAvg p (g j) t (Function.update x i b)) ≤ L :=
      ih _ (fun y hy => h y (bpLift hy))
    simp only [bpAvg, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      _ ≤ (1 - p) * L + p * L := add_le_add
        (mul_le_mul_of_nonneg_left (child false) (sub_nonneg.mpr hp'))
        (mul_le_mul_of_nonneg_left (child true) hp)
      _ = L := by ring

private theorem bpFlip_comm {I : Type} (x : I → Bool) (i j : I) :
    flip (flip x {i}) {j} = flip (flip x {j}) {i} := by
  classical
  funext k
  simp only [flip, Finset.mem_singleton]
  split_ifs <;> rfl

private theorem bpFlip_back {I : Type} (x : I → Bool) (i : I) :
    flip (flip x {i}) {i} = x := by
  classical
  funext k
  by_cases hk : k = i <;> simp [flip, hk]

/-- A dimension-independent biased certificate bound with no one-sided
sensitivity assumption. To upper-bound packing mass by `L / δ`, it suffices
to lower-bound a product at accepting points with a marked sensitive one.
For `a` sensitive zeros and `d` other sensitive ones, the smallest product
over the permitted `S` is `(1-p)^a * p^d`. -/
theorem biased_fractional_packing_bound {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (hzero : f (fun _ => false) = false)
    (B : J → Finset I) (hon : ∀ j, f (flip (fun _ => false) (B j)) = true)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (load : ∀ i, (∑ j, if i ∈ B j then w j else 0) ≤ 1)
    (p δ L : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (hδ : 0 ≤ δ)
    (reject : ∀ y, f y = false →
      (∑ i : I, if y i = false ∧ f (flip y {i}) = true then (1 : ℝ) else 0) ≤ L)
    (accept : ∀ z i (S : Finset I), f z = true → z i = true →
      f (flip z {i}) = false → i ∉ S →
      δ ≤ ∏ k ∈ S, if f (flip z {k}) = false then
        (if z k = true then p else 1 - p) else 1) :
    δ * (∑ j, w j) ≤ L := by
  classical
  let x : I → Bool := fun _ => false
  let Good (S : Finset I) := ∀ y : I → Bool, (∀ k ∉ S, y k = false) → f y = false
  let candidates := Finset.univ.filter Good
  have hemp : (∅ : Finset I) ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro y hy
    have e : y = (fun _ => false) := funext fun k => hy k (by simp)
    simpa only [e] using hzero
  obtain ⟨S, hmem, hmax⟩ := Finset.exists_max_image candidates Finset.card ⟨∅, hemp⟩
  have hS : Good S := (Finset.mem_filter.mp hmem).2
  let T := Finset.univ \ S
  have outside {i : I} (hi : i ∈ T) : i ∉ S := (Finset.mem_sdiff.mp hi).2
  have mass : (∑ j, w j) ≤ (T.card : ℝ) := by
    have hit (j : J) : ∃ i ∈ T, i ∈ B j := by
      by_contra hn
      have hf := hS (flip x (B j)) (by
        intro k hk
        have hnB : k ∉ B j := fun h => hn ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk⟩, h⟩
        simp [flip, x, hnB])
      have hh : f (flip x (B j)) = true := hon j
      simp [hh] at hf
    calc
      _ ≤ ∑ j, ∑ i ∈ T, if i ∈ B j then w j else 0 := by
        apply Finset.sum_le_sum
        intro j _
        obtain ⟨i, hi, hB⟩ := hit j
        have hn (k : I) (_ : k ∈ T) : 0 ≤ (if k ∈ B j then w j else 0) := by
          split <;> first | exact hw j | exact le_rfl
        simpa only [if_pos hB] using Finset.single_le_sum hn hi
      _ = ∑ i ∈ T, ∑ j, if i ∈ B j then w j else 0 := Finset.sum_comm
      _ ≤ ∑ _i ∈ T, (1 : ℝ) := Finset.sum_le_sum fun i _ => load i
      _ = _ := by simp
  let g (i : I) (y : I → Bool) := f (flip y {i})
  let H (i : I) (y : I → Bool) : ℝ := if g i y = true then 1 else 0
  have zero_face {y : I → Bool} (hy : bpFace S.toList x y) : f y = false :=
    hS y (fun k hk => hy k (by simpa using hk))
  have live (i : I) (hi : i ∈ T) : ∃ y, bpFace S.toList x y ∧ g i y = true := by
    have ni := outside hi
    have hbad : ¬ Good (insert i S) := by
      intro hg
      have hc := hmax (insert i S) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      simp [Finset.card_insert_of_notMem ni] at hc
    by_contra hn
    apply hbad
    intro z hz
    cases hf : f z with
    | false => rfl
    | true =>
      apply False.elim
      have hzi : z i = true := by
        cases he : z i with
        | true => rfl
        | false =>
          have hh := hS z (by
            intro k hk
            by_cases hki : k = i
            · simpa [hki] using he
            · exact hz k (by simp [hk, hki]))
          simp [hf] at hh
      apply hn
      refine ⟨flip z {i}, ?_, ?_⟩
      · intro k hk
        have hks : k ∉ S := by simpa using hk
        by_cases hki : k = i
        · subst k
          simp [flip, x, hzi]
        · have hv := hz k (by simp [hks, hki])
          simp [flip, x, hki, hv]
      · simpa only [g, bpFlip_back] using hf
  have lower (i : I) (hi : i ∈ T) : δ ≤ bpAvg p (H i) S.toList x := by
    have ni := outside hi
    obtain ⟨y, hy, hg, hd⟩ :=
      bpDensity p hp hp' (g i) S.toList x S.nodup_toList (live i hi)
    let z := flip y {i}
    have hiy : y i = false := hy i (by simpa using ni)
    have hiz : z i = true := by simp [z, flip, hiy]
    have hz : f z = true := hg
    have hz' : f (flip z {i}) = false := by simpa only [z, bpFlip_back] using zero_face hy
    have hcap := accept z i S hz hiz hz' ni
    have eqprod : (∏ k ∈ S, bpFactor p (g i) y k) =
        ∏ k ∈ S, if f (flip z {k}) = false then
          (if z k = true then p else 1 - p) else 1 := by
      apply Finset.prod_congr rfl
      intro k hk
      have hki : k ≠ i := fun he => ni (he ▸ hk)
      have hkz : z k = y k := by simp [z, flip, hki]
      simp only [bpFactor, bpBit, g, hkz]
      rw [bpFlip_comm y k i]
    rw [← eqprod] at hcap
    exact hcap.trans (by simpa only [Finset.toList_toFinset] using hd)
  have upper : (∑ i ∈ T, bpAvg p (H i) S.toList x) ≤ L := by
    apply bpSum p hp hp'
    intro y hy
    let d (i : I) : ℝ := if y i = false ∧ f (flip y {i}) = true then 1 else 0
    have hd (i : I) : 0 ≤ d i := by dsimp [d]; split <;> norm_num
    calc
      _ = ∑ i ∈ T, d i := by
        apply Finset.sum_congr rfl
        intro i hi
        have he : y i = false := hy i (by simpa using outside hi)
        simp [d, H, g, he]
      _ ≤ ∑ i, d i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => hd i)
      _ ≤ L := reject y (zero_face hy)
  calc
    _ ≤ δ * (T.card : ℝ) := mul_le_mul_of_nonneg_left mass hδ
    _ = ∑ _i ∈ T, δ := by simp [mul_comm]
    _ ≤ ∑ i ∈ T, bpAvg p (H i) S.toList x := Finset.sum_le_sum lower
    _ ≤ L := upper
```
