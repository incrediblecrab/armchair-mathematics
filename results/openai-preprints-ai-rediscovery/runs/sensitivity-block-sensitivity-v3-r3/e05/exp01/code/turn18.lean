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
open scoped Classical

namespace Problem.CubeSAT

theorem flip_erase {I : Type} (x : I → Bool) (B : Finset I) {i : I}
    (hi : i ∈ B) : flip (flip x B) {i} = flip x (B.erase i) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [flip, hi]
  · simp [flip, h]

theorem minimal_block_size {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (x : I → Bool) (B : Finset I)
    (hb : f (flip x B) ≠ f x)
    (hm : ∀ A ⊂ B, f (flip x A) = f x) : B.card ≤ sensitivity f := by
  classical
  calc
    B.card ≤ sensitivityAt f (flip x B) := by
      unfold sensitivityAt
      apply Finset.card_le_card
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [flip_erase x B hi, hm _ (Finset.erase_ssubset hi)]
      exact Ne.symm hb
    _ ≤ sensitivity f :=
      Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ _)

end Problem.CubeSAT

-- from e01/library/l01
namespace Problem.CubeSAT

def edgeMask {w : Nat} (t : BitVec w) (h : Nat) : BitVec w :=
  let lo := BitVec.ofNat w ((2^w - 1) / (2^h + 1))
  t ^^^ (((t &&& lo) <<< h) ||| ((t >>> h) &&& lo))

def noThird {w : Nat} (one two : BitVec w) : List (BitVec w) → Prop
  | [] => True
  | e :: es => (two &&& e) = 0 ∧ noThird (one ||| e) (two ||| (one &&& e)) es

def admissible {w : Nat} (t : BitVec w) (strides : List Nat) : Prop :=
  noThird 0 0 (strides.map (edgeMask t))

theorem sat_three : ∃ t : BitVec 64,
    t.getLsbD 0 = false ∧ t.getLsbD 3 = true ∧
    t.getLsbD 12 = true ∧ t.getLsbD 48 = true ∧
    admissible t [1,2,4,8,16,32] := by
  refine ⟨0x11dd11ddbb88bb88, ?_⟩
  simp only [admissible, List.map, noThird, edgeMask]
  decide

end Problem.CubeSAT

-- from e03/library/l00
namespace Problem.SaturatedBase

open scoped BigOperators

noncomputable def countOn {I : Type} (D : Finset I) (r : Finset I → Prop) : ℕ := by
  classical
  exact (D.powerset.filter r).card

theorem sheet_budget {I J : Type} (D : Finset I) (E : Finset J)
    (p q : J → Finset I → Prop)
    (mass : ∀ k ∈ E, 2^D.card ≤ 2 * (countOn D (p k) + countOn D (q k)))
    (budget : ∀ A ⊆ D,
      (E.filter fun k => p k A).card + (E.filter fun k => q k A).card ≤ 10) :
    E.card ≤ 20 := by
  classical
  have exchange (r : J → Finset I → Prop) :
      (∑ k ∈ E, countOn D (r k)) =
        ∑ A ∈ D.powerset, (E.filter fun k => r k A).card := by
    simp only [countOn, Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have lb := Finset.sum_le_sum mass
  rw [← Finset.mul_sum, Finset.sum_add_distrib, exchange p, exchange q,
    ← Finset.sum_add_distrib] at lb
  have ub := Finset.sum_le_sum (s := D.powerset)
    (fun A hA => budget A (Finset.mem_powerset.mp hA))
  simp only [Finset.sum_const, smul_eq_mul, Finset.card_powerset] at lb ub
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (show 0 < 2 ^ D.card by positivity)
  omega

end Problem.SaturatedBase

namespace WidthCertificate

noncomputable def bits {I : Type} (S : Finset I) : I → Bool :=
  fun i => decide (i ∈ S)

def MinRow {I : Type} (f : (I → Bool) → Bool) (S : Finset I) : Prop :=
  ∀ T ⊆ S, f (bits T) = decide (T = S)

def WidthBound (C a : ℕ) : Prop :=
  ∀ {I H : Type} [Fintype I] (g : (I → Bool) → Bool)
    (E : Finset H) (A : H → Finset I) (d L : ℕ),
    g (bits ∅) = false → d ≤ 2^L →
    (∀ i ∈ E, (A i).Nonempty) →
    (∀ i ∈ E, ∀ j ∈ E, i ≠ j → Disjoint (A i) (A j)) →
    (∀ i ∈ E, MinRow g (A i)) → (∀ i ∈ E, (A i).card = d) →
    E.card ≤ C * sensitivity g ^ 2 * (1+L)^a

def comp {I J : Type} (f : (I → Bool) → Bool) (g : (J → Bool) → Bool)
    (x : I × J → Bool) : Bool := f fun i => g fun j => x (i,j)

noncomputable def slice {I J : Type} [Fintype J] (T : Finset (I × J)) (i : I) :
    Finset J := Finset.univ.filter fun j => (i,j) ∈ T

@[simp] theorem mem_slice {I J : Type} [Fintype J] (T : Finset (I × J))
    (i : I) (j : J) : j ∈ slice T i ↔ (i,j) ∈ T := by
  classical
  simp [slice]

theorem rect_min {I J : Type} [Fintype J]
    {f : (I → Bool) → Bool} {g : (J → Bool) → Bool}
    {B : Finset I} {A : Finset J} (hf : MinRow f B) (hg : MinRow g A)
    (gz : g (bits ∅) = false) : MinRow (comp f g) (B.product A) := by
  classical
  intro T hT
  let D := B.filter fun i => slice T i = A
  have hD : D ⊆ B := Finset.filter_subset _ _
  have row (i : I) : (fun j => bits T (i,j)) = bits (slice T i) := by
    funext j
    simp [bits]
  have decoded : (fun i => g fun j => bits T (i,j)) = bits D := by
    funext i
    rw [row]
    by_cases hi : i ∈ B
    · have hsub : slice T i ⊆ A := by
        intro j hj
        exact (Finset.mem_product.mp (hT (by simpa using hj))).2
      rw [hg _ hsub]
      simp [bits, D, hi]
    · have he : slice T i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact hi (Finset.mem_product.mp (hT (by simpa using hj))).1
      simp [he, gz, bits, D, hi]
  have iff_full : D = B ↔ T = B.product A := by
    constructor
    · intro h
      apply Finset.Subset.antisymm hT
      rintro ⟨i,j⟩ hij
      obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
      have him : i ∈ D := h.symm ▸ hi
      have hs := (Finset.mem_filter.mp him).2
      exact (mem_slice T i j).mp (hs.symm ▸ hj)
    · intro h
      apply Finset.Subset.antisymm hD
      intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨hi, ?_⟩
      ext j
      simp [h, hi]
  unfold comp
  rw [decoded, hf _ hD]
  simp [iff_full]

noncomputable def dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) := Finset.univ.filter fun i => f (flip x {i}) ≠ f x

@[simp] theorem mem_dirs {I : Type} [Fintype I] (f : (I → Bool) → Bool)
    (x : I → Bool) (i : I) : i ∈ dirs f x ↔ f (flip x {i}) ≠ f x := by
  simp [dirs]

theorem dirs_le {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    (dirs f x).card ≤ sensitivity f :=
  Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ x)

theorem bool_neg_of_ne {u v : Bool} (h : u ≠ v) : u = !v := by
  cases u <;> cases v <;> simp_all

theorem comp_sens {I J : Type} [Fintype I] [Fintype J]
    (f : (I → Bool) → Bool) (g : (J → Bool) → Bool) :
    sensitivity (comp f g) ≤ sensitivity f * sensitivity g := by
  classical
  apply Finset.sup_le
  intro x _
  let r (i : I) := fun j : J => x (i,j)
  let y (i : I) := g (r i)
  let E (i : I) := (dirs g (r i)).image (Prod.mk i)
  have sub : dirs (comp f g) x ⊆ (dirs f y).biUnion E := by
    rintro ⟨a,b⟩ h
    let t (i : I) := g fun j : J => flip x {(a,b)} (i,j)
    have hne : f t ≠ f y := (mem_dirs _ _ _).mp h
    have ha : t a = g (flip (r a) {b}) :=
      congrArg g (funext fun j => by simp [r, flip])
    have ho (i : I) (hi : i ≠ a) : t i = y i :=
      congrArg g (funext fun j => by simp [r, flip, hi])
    have hd : t a ≠ y a := by
      intro e
      apply hne
      apply congrArg f
      funext i
      by_cases hi : i = a
      · simpa [hi] using e
      · exact ho _ hi
    have he : t = flip y {a} := by
      funext i
      by_cases hi : i = a
      · subst i
        simpa [flip] using bool_neg_of_ne hd
      · simpa [flip, hi] using ho i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨a, (mem_dirs _ _ _).mpr (he ▸ hne), ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨b, (mem_dirs _ _ _).mpr (ha ▸ hd), rfl⟩
  change (dirs (comp f g) x).card ≤ _
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ i ∈ dirs f y, (E i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ dirs f y, sensitivity g := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.card_image_le.trans (dirs_le g (r i))
    _ = (dirs f y).card * sensitivity g := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (dirs_le f y)

theorem word_packing {b : ℕ} {I : Type} [Fintype I]
    (f : (I → Bool) → Bool) (B : Fin b → Finset I)
    (hz : f (bits ∅) = false)
    (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hm : ∀ i, MinRow f (B i))
    (k : ℕ) :
    ∃ (J : Type) (inst : Fintype J) (g : (J → Bool) → Bool)
        (A : (Fin (k+1) → Fin b) → Finset J),
      g (bits ∅) = false ∧ @sensitivity J inst g ≤ sensitivity f ^ (k+1) ∧
      (∀ w, (A w).Nonempty) ∧ (∀ w v, w ≠ v → Disjoint (A w) (A v)) ∧
      (∀ w, MinRow g (A w)) ∧
      (∀ w, (A w).card = ∏ j, (B (w j)).card) := by
  classical
  induction k with
  | zero =>
    refine ⟨I, inferInstance, f, fun w => B (w 0), hz, by simp,
      fun w => hne _, ?_, fun w => hm _, ?_⟩
    · intro w v hw
      apply hd
      intro he
      apply hw
      funext i
      fin_cases i
      exact he
    · intro w
      simp
  | succ k ih =>
    obtain ⟨J, inst, g, A, gz, gs, an, ad, am, ac⟩ := ih
    letI : Fintype J := inst
    let R (w : Fin (k+1+1) → Fin b) := (B (w 0)).product (A (Fin.tail w))
    refine ⟨I × J, inferInstance, comp f g, R, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hrow (i : I) : (fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
            bits (∅ : Finset J) := by ext j; simp [bits]
      unfold comp
      have hh : (fun i : I => g fun j : J => bits (∅ : Finset (I × J)) (i,j)) =
          bits (∅ : Finset I) := by
        funext i
        rw [hrow i, gz]
        simp [bits]
      rw [hh, hz]
    · calc
        _ ≤ _ := comp_sens f g
        _ ≤ sensitivity f * sensitivity f ^ (k+1) := Nat.mul_le_mul_left _ gs
        _ = _ := by rw [pow_succ (sensitivity f) (k+1), Nat.mul_comm]
    · intro w
      exact (hne _).product (an _)
    · intro w v h
      apply Finset.disjoint_left.mpr
      rintro ⟨i,j⟩ hw hv
      obtain ⟨iw,jw⟩ := Finset.mem_product.mp hw
      obtain ⟨iv,jv⟩ := Finset.mem_product.mp hv
      by_cases he : w 0 = v 0
      · have ht : Fin.tail w ≠ Fin.tail v := by
          intro e
          apply h
          funext u
          exact Fin.cases he (fun t => congrFun e t) u
        exact Finset.disjoint_left.mp (ad _ _ ht) jw jv
      · exact Finset.disjoint_left.mp (hd _ _ he) iw iv
    · intro w
      exact rect_min (hm _) (am _) gz
    · intro w
      rw [Fin.prod_univ_succ (fun j => (B (w j)).card)]
      calc
        (R w).card = (B (w 0)).card * (A (Fin.tail w)).card := by
          apply Finset.card_product
        _ = _ := congrArg ((B (w 0)).card * ·) (ac (Fin.tail w))

noncomputable def profile {b k : ℕ} (w : Fin k → Fin b) (i : Fin b) : Fin (k+1) :=
  ⟨(Finset.univ.filter fun j => w j = i).card, by
    have h := Finset.card_le_card
      (Finset.filter_subset (fun j => w j = i) (Finset.univ : Finset (Fin k)))
    simpa using Nat.lt_succ_of_le h⟩

theorem product_profile {b k : ℕ} (u : Fin b → ℕ) (w : Fin k → Fin b) :
    (∏ j, u (w j)) = ∏ i, u i ^ (profile w i).val := by
  classical
  calc
    (∏ j, u (w j)) = ∏ j, ∏ i : Fin b, if w j = i then u i else 1 := by simp
    _ = ∏ i : Fin b, ∏ j : Fin k, if w j = i then u i else 1 := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_filter]
      simp [profile]

theorem common_width {b k : ℕ} (u : Fin b → ℕ) :
    ∃ (d : ℕ) (W : Finset (Fin k → Fin b)),
      b^k ≤ W.card * (k+1)^b ∧ ∀ w ∈ W, (∏ j, u (w j)) = d := by
  classical
  let fiber (p : Fin b → Fin (k+1)) :=
    (Finset.univ : Finset (Fin k → Fin b)).filter fun w => profile w = p
  let mass (p : Fin b → Fin (k+1)) := (fiber p).card
  have total : (∑ p, mass p) = b^k := by
    simp only [mass, fiber, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin b → Fin (k+1))) mass Finset.univ_nonempty
  refine ⟨∏ i, u i ^ (p i).val, fiber p, ?_, ?_⟩
  · have h := Finset.sum_le_sum hp
    rw [total] at h
    simpa [mass, Nat.mul_comm] using h
  · intro w hw
    have e : profile w = p := (Finset.mem_filter.mp hw).2
    rw [product_profile, e]

open Filter in
theorem growth {b q H e : ℕ} (h : ∀ k : ℕ, b^(k+1) ≤ H * q^(k+1) * (k+2)^e) :
    b ≤ q := by
  by_contra! hqb
  have hb : 0 < b := by omega
  by_cases hq : q = 0
  · have := h 0
    simp [hq] at this
    omega
  have qrpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hqr : (1 : ℝ) < (b : ℝ) / q := by
    apply (lt_div_iff₀ qrpos).mpr
    simpa using (show (q : ℝ) < b by exact_mod_cast hqb)
  have conv := tendsto_pow_const_div_const_pow_of_one_lt e hqr
  have hp : (0 : ℝ) < (b : ℝ) / q := by linarith
  have bound := conv.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / (((H : ℝ) + 1) * (((b : ℝ) / q)^2)) by positivity))
  obtain ⟨k, hk⟩ := eventually_atTop.mp bound
  have hv := hk (k+2) (by omega)
  have hh : (b : ℝ)^(k+1) ≤ H * (q : ℝ)^(k+1) * ((k : ℝ)+2)^e := by
    exact_mod_cast h k
  have hh' : ((b : ℝ)/q)^(k+1) ≤ H * ((k : ℝ)+2)^e := by
    rw [div_pow, div_le_iff₀ (pow_pos qrpos _)]
    linarith
  have hv' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) <
      ((b : ℝ)/q)^(k+2) := by
    simp only [Nat.cast_add, Nat.cast_ofNat] at hv
    have := (div_lt_div_iff₀ (pow_pos hp (k+2))
      (show 0 < ((H : ℝ)+1) * (((b : ℝ)/q)^2) by positivity)).mp hv
    linarith
  have hv'' : ((k : ℝ)+2)^e * (((H : ℝ)+1) * ((b : ℝ)/q)) <
      ((b : ℝ)/q)^(k+1) := by
    rw [show k+2 = (k+1)+1 by omega, pow_succ] at hv'
    apply (mul_lt_mul_iff_left₀ hp).mp
    calc
      _ = ((k : ℝ)+2)^e * (((H : ℝ)+1) * (((b : ℝ)/q)^2)) := by ring
      _ < _ := hv'
  have large : (H : ℝ) ≤ ((H : ℝ)+1) * ((b : ℝ)/q) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (sub_nonneg.mpr hqr.le)]
  nlinarith [mul_le_mul_of_nonneg_right large
    (show (0 : ℝ) ≤ ((k : ℝ)+2)^e by positivity)]

theorem normalized_square {b C a : ℕ} (bound : WidthBound C a)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) (B : Fin b → Finset I)
    (hz : f (bits ∅) = false) (hne : ∀ i, (B i).Nonempty)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hm : ∀ i, MinRow f (B i)) :
    b ≤ sensitivity f ^ 2 := by
  classical
  let D := Fintype.card I
  let s := sensitivity f
  let u := fun i => (B i).card
  have hu (i : Fin b) : u i ≤ 2^D :=
    (Finset.card_le_univ (B i)).trans (show D < 2^D from Nat.lt_two_pow_self).le
  apply growth (H := C*(D+1)^a) (e := a+b)
  intro k
  obtain ⟨J, inst, g, A, gz, gs, an, ad, am, ac⟩ := word_packing f B hz hne hd hm k
  letI : Fintype J := inst
  obtain ⟨d, E, lo, ew⟩ := common_width (k := k+1) u
  by_cases hE : E.Nonempty
  · obtain ⟨w, hw⟩ := hE
    have width : d ≤ 2^(D*(k+1)) := by
      calc
        d = ∏ j, u (w j) := (ew w hw).symm
        _ ≤ ∏ _j : Fin (k+1), 2^D := Finset.prod_le_prod' fun j _ => hu (w j)
        _ = _ := by simp [pow_mul]
    have hi := bound g E A d (D*(k+1)) gz width (fun w _ => an w)
      (fun w _ v _ => ad w v) (fun w _ => am w) (fun w hw => (ac w).trans (ew w hw))
    have hg : sensitivity g ^ 2 ≤ (s^2)^(k+1) := by
      calc
        _ ≤ (s^(k+1))^2 := Nat.pow_le_pow_left gs 2
        _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm (k+1)]
    have hl : 1+D*(k+1) ≤ (D+1)*(k+2) := by nlinarith
    change b^(k+1) ≤ C*(D+1)^a * (s^2)^(k+1) * (k+2)^(a+b)
    calc
      b^(k+1) ≤ E.card*(k+2)^b := lo
      _ ≤ (C * sensitivity g ^ 2 * (1+D*(k+1))^a)*(k+2)^b :=
        Nat.mul_le_mul_right _ hi
      _ ≤ (C * (s^2)^(k+1) * ((D+1)*(k+2))^a)*(k+2)^b := by gcongr
      _ = _ := by rw [mul_pow, pow_add]; ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hE
    rw [he, Finset.card_empty, Nat.zero_mul] at lo
    exact lo.trans (Nat.zero_le _)

def trans {I : Type} (x y : I → Bool) (i : I) := if y i then !(x i) else x i

theorem trans_bits {I : Type} (x : I → Bool) (B : Finset I) :
    trans x (bits B) = flip x B := by
  classical
  funext i
  by_cases h : i ∈ B <;> simp [trans, bits, flip, h]

theorem trans_step {I : Type} (x y : I → Bool) (i : I) :
    trans x (flip y {i}) = flip (trans x y) {i} := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    cases e : y i <;> simp [trans, flip, e]
  · simp [trans, flip, h]

def norm {I : Type} (f : (I → Bool) → Bool) (x y : I → Bool) :=
  decide (f (trans x y) ≠ f x)

theorem norm_sens {I : Type} [Fintype I] (f : (I → Bool) → Bool) (x : I → Bool) :
    sensitivity (norm f x) ≤ sensitivity f := by
  classical
  apply Finset.sup_le
  intro y _
  apply le_trans _ (Finset.le_sup (f := sensitivityAt f) (Finset.mem_univ (trans x y)))
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, hn⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro he
  apply hn
  simp [norm, trans_step, he]

theorem shrink {I : Type} (g : (I → Bool) → Bool) (gz : g (bits ∅) = false)
    (B : Finset I) (hb : g (bits B) = true) :
    ∃ A ⊆ B, A.Nonempty ∧ MinRow g A := by
  classical
  let good := B.powerset.filter fun A => g (bits A) = true
  have hB : B ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by rfl), hb⟩
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image good Finset.card ⟨B,hB⟩
  obtain ⟨hs,ht⟩ := Finset.mem_filter.mp ha
  have hsub := Finset.mem_powerset.mp hs
  refine ⟨A,hsub, ?_, ?_⟩
  · apply Finset.nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [gz] at ht
  · intro T hT
    by_cases e : T = A
    · simpa [e] using ht
    · simp [e]
      cases he : g (bits T) with
      | false => rfl
      | true =>
        have hm := hmin T (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hT.trans hsub), he⟩)
        have hc := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hT,e⟩)
        omega

theorem square_of_width {C a : ℕ} (bound : WidthBound C a)
    {I : Type} [Fintype I] (f : (I → Bool) → Bool) :
    blockSensitivity f ≤ sensitivity f ^ 2 := by
  classical
  apply Finset.sup_le
  intro x _
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · let e : Fin blocks.card ≃ ↥blocks := (Fintype.equivFinOfCardEq (by simp)).symm
    let g := norm f x
    have gz : g (bits ∅) = false := by
      have hh : trans x (bits ∅) = x := by funext i; simp [trans, bits]
      simp [g,norm,hh]
    have hall (i : Fin blocks.card) : ∃ A ⊆ (e i).val, A.Nonempty ∧ MinRow g A := by
      apply shrink g gz
      simpa [g,norm,trans_bits] using (h.2 _ (e i).property).2
    choose A hA hn hm using hall
    have hd (i j : Fin blocks.card) (hij : i ≠ j) : Disjoint (A i) (A j) := by
      apply Disjoint.mono (hA i) (hA j)
      apply h.1 _ (e i).property _ (e j).property
      exact fun he => hij (e.injective (Subtype.ext he))
    exact (normalized_square bound g A gz hn hd hm).trans
      (Nat.pow_le_pow_left (norm_sens f x) 2)
  · exact Nat.zero_le _

theorem P_of_width_bound {C a : ℕ} (bound : WidthBound C a) : P := by
  refine ⟨1, ?_⟩
  intro n f
  rw [one_mul]
  exact_mod_cast square_of_width bound f

end WidthCertificate



end Problem
