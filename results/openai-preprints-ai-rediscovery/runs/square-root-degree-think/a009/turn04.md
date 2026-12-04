```lean
namespace ParityPuncture

private noncomputable def low {n : ℕ} (d : ℕ) (G : Cube (Fin n) → ℝ)
    (x : Cube (Fin n)) : ℝ :=
  ∑ s ∈ (Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ d),
    fourierCoeff G s * character s x

private theorem low_coeff {n : ℕ} (d : ℕ) (G : Cube (Fin n) → ℝ)
    (t : Finset (Fin n)) :
    fourierCoeff (low d G) t = if t.card ≤ d then fourierCoeff G t else 0 := by
  classical
  unfold low
  rw [pack_coeff_sum]
  by_cases h : t.card ≤ d <;>
    simp [pack_coeff_scale, pack_coeff_ch, mul_ite, h]

private theorem sub_coeff {n : ℕ} (u v : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => u x - v x) s = fourierCoeff u s - fourierCoeff v s := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average, sub_mul,
    Finset.sum_sub_distrib, mul_sub]

theorem integral_truncation {n : ℕ} (d : ℕ) (G : Cube (Fin n) → ℝ)
    (hG : IsBoolean G) (hi : ∀ x, ∃ z : ℤ, low d G x = (z : ℝ))
    (x : Cube (Fin n)) : low d G x = 0 ∨ low d G x = G x := by
  classical
  let g := low d G
  let V := Finset.univ.filter fun s : Finset (Fin n) => s.card ≤ d
  have hz (s : Finset (Fin n)) (hs : s ∈ V) :
      fourierCoeff (fun y => g y - G y) s = 0 := by
    rw [sub_coeff]
    change fourierCoeff (low d G) s - fourierCoeff G s = 0
    rw [low_coeff, if_pos (Finset.mem_filter.mp hs).2, sub_self]
  have orth : average (fun y => g y * (g y - G y)) = 0 := calc
    _ = average (fun y => ∑ s ∈ V,
          fourierCoeff G s * ((g y - G y) * character s y)) := by
      apply congrArg average
      funext y
      change (∑ s ∈ V, fourierCoeff G s * character s y) * (g y - G y) = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s ∈ V, average (fun y =>
          fourierCoeff G s * ((g y - G y) * character s y)) :=
      cut_avg_sum V _
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro s hs
      rw [cut_avg_scale, ← coeffAvg (inferInstance : Fintype (Cube (Fin n)))
        (fun y => g y - G y) s, hz s hs, mul_zero]
  have nonneg (y : Cube (Fin n)) : 0 ≤ g y * (g y - G y) := by
    obtain ⟨z, he⟩ := hi y
    change g y = (z : ℝ) at he
    rw [he]
    by_cases h : z = 0
    · simp [h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have h' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      apply mul_nonneg_of_nonpos_of_nonpos (by linarith)
      rcases hG y with e | e <;> rw [e] <;> linarith
    · have h' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      apply mul_nonneg (by linarith)
      rcases hG y with e | e <;> rw [e] <;> linarith
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  have hsum : (∑ y, g y * (g y - G y)) = 0 :=
    (mul_eq_zero.mp orth).resolve_left (inv_ne_zero hc)
  have hle := Finset.single_le_sum (f := fun y => g y * (g y - G y))
    (fun y _ => nonneg y) (Finset.mem_univ x)
  rw [hsum] at hle
  rcases mul_eq_zero.mp (le_antisymm hle (nonneg x)) with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h)

private def splitPoint (n : ℕ) : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) where
  toFun x := (x 0, fun j => x j.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv x := by funext j; refine Fin.cases ?_ (fun i => ?_) j <;> rfl
  right_inv z := by cases z; rfl

private theorem head_avg {n : ℕ} (F : Bool → Cube (Fin n) → ℝ)
    (w : Cube (Fin n) → ℝ) (h : ∀ y, F false y + F true y = 2 * w y) :
    average (fun x : Cube (Fin (n+1)) => F (x 0) (fun j => x j.succ)) =
      average w := by
  classical
  have cn : Fintype.card (Cube (Fin (n+1))) = 2 * Fintype.card (Cube (Fin n)) := by
    simpa only [Fintype.card_prod, Fintype.card_bool] using Fintype.card_congr (splitPoint n)
  have cr : (Fintype.card (Cube (Fin (n+1))) : ℝ) =
      2 * (Fintype.card (Cube (Fin n)) : ℝ) := by exact_mod_cast cn
  have hs : (∑ x : Cube (Fin (n+1)), F (x 0) (fun j => x j.succ)) =
      2 * ∑ y, w y := calc
    _ = ∑ z : Bool × Cube (Fin n), F z.1 z.2 :=
      (splitPoint n).sum_comp (fun z => F z.1 z.2)
    _ = (∑ y, F false y) + ∑ y, F true y := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool] <;> ac_rfl
    _ = ∑ y, (F false y + F true y) := Finset.sum_add_distrib.symm
    _ = _ := by simp_rw [h]; rw [Finset.mul_sum]
  have hc : (Fintype.card (Cube (Fin n)) : ℝ) ≠ 0 := by positivity
  simp only [average, hs, cr]
  field_simp [hc]

private noncomputable def join {n : ℕ} (u v : Cube (Fin n) → ℝ)
    (x : Cube (Fin (n+1))) : ℝ :=
  u (fun j => x j.succ) + sign (x 0) * v (fun j => x j.succ)

private theorem no_head {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ s.map (Fin.succEmb n) := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero j hj

private theorem shift_char {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin (n+1))) :
    character (s.map (Fin.succEmb n)) x = character s (fun j => x j.succ) := by
  simp [character, Finset.prod_map]

private theorem join_coeff {n : ℕ} (u v : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (join u v) (s.map (Fin.succEmb n)) = fourierCoeff u s ∧
    fourierCoeff (join u v) (insert 0 (s.map (Fin.succEmb n))) = fourierCoeff v s := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin (n+1)))),
    coeffAvg (inferInstance : Fintype (Cube (Fin n))), ch_ins (no_head s), shift_char, join]
  constructor
  · apply head_avg (fun b y => (u y + sign b * v y) * character s y)
    intro y
    norm_num [sign] <;> ring
  · apply head_avg (fun b y => (u y + sign b * v y) * (sign b * character s y))
    intro y
    norm_num [sign] <;> ring

private theorem split_mask {n : ℕ} (S : Finset (Fin (n+1))) :
    ∃ t : Finset (Fin n), S = t.map (Fin.succEmb n) ∨
      S = insert 0 (t.map (Fin.succEmb n)) := by
  classical
  let t := Finset.univ.filter fun i : Fin n => i.succ ∈ S
  have ht (i : Fin n) : i.succ ∈ t.map (Fin.succEmb n) ↔ i.succ ∈ S := by
    constructor
    · intro h
      obtain ⟨j,hj,e⟩ := Finset.mem_map.mp h
      change j.succ = i.succ at e
      exact e ▸ (Finset.mem_filter.mp hj).2
    · intro h
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩
  refine ⟨t, ?_⟩
  by_cases h : 0 ∈ S
  · right
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h]
    · simp [Fin.succ_ne_zero, ht]
  · left
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, no_head]
    · exact (ht j).symm

private theorem compl_char {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin n)) :
    character sᶜ x = character Finset.univ x * character s x := by
  classical
  have hd : Disjoint s sᶜ :=
    Finset.disjoint_left.mpr (fun _ hi hc => (Finset.mem_compl.mp hc) hi)
  have e : character s x * character sᶜ x = character Finset.univ x := calc
    _ = character (s ∪ sᶜ) x := by simp only [character, Finset.prod_union hd]
    _ = _ := by simp
  rw [← e, mul_right_comm, cut_char_self, one_mul]

private theorem twist_coeff {n : ℕ} (h : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (fun x => character Finset.univ x * h x) s = fourierCoeff h sᶜ := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  apply congrArg average
  funext x
  rw [compl_char]
  ring

private theorem puncture_aux (G g : Cube (Fin 15) → ℝ) (hG : IsBoolean G)
    (gap : ∀ s : Finset (Fin 15), s.card = 8 → fourierCoeff G s = 0)
    (part : ∀ x, g x = 0 ∨ g x = G x)
    (spec : ∀ s, fourierCoeff g s = if s.card ≤ 7 then fourierCoeff G s else 0) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      singletonSum f = singletonSum G + fourierCoeff G Finset.univ := by
  classical
  let v (y : Cube (Fin 15)) := character Finset.univ y * (G y - g y)
  let f := join g v
  have away (s : Finset (Fin 15)) :
      fourierCoeff f (s.map (Fin.succEmb 15)) =
        if s.card ≤ 7 then fourierCoeff G s else 0 :=
    ((join_coeff g v s).1).trans (spec s)
  have hit (s : Finset (Fin 15)) :
      fourierCoeff f (insert 0 (s.map (Fin.succEmb 15))) =
        if (sᶜ : Finset (Fin 15)).card ≤ 7 then 0 else fourierCoeff G sᶜ := by
    rw [(join_coeff g v s).2]
    change fourierCoeff (fun y => character Finset.univ y * (G y - g y)) s = _
    rw [twist_coeff, sub_coeff, spec]
    split <;> simp_all
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x
    let y : Cube (Fin 15) := fun j => x j.succ
    change g y + sign (x 0) * (character Finset.univ y * (G y - g y)) = -1 ∨
      g y + sign (x 0) * (character Finset.univ y * (G y - g y)) = 1
    rcases part y with h | h
    · have hh := cut_char_self Finset.univ y
      have hp := mul_eq_zero.mp (show (character Finset.univ y + 1) *
          (character Finset.univ y - 1) = 0 by nlinarith only [hh])
      rcases hG y with e | e <;> rcases hp with p | p <;> cases b : x 0 <;>
        simp [h, e, sign] <;> first | left; linarith | right; linarith
    · simpa [h] using hG y
  · apply Finset.sup_le
    intro S hS
    have hn := (Finset.mem_filter.mp hS).2
    obtain ⟨t, he | he⟩ := split_mask (n := 15) S
    · subst S
      rw [Finset.card_map]
      by_contra! hh
      exact hn ((away t).trans (if_neg (by omega)))
    · subst S
      rw [Finset.card_insert_of_notMem (no_head t), Finset.card_map]
      by_contra! hh
      have hc : (tᶜ : Finset (Fin 15)).card = 15 - t.card := by
        simp [Finset.card_compl]
      rw [hit] at hn
      by_cases h : (tᶜ : Finset (Fin 15)).card ≤ 7
      · exact hn (if_pos h)
      · exact hn ((if_neg h).trans (gap _ (by omega)))
  · have h0 : fourierCoeff f {0} = fourierCoeff G Finset.univ := by
      simpa using hit (∅ : Finset (Fin 15))
    have hj (j : Fin 15) : fourierCoeff f {j.succ} = fourierCoeff G {j} := by
      simpa using away ({j} : Finset (Fin 15))
    unfold singletonSum
    rw [Fin.sum_univ_succ]
    simp only [h0, hj, add_comm]

theorem septic_from_punctured_table (G : Cube (Fin 15) → ℝ) (hG : IsBoolean G)
    (gap : ∀ s : Finset (Fin 15), s.card = 8 → fourierCoeff G s = 0)
    (hi : ∀ x, ∃ z : ℤ,
      (∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 15) => s.card ≤ 7),
        fourierCoeff G s * character s x) = (z : ℝ)) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      singletonSum f = singletonSum G + fourierCoeff G Finset.univ :=
  puncture_aux G (low 7 G) hG gap (integral_truncation 7 G hG hi) (low_coeff 7 G)

private def relativeTail {n : ℕ} (x : Cube (Fin (n+1))) : Cube (Fin n) :=
  fun i => if x 0 then !(x i.succ) else x i.succ

private noncomputable def part {n : ℕ} (a : ℝ) (H : Cube (Fin n) → ℝ)
    (x : Cube (Fin n)) : ℝ :=
  (1/2) * (H x + a * H (fun i => !(x i)))

private noncomputable def lift {n : ℕ} (H : Cube (Fin n) → ℝ) :
    Cube (Fin (n+1)) → ℝ :=
  join (part (-1) H) (part 1 H)

private theorem lift_at {n : ℕ} (H : Cube (Fin n) → ℝ) (x : Cube (Fin (n+1))) :
    lift H x = sign (x 0) * H (relativeTail x) := by
  change lift H x = sign (x 0) * H (fun i => if x 0 then !(x i.succ) else x i.succ)
  cases b : x 0 <;> simp [lift, join, part, b, sign] <;> ring

private theorem part_coeff {n : ℕ} (a : ℝ) (H : Cube (Fin n) → ℝ)
    (s : Finset (Fin n)) :
    fourierCoeff (part a H) s =
      ((1 + a * (-1 : ℝ)^s.card)/2) * fourierCoeff H s := by
  classical
  have addc (u v : Cube (Fin n) → ℝ) :
      fourierCoeff (fun y => u y + v y) s = fourierCoeff u s + fourierCoeff v s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  have rev : fourierCoeff (fun y : Cube (Fin n) => H (fun i => !(y i))) s =
      (-1 : ℝ)^s.card * fourierCoeff H s := by
    have h := (delay_reflect_laws H (fun _ => true)).2 s
    have e : character s (fun _ => true) = (-1 : ℝ)^s.card := by
      simp [character, sign]
    rw [e] at h
    exact h
  unfold part
  rw [pack_coeff_scale, addc, pack_coeff_scale, rev]
  ring

private theorem lift_coeff {n : ℕ} (H : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (lift H) (s.map (Fin.succEmb n)) =
      ((1 - (-1 : ℝ)^s.card)/2) * fourierCoeff H s ∧
    fourierCoeff (lift H) (insert 0 (s.map (Fin.succEmb n))) =
      ((1 + (-1 : ℝ)^s.card)/2) * fourierCoeff H s := by
  unfold lift
  constructor
  · rw [(join_coeff _ _ s).1, part_coeff]
    ring
  · rw [(join_coeff _ _ s).2, part_coeff, one_mul]

private theorem insert_shift_univ (n : ℕ) :
    insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) = Finset.univ := by
  ext i
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)

theorem septic_from_fourteen (H : Cube (Fin 14) → ℝ) (hH : IsBoolean H)
    (hi : ∀ x, ∃ z : ℤ,
      (∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 14) => s.card ≤ 7),
        fourierCoeff H s * character s x) = (z : ℝ)) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      singletonSum f = fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ := by
  classical
  let G := lift H
  let g := lift (low 7 H)
  have hG : IsBoolean G := by
    intro x
    change lift H x = -1 ∨ lift H x = 1
    rw [lift_at]
    rcases hH (relativeTail x) with h | h <;> cases b : x 0 <;> simp [sign, h]
  have hp (x : Cube (Fin 15)) : g x = 0 ∨ g x = G x := by
    rcases integral_truncation 7 H hH hi (relativeTail x) with h | h
    · left
      simp [g, lift_at, h]
    · right
      simp only [g, G, lift_at, h]
  have gap (s : Finset (Fin 15)) (hs : s.card = 8) : fourierCoeff G s = 0 := by
    obtain ⟨t, e | e⟩ := split_mask (n := 14) s
    · subst s
      rw [Finset.card_map] at hs
      rw [(lift_coeff H t).1, hs]
      norm_num
    · subst s
      rw [Finset.card_insert_of_notMem (no_head t), Finset.card_map] at hs
      rw [(lift_coeff H t).2, show t.card = 7 by omega]
      norm_num
  have spec (s : Finset (Fin 15)) :
      fourierCoeff g s = if s.card ≤ 7 then fourierCoeff G s else 0 := by
    obtain ⟨t, e | e⟩ := split_mask (n := 14) s
    · subst s
      rw [(lift_coeff (low 7 H) t).1, (lift_coeff H t).1, low_coeff, Finset.card_map]
      by_cases h : t.card ≤ 7 <;> simp [h]
    · subst s
      rw [(lift_coeff (low 7 H) t).2, (lift_coeff H t).2, low_coeff,
        Finset.card_insert_of_notMem (no_head t), Finset.card_map]
      by_cases h : t.card ≤ 6
      · rw [if_pos (show t.card ≤ 7 by omega), if_pos (by omega)]
      · by_cases e : t.card = 7
        · norm_num [e]
        · rw [if_neg (show ¬t.card ≤ 7 by omega), if_neg (by omega), mul_zero]
  obtain ⟨f,hb,hd,hL⟩ := puncture_aux G g hG gap hp spec
  have h0 : fourierCoeff G {0} = fourierCoeff H ∅ := by
    simpa [G] using (lift_coeff H ∅).2
  have hj (j : Fin 14) : fourierCoeff G {j.succ} = fourierCoeff H {j} := by
    simpa [G] using (lift_coeff H {j}).1
  have hfull : fourierCoeff G Finset.univ = fourierCoeff H Finset.univ := by
    have e := (lift_coeff H Finset.univ).2
    rw [insert_shift_univ] at e
    norm_num at e
    exact e
  have hsum : singletonSum G = fourierCoeff H ∅ + singletonSum H := by
    unfold singletonSum
    rw [Fin.sum_univ_succ]
    simp only [h0, hj]
  exact ⟨f,hb,hd,by rw [hL, hsum, hfull]⟩

end ParityPuncture

namespace PunctureCode

private def shift (v : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => v k

private def step (a : ℤ) (v : ℕ → ℤ) (k : ℕ) : ℤ :=
  v k + a * shift v k

private theorem step_comm (a b : ℤ) (v : ℕ → ℤ) :
    step a (step b v) = step b (step a v) := by
  funext k
  cases k with
  | zero => simp [step, shift]
  | succ k =>
    cases k <;> simp [step, shift] <;> ring

private def minusRow : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | m+1 => step (-1) (minusRow m)

private def kernel : ℕ → ℕ → ℕ → ℤ
  | 0, m => minusRow m
  | p+1, m => step 1 (kernel p m)

private theorem kernel_plus (p m : ℕ) :
    kernel (p+1) m = step 1 (kernel p m) := rfl

private theorem kernel_minus (p m : ℕ) :
    kernel p (m+1) = step (-1) (kernel p m) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change step 1 (kernel p (m+1)) = step (-1) (step 1 (kernel p m))
    rw [ih]
    exact step_comm _ _ _

private def pool {ι : Type*} (u : Finset ι) (D : ι → Bool) (k : ℕ) : ℤ :=
  ∑ t ∈ u.powerset, if t.card ≤ k then ∏ i ∈ t, TileResynthesis.sgn (D i) else 0

private theorem powerset_split {ι : Type*} [DecidableEq ι] (a : ι) (u : Finset ι)
    (ha : a ∉ u) (F : Finset ι → ℤ) :
    (∑ t ∈ (insert a u).powerset, F t) =
      (∑ t ∈ u.powerset, F t) + ∑ t ∈ u.powerset, F (insert a t) := by
  classical
  have hn (t : Finset ι) (ht : t ∈ u.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  have he : (insert a u).powerset = u.powerset ∪ u.powerset.image (insert a) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powerset]
    constructor
    · intro h
      by_cases h' : a ∈ t
      · right
        refine ⟨t.erase a, ?_, Finset.insert_erase h'⟩
        intro j hj
        exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hj))).resolve_left
          (Finset.mem_erase.mp hj).1
      · left
        intro j hj
        exact (Finset.mem_insert.mp (h hj)).resolve_left (by rintro rfl; exact h' hj)
    · rintro (h | ⟨v,h,rfl⟩)
      · exact h.trans (Finset.subset_insert _ _)
      · exact Finset.insert_subset_insert _ h
  have hd : Disjoint u.powerset (u.powerset.image (insert a)) := by
    apply Finset.disjoint_left.mpr
    intro t ht hi
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hi
    exact hn _ ht (Finset.mem_insert_self _ _)
  have hinj : Set.InjOn (insert a) (↑u.powerset : Set (Finset ι)) := by
    intro s hs t ht h
    simpa [hn s hs, hn t ht] using congrArg (fun v : Finset ι => v.erase a) h
  rw [he, Finset.sum_union hd, Finset.sum_image hinj]

private theorem pool_insert {ι : Type*} [DecidableEq ι] (a : ι) (u : Finset ι)
    (ha : a ∉ u) (D : ι → Bool) :
    pool (insert a u) D = step (TileResynthesis.sgn (D a)) (pool u D) := by
  funext k
  let F (d : ℕ) (t : Finset ι) : ℤ :=
    if t.card ≤ d then ∏ i ∈ t, TileResynthesis.sgn (D i) else 0
  have hn (t : Finset ι) (ht : t ∈ u.powerset) : a ∉ t :=
    fun h => ha (Finset.mem_powerset.mp ht h)
  change (∑ t ∈ (insert a u).powerset, F k t) =
    (∑ t ∈ u.powerset, F k t) + TileResynthesis.sgn (D a) * shift (pool u D) k
  rw [powerset_split a u ha]
  congr 1
  cases k with
  | zero =>
    rw [show shift (pool u D) 0 = 0 from rfl, mul_zero]
    apply Finset.sum_eq_zero
    intro t ht
    simp [F, Finset.card_insert_of_notMem (hn t ht)]
  | succ k =>
    change (∑ t ∈ u.powerset, F (k+1) (insert a t)) =
      TileResynthesis.sgn (D a) * ∑ t ∈ u.powerset, F k t
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    by_cases h : t.card ≤ k <;>
      simp [F, Finset.card_insert_of_notMem (hn t ht), hn t ht, h]

private theorem pool_eval {ι : Type*} [DecidableEq ι] (u : Finset ι) (D : ι → Bool) :
    pool u D = kernel (u.filter (fun i => D i = false)).card
      (u.filter (fun i => D i = true)).card := by
  induction u using Finset.induction_on with
  | empty =>
    funext k
    simp [pool, kernel, minusRow]
  | @insert a u ha ih =>
    rw [pool_insert a u ha, ih]
    cases h : D a <;>
      simp [Finset.filter_insert, h, ha, TileResynthesis.sgn, kernel_plus, kernel_minus]

def distance (x y : Cube (Fin 14)) : ℕ :=
  (Finset.univ.filter (fun i => (x i != y i) = true)).card

def weight (w : ℕ) : ℤ :=
  if w = 0 then 2477 else if w = 1 then 429 else if w ≤ 3 then -33
  else if w ≤ 5 then 9 else if w ≤ 7 then -5 else if w ≤ 9 then 5
  else if w ≤ 11 then -9 else if w ≤ 13 then 33 else -429

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem kernel_table :
    ∀ w : Fin 15, kernel (14-w.val) w.val 7 = 4 * weight w.val := by decide

private def masks14 : Finset (Finset (Fin 14)) :=
  Finset.univ.filter fun s => s.card ≤ 7

private theorem kernel_identity (x y : Cube (Fin 14)) :
    (∑ s ∈ masks14, character s x * character s y) =
      4 * (weight (distance x y) : ℝ) := by
  classical
  let D (i : Fin 14) := x i != y i
  have he (s : Finset (Fin 14)) :
      ((∏ i ∈ s, TileResynthesis.sgn (D i) : ℤ) : ℝ) = character s x * character s y := by
    simp only [Int.cast_prod, character, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hx : x i <;> cases hy : y i <;> norm_num [D, TileResynthesis.sgn, sign, hx, hy]
  have hcast : ((pool Finset.univ D 7 : ℤ) : ℝ) =
      ∑ s ∈ masks14, character s x * character s y := by
    rw [pool, Finset.powerset_univ, Int.cast_sum, masks14, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.card ≤ 7
    · simpa only [if_pos h] using he t
    · simp [h]
  have hw : (Finset.univ.filter (fun i => D i = true)).card = distance x y := rfl
  have hcomp : Finset.univ.filter (fun i => D i = false) =
      (Finset.univ.filter (fun i => D i = true))ᶜ := by
    ext i
    cases h : D i <;> simp [h]
  have hc : (Finset.univ.filter (fun i => D i = false)).card = 14 - distance x y := by
    rw [hcomp, Finset.card_compl, hw]
    rfl
  have hle : distance x y ≤ 14 := by
    simpa only [hw, Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (fun i => D i = true))
  have hh := kernel_table ⟨distance x y, by omega⟩
  rw [← hcast, pool_eval, hc, hw]
  exact_mod_cast hh

noncomputable def trunc (H : Cube (Fin 14) → ℝ) (x : Cube (Fin 14)) : ℝ :=
  ∑ s ∈ masks14, fourierCoeff H s * character s x

private theorem coeff14 (H : Cube (Fin 14) → ℝ) (s : Finset (Fin 14)) :
    fourierCoeff H s = (1/16384 : ℝ) * ∑ y, H y * character s y := by
  classical
  have hc : (Fintype.card (Cube (Fin 14)) : ℝ) = 16384 := by norm_num [Cube]
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin 14))), average, hc, one_div]

private theorem trunc_formula (H : Cube (Fin 14) → ℝ) (x : Cube (Fin 14)) :
    trunc H x = (1/4096 : ℝ) * ∑ y, H y * (weight (distance y x) : ℝ) := by
  classical
  calc
    _ = ∑ s ∈ masks14, (1/16384 : ℝ) *
          ∑ y, H y * (character s y * character s x) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [coeff14, mul_assoc, Finset.sum_mul]
    _ = (1/16384 : ℝ) * ∑ y, H y * ∑ s ∈ masks14, character s y * character s x := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [kernel_identity]
      have h (y : Cube (Fin 14)) : H y * (4 * (weight (distance y x) : ℝ)) =
          4 * (H y * (weight (distance y x) : ℝ)) := by ring
      simp_rw [h]
      rw [← Finset.mul_sum]
      ring

def row (b : Cube (Fin 14) → Bool) (x : Cube (Fin 14)) : ℤ :=
  ∑ y, if b y then weight (distance y x) else 0

def merit (y : Cube (Fin 14)) : ℤ :=
  1 + (∑ i, TileResynthesis.sgn (y i)) + ∏ i, TileResynthesis.sgn (y i)

def loss (b : Cube (Fin 14) → Bool) : ℤ :=
  ∑ y, if b y then merit y else 0

private theorem cast_sgn (b : Bool) : (TileResynthesis.sgn b : ℝ) = sign b := by
  cases b <;> norm_num [TileResynthesis.sgn, sign]

private theorem obj_formula (H : Cube (Fin 14) → ℝ) :
    fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ =
      (1/16384 : ℝ) * ∑ y, H y * (merit y : ℝ) := by
  classical
  have hs : singletonSum H = (1/16384 : ℝ) * ∑ y, H y * ∑ i, sign (y i) := by
    simp only [singletonSum, coeff14, character, Finset.prod_singleton]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [Finset.mul_sum]
  rw [hs, coeff14 H ∅, coeff14 H Finset.univ, ← mul_add, ← mul_add,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply congrArg ((1/16384 : ℝ) * ·)
  apply Finset.sum_congr rfl
  intro y _
  simp [merit, character, cast_sgn, mul_add]

private theorem one_coeff (s : Finset (Fin 14)) :
    fourierCoeff (fun _ : Cube (Fin 14) => 1) s = if ∅ = s then 1 else 0 := by
  have e : (fun _ : Cube (Fin 14) => (1:ℝ)) = character (∅ : Finset (Fin 14)) := by
    funext y
    simp [character]
  rw [e, pack_coeff_ch]

private theorem signed_sum (b : Cube (Fin 14) → Bool) (w : Cube (Fin 14) → ℤ) :
    (∑ y, sign (b y) * (w y : ℝ)) =
      (∑ y, (w y : ℝ)) - 2 * ((∑ y, if b y then w y else 0 : ℤ) : ℝ) := by
  rw [Int.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  cases h : b y <;> simp [h, sign] <;> ring

private theorem signed_trunc (b : Cube (Fin 14) → Bool) (x : Cube (Fin 14)) :
    trunc (fun y => sign (b y)) x = 1 - (row b x : ℝ)/2048 := by
  have hm := trunc_formula (fun _ => 1) x
  simp [trunc, one_coeff, ite_mul, masks14, character] at hm
  rw [trunc_formula, signed_sum b (fun y => weight (distance y x))]
  unfold row
  linarith only [hm]

private theorem signed_objective (b : Cube (Fin 14) → Bool) :
    let H := fun y => sign (b y)
    fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ =
      1 - (loss b : ℝ)/8192 := by
  dsimp only
  have hn : (∅ : Finset (Fin 14)) ≠ Finset.univ := by decide
  have hm := obj_formula (fun _ => 1)
  simp [singletonSum, one_coeff, hn] at hm
  rw [obj_formula, signed_sum b merit]
  unfold loss
  linarith only [hm]

theorem punctured_seed_test (b : Cube (Fin 14) → Bool) :
    let H := fun y => sign (b y)
    ((∀ x, ∃ z : ℤ,
        (∑ s ∈ (Finset.univ.filter fun s : Finset (Fin 14) => s.card ≤ 7),
          fourierCoeff H s * character s x) = (z : ℝ)) ∧
      85/32 ≤ fourierCoeff H ∅ + singletonSum H + fourierCoeff H Finset.univ) ↔
    ((∀ x, (2048 : ℤ) ∣ row b x) ∧ loss b ≤ -13568) := by
  change ((∀ x, ∃ z : ℤ, trunc (fun y => sign (b y)) x = (z : ℝ)) ∧ _) ↔ _
  rw [signed_objective b]
  constructor
  · rintro ⟨hi, hL⟩
    constructor
    · intro x
      obtain ⟨z,hz⟩ := hi x
      rw [signed_trunc] at hz
      refine ⟨1-z, ?_⟩
      exact_mod_cast (show (row b x : ℝ) = 2048*(1-(z : ℝ)) by linarith only [hz])
    · exact_mod_cast (show (loss b : ℝ) ≤ -13568 by linarith only [hL])
  · rintro ⟨hr, hL⟩
    constructor
    · intro x
      obtain ⟨z,hz⟩ := hr x
      refine ⟨1-z, ?_⟩
      rw [signed_trunc, hz]
      push_cast
      ring
    · have h : (loss b : ℝ) ≤ -13568 := by exact_mod_cast hL
      linarith only [h]

theorem strict_seed_of_table (b : Cube (Fin 14) → Bool)
    (hr : ∀ x, (2048 : ℤ) ∣ row b x) (hL : loss b ≤ -13568) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      Real.sqrt (fourierDegree f) < singletonSum f := by
  let H := fun y => sign (b y)
  have hH : IsBoolean H := by
    intro x
    cases e : b x <;> simp [H, sign, e]
  obtain ⟨hi, hobj⟩ := (punctured_seed_test b).2 ⟨hr, hL⟩
  obtain ⟨f, hf, hd, he⟩ := ParityPuncture.septic_from_fourteen H hH hi
  refine ⟨f, hf, hd, lt_of_lt_of_le ?_ (hobj.trans he.ge)⟩
  have hd' : (fourierDegree f : ℝ) ≤ 7 := by exact_mod_cast hd
  have hs := Real.sq_sqrt (Nat.cast_nonneg (fourierDegree f) : (0:ℝ) ≤ fourierDegree f)
  by_contra! h
  have hh := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 85/32) h
  nlinarith only [hh, hd', hs]

def errorCost (b : Cube (Fin 14) → Bool) : ℤ :=
  ∑ y, if b y = decide (merit y < 0) then 0 else |merit y|

private def walkMin : ℕ → ℤ → ℤ → ℤ
  | 0, a, p => min 0 (a+p)
  | n+1, a, p => walkMin n (a+1) p + walkMin n (a-1) (-p)

private def terminal (n : ℕ) (a p : ℤ) (y : Cube (Fin n)) : ℤ :=
  min 0 (a + (∑ i, TileResynthesis.sgn (y i)) + p * ∏ i, TileResynthesis.sgn (y i))

private theorem sum_terminal (n : ℕ) (a p : ℤ) :
    (∑ y, terminal n a p y) = walkMin n a p := by
  induction n generalizing a p with
  | zero => simp [terminal, walkMin, Cube]
  | succ n ih =>
    let F (z : Bool × Cube (Fin n)) :=
      terminal n (a + TileResynthesis.sgn z.1) (p * TileResynthesis.sgn z.1) z.2
    have e (y : Cube (Fin (n+1))) :
        terminal (n+1) a p y = F (ParityPuncture.splitPoint n y) := by
      change terminal (n+1) a p y = terminal n (a + TileResynthesis.sgn (y 0))
        (p * TileResynthesis.sgn (y 0)) (fun i => y i.succ)
      unfold terminal
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [add_assoc, mul_assoc]
    calc
      _ = ∑ y, F (ParityPuncture.splitPoint n y) := Finset.sum_congr rfl fun y _ => e y
      _ = ∑ z, F z := (ParityPuncture.splitPoint n).sum_comp F
      _ = _ := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool, F, ih]
        simp [walkMin, TileResynthesis.sgn, sub_eq_add_neg, add_comm]

set_option maxHeartbeats 0 in
private theorem optimum : (∑ y, min 0 (merit y)) = -15832 := by
  have hc : walkMin 14 1 1 = -15832 := by decide
  simpa [terminal, merit] using (sum_terminal 14 1 1).trans hc

theorem errorCost_eq (b : Cube (Fin 14) → Bool) : errorCost b = loss b + 15832 := by
  have he (x : Cube (Fin 14)) :
      (if b x = decide (merit x < 0) then 0 else |merit x|) =
        (if b x then merit x else 0) - min 0 (merit x) := by
    by_cases h : merit x < 0
    · cases e : b x <;> simp [h, abs_of_neg h, min_eq_right h.le]
    · have hn : 0 ≤ merit x := by omega
      cases e : b x <;> simp [h, abs_of_nonneg hn, min_eq_left hn]
  unfold errorCost loss
  simp_rw [he]
  rw [Finset.sum_sub_distrib, optimum]
  ring

/-- It suffices to correct the threshold table `decide (merit y < 0)` into
a solution of the translate congruences. Errors on its two tie layers are
free; elsewhere each changed bit costs the absolute value of its merit. -/
theorem strict_seed_of_correction (b : Cube (Fin 14) → Bool)
    (hcode : ∀ x, (2048 : ℤ) ∣ row b x) (hcost : errorCost b ≤ 2264) :
    ∃ f : Cube (Fin 16) → ℝ, IsBoolean f ∧ fourierDegree f ≤ 7 ∧
      Real.sqrt (fourierDegree f) < singletonSum f := by
  apply strict_seed_of_table b hcode
  rw [errorCost_eq] at hcost
  omega

end PunctureCode
```
