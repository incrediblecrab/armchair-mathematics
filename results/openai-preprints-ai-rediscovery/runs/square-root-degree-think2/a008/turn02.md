```lean
namespace RoutedGate

open Polynomial

inductive Expansion {ι : Type} (U : Set ι) (d : ℕ) :
    (Cube ι → ℝ) → Polynomial ℝ → Prop where
  | atom (s : Finset ι) (hs : ∀ i ∈ s, i ∈ U) (hd : s.card ≤ d) :
      Expansion U d (character s) (X ^ s.card)
  | plus {f g p q} : Expansion U d f p → Expansion U d g q →
      Expansion U d (fun x => f x + g x) (p + q)
  | scale (a : ℝ) {f p} : Expansion U d f p →
      Expansion U d (fun x => a * f x) (C a * p)

def Pure (d : ℕ) (p : Polynomial ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : Cube ι → ℝ),
    IsBoolean f ∧ Expansion Set.univ d f p

inductive Curve (d : ℕ) : Polynomial ℝ → Prop where
  | pure {p} : Pure d p → Curve d p
  | mix (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) {p q} :
      Curve d p → Curve d q → Curve d (C t * p + C (1-t) * q)

noncomputable def substPoly {ι : Type} [Fintype ι]
    (w : Finset ι → ℝ) (z : ι → Polynomial ℝ) : Polynomial ℝ := by
  classical
  exact ∑ s, C (w s) * ∏ i ∈ s, z i

private theorem widen {ι : Type} {U V : Set ι} {d e f p}
    (h : Expansion U d f p) (hU : U ⊆ V) (hd : d ≤ e) :
    Expansion V e f p := by
  induction h with
  | atom s hs hk => exact .atom s (fun i hi => hU (hs i hi)) (hk.trans hd)
  | plus _ _ ih ik => exact .plus ih ik
  | scale a _ ih => exact .scale a ih

private theorem rename {ι κ : Type} {U : Set ι} {V : Set κ} {d f p}
    (h : Expansion U d f p) (e : ι ↪ κ) (he : ∀ i ∈ U, e i ∈ V) :
    Expansion V d (fun x => f (fun i => x (e i))) p := by
  classical
  induction h with
  | atom s hs hd =>
    have hv (j : κ) (hj : j ∈ s.map e) : j ∈ V := by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      exact he i (hs i hi)
    have hc : character (s.map e) = fun x => character s (fun i => x (e i)) := by
      funext x
      simp [character]
    simpa only [hc, Finset.card_map] using
      (Expansion.atom (U := V) (d := d) (s.map e) hv (by simpa using hd))
  | plus _ _ ih ik => exact .plus ih ik
  | scale a _ ih => exact .scale a ih

private theorem atomTimes {ι : Type} {U V : Set ι} {d e g q}
    (s : Finset ι) (hs : ∀ i ∈ s, i ∈ U) (hd : s.card ≤ d)
    (hg : Expansion V e g q) (dis : Disjoint U V) :
    Expansion (U ∪ V) (d+e) (fun x => character s x * g x) (X ^ s.card * q) := by
  classical
  induction hg with
  | atom t ht hk =>
    have hst : Disjoint s t := Finset.disjoint_left.mpr fun i hi hj =>
      Set.disjoint_left.mp dis (hs i hi) (ht i hj)
    have hv (i : ι) (hi : i ∈ s ∪ t) : i ∈ U ∪ V := by
      rcases Finset.mem_union.mp hi with h | h
      · exact Or.inl (hs i h)
      · exact Or.inr (ht i h)
    have hc : character (s ∪ t) = fun x => character s x * character t x := by
      funext x
      exact Finset.prod_union hst
    simpa only [hc, Finset.card_union_of_disjoint hst, pow_add] using
      (Expansion.atom (U := U ∪ V) (d := d+e) (s ∪ t) hv
        (by rw [Finset.card_union_of_disjoint hst]; exact Nat.add_le_add hd hk))
  | plus _ _ ih ik => simpa only [mul_add] using Expansion.plus ih ik
  | scale a _ ih => simpa only [mul_left_comm] using Expansion.scale a ih

private theorem times {ι : Type} {U V : Set ι} {d e f g p q}
    (hf : Expansion U d f p) (hg : Expansion V e g q) (dis : Disjoint U V) :
    Expansion (U ∪ V) (d+e) (fun x => f x * g x) (p*q) := by
  induction hf with
  | atom s hs hd => exact atomTimes s hs hd hg dis
  | plus _ _ ih ik => simpa only [add_mul] using Expansion.plus ih ik
  | scale a _ ih => simpa only [mul_assoc] using Expansion.scale a ih

private theorem zeroExp {ι : Type} (U : Set ι) (d : ℕ) :
    Expansion U d (fun _ => 0) 0 := by
  simpa using Expansion.scale 0
    (Expansion.atom (U := U) (d := d) ∅ (by simp) (by simp))

private theorem sumExp {ι κ : Type} {U : Set ι} {d : ℕ}
    (S : Finset κ) (f : κ → Cube ι → ℝ) (p : κ → Polynomial ℝ)
    (h : ∀ i ∈ S, Expansion U d (f i) (p i)) :
    Expansion U d (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, p i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zeroExp U d
  | @insert a S ha ih =>
    simpa only [Finset.sum_insert ha] using
      Expansion.plus (h a (Finset.mem_insert_self a S))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem pureSubst {ι : Type} [Fintype ι] (w : Finset ι → ℝ)
    (d D : ℕ) (hw : ∀ s, w s ≠ 0 → s.card ≤ d)
    (hb : IsBoolean (fun x => ∑ s, w s * character s x))
    (p : ι → Polynomial ℝ) (hp : ∀ i, Pure D (p i)) :
    Pure (d*D) (substPoly w p) := by
  classical
  choose κ K f hf he using hp
  letI : ∀ i, Fintype (κ i) := K
  let J := (i : ι) × κ i
  let g (i : ι) (x : Cube J) := f i (fun j => x ⟨i,j⟩)
  have hg (i : ι) :
      Expansion {z : J | z.1 = i} D (g i) (p i) := by
    let e : κ i ↪ J := ⟨Sigma.mk i, by intro a b h; cases h; rfl⟩
    exact rename (he i) e (fun _ _ => rfl)
  have hprod (s : Finset ι) :
      Expansion {z : J | z.1 ∈ s} (s.card * D)
        (fun x => ∏ i ∈ s, g i x) (∏ i ∈ s, p i) := by
    induction s using Finset.induction_on with
    | empty =>
      have hc : character (∅ : Finset J) = fun _ => (1 : ℝ) := by
        funext x
        simp [character]
      simpa only [hc, Finset.prod_empty, Finset.card_empty, Nat.zero_mul, pow_zero] using
        (Expansion.atom (U := {z : J | z.1 ∈ (∅ : Finset ι)}) (d := 0)
          ∅ (by simp) (by simp))
    | @insert a s ha ih =>
      have dis : Disjoint {z : J | z.1 = a} {z : J | z.1 ∈ s} := by
        apply Set.disjoint_left.mpr
        intro z hz hzs
        exact ha ((show z.1 = a from hz) ▸ (show z.1 ∈ s from hzs))
      have sub : {z : J | z.1 = a} ∪ {z : J | z.1 ∈ s} ⊆
          {z : J | z.1 ∈ insert a s} := by
        intro z hz
        exact Finset.mem_insert.mpr hz
      have h := widen (times (hg a) ih dis) sub
        (show D + s.card * D ≤ (insert a s).card * D by
          rw [Finset.card_insert_of_notMem ha, Nat.add_mul]; omega)
      simpa only [Finset.prod_insert ha] using h
  let F (x : Cube J) := ∑ s : Finset ι, w s * ∏ i ∈ s, g i x
  refine ⟨J, inferInstance, F, ?_, ?_⟩
  · intro x
    let y : Cube ι := fun i => decide (g i x = -1)
    have hy (i : ι) : sign (y i) = g i x := by
      rcases hf i (fun j => x ⟨i,j⟩) with h | h
      · change g i x = -1 at h
        simp [y, h, sign]
      · change g i x = 1 at h
        norm_num [y, h, sign]
    simpa only [F, character, hy] using hb y
  · apply sumExp (S := Finset.univ)
      (f := fun s x => w s * ∏ i ∈ s, g i x)
      (p := fun s => C (w s) * ∏ i ∈ s, p i)
    intro s _
    by_cases h : w s = 0
    · simpa [h] using (zeroExp (Set.univ : Set J) (d*D))
    · exact .scale (w s) (widen (hprod s) (Set.subset_univ _)
        (Nat.mul_le_mul_right D (hw s h)))

private theorem subst_mix {ι : Type} [Fintype ι] [DecidableEq ι]
    (w : Finset ι → ℝ) (z : ι → Polynomial ℝ) (i : ι)
    (p q : Polynomial ℝ) (t : ℝ) :
    substPoly w (Function.update z i (C t*p + C (1-t)*q)) =
      C t * substPoly w (Function.update z i p) +
      C (1-t) * substPoly w (Function.update z i q) := by
  classical
  have away (s : Finset ι) (hs : i ∉ s) (v : Polynomial ℝ) :
      (∏ j ∈ s, Function.update z i v j) = ∏ j ∈ s, z j := by
    apply Finset.prod_congr rfl
    intro j hj
    exact Function.update_of_ne (show j ≠ i by rintro rfl; exact hs hj) _ _
  have hit (s : Finset ι) (hs : i ∈ s) (v : Polynomial ℝ) :
      (∏ j ∈ s, Function.update z i v j) = v * ∏ j ∈ s.erase i, z j := by
    calc
      _ = ∏ j ∈ insert i (s.erase i), Function.update z i v j := by
        rw [Finset.insert_erase hs]
      _ = _ := by
        rw [Finset.prod_insert (Finset.notMem_erase _ _), Function.update_self,
          away _ (Finset.notMem_erase _ _) v]
  unfold substPoly
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : i ∈ s
  · simp only [hit s hs]; ring
  · simp only [away s hs, map_sub, map_one]; ring

theorem routed_substitution {ι : Type} [Fintype ι] (w : Finset ι → ℝ)
    (d D : ℕ) (hw : ∀ s, w s ≠ 0 → s.card ≤ d)
    (hb : IsBoolean (fun x => ∑ s, w s * character s x))
    (p : ι → Polynomial ℝ) (hp : ∀ i, Curve D (p i)) :
    Curve (d*D) (substPoly w p) := by
  classical
  have aux (S : Finset ι) : ∀ z : ι → Polynomial ℝ,
      (∀ j ∈ S, Curve D (z j)) → (∀ j, j ∉ S → Pure D (z j)) →
      Curve (d*D) (substPoly w z) := by
    induction S using Finset.induction_on with
    | empty =>
      intro z _ h
      exact .pure (pureSubst w d D hw hb z (fun j => h j (by simp)))
    | @insert i S hi ih =>
      intro z hz hr
      have lift (v : Polynomial ℝ) (hv : Curve D v) :
          Curve (d*D) (substPoly w (Function.update z i v)) := by
        induction hv with
        | pure h =>
          apply ih
          · intro j hj
            have hn : j ≠ i := by rintro rfl; exact hi hj
            rw [Function.update_of_ne hn]
            exact hz j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa using h
            · rw [Function.update_of_ne hji]
              exact hr j (by simp [hji, hj])
        | mix t ht ht' _ _ ihp ihq =>
          rw [subst_mix]
          exact .mix t ht ht' ihp ihq
      have eq : Function.update z i (z i) = z := by
        funext j
        by_cases h : j = i <;> simp [h, Function.update_of_ne]
      simpa only [eq] using lift (z i) (hz i (Finset.mem_insert_self _ _))
  exact aux Finset.univ p (fun i _ => hp i) (by simp)

private theorem expansion_spec {ι : Type} [Fintype ι] {U : Set ι} {d f p}
    (h : Expansion U d f p) :
    (∀ s : Finset ι, d < s.card → fourierCoeff f s = 0) ∧
    singletonSum f = p.coeff 1 := by
  classical
  have addc (g k : Cube ι → ℝ) (s : Finset ι) :
      fourierCoeff (fun x => g x + k x) s = fourierCoeff g s + fourierCoeff k s := by
    simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, add_mul,
      Finset.sum_add_distrib, mul_add]
  induction h with
  | atom s hs hd =>
    constructor
    · intro t ht
      have hn : s ≠ t := by rintro rfl; omega
      simp [pack_coeff_ch, hn]
    · by_cases he : s.card = 1
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
        simp [singletonSum, pack_coeff_ch]
      · have hn (i : ι) : s ≠ {i} := by rintro rfl; simp at he
        simp [singletonSum, pack_coeff_ch, hn, Polynomial.coeff_X_pow, he, Ne.symm he]
  | plus _ _ ih ik =>
    constructor
    · intro t ht
      rw [addc, ih.1 t ht, ik.1 t ht, add_zero]
    · simpa only [singletonSum, addc, Finset.sum_add_distrib, Polynomial.coeff_add]
        using congrArg₂ (· + ·) ih.2 ik.2
  | scale a _ ih =>
    constructor
    · intro t ht
      rw [pack_coeff_scale, ih.1 t ht, mul_zero]
    · simpa only [singletonSum, pack_coeff_scale, ← Finset.mul_sum, Polynomial.coeff_C_mul]
        using congrArg (a * ·) ih.2

-- Extract a deterministic Boolean function attaining at least the slope of the mixture.
theorem purify_slope {d : ℕ} {p : Polynomial ℝ} (h : Curve d p) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ),
      IsBoolean f ∧ fourierDegree f ≤ d ∧ p.coeff 1 ≤ singletonSum f := by
  classical
  induction h with
  | pure h =>
    obtain ⟨ι, hι, f, hf, he⟩ := h
    letI : Fintype ι := hι
    let e := (Fintype.equivFin ι).toEmbedding
    let F (x : Cube (Fin (Fintype.card ι))) := f (fun i => x (e i))
    have he' : Expansion Set.univ d F _ := rename he e (fun _ _ => Set.mem_univ _)
    obtain ⟨hz, hs⟩ := expansion_spec he'
    refine ⟨_, F, fun x => hf _, ?_, hs.ge⟩
    apply Finset.sup_le
    intro s hm
    exact le_of_not_gt fun ht => (Finset.mem_filter.mp hm).2 (hz s ht)
  | @mix t ht ht' p q _ _ ih ik =>
    have pick (a b : ℝ) (hab : a ≤ b) : t*a + (1-t)*b ≤ b := by
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hab)]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rcases le_total (p.coeff 1) (q.coeff 1) with hpq | hqp
    · obtain ⟨n, f, hf, hd, hs⟩ := ik
      exact ⟨n, f, hf, hd, (pick _ _ hpq).trans hs⟩
    · obtain ⟨n, f, hf, hd, hs⟩ := ih
      refine ⟨n, f, hf, hd, le_trans ?_ hs⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hqp)]

theorem notP_of_curve_growth (d : ℕ) (hd : 0 < d) (a r : ℝ)
    (ha : 0 < a) (hr : Real.sqrt (d : ℝ) < r)
    (gen : ∀ k : ℕ, ∃ p : Polynomial ℝ, Curve (d^k) p ∧ a*r^k ≤ p.coeff 1) :
    ¬ P := by
  rintro ⟨M, hM⟩
  have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have hg : 1 < r / Real.sqrt (d : ℝ) := (one_lt_div hsd).mpr hr
  obtain ⟨k,hk⟩ : ∃ k : ℕ, max M 0 / a < (r / Real.sqrt (d : ℝ))^k := by
    first
    | exact pow_unbounded_of_one_lt _ hg
    | exact exists_pow_gt_of_one_lt _ hg
    | exact?
  obtain ⟨p,hp,hgain⟩ := gen k
  obtain ⟨n,f,hf,hdeg,hs⟩ := purify_slope hp
  have hbound : singletonSum f ≤ max M 0 * (Real.sqrt (d : ℝ))^k := by
    calc
      _ ≤ M * Real.sqrt (fourierDegree f) := hM n f hf
      _ ≤ max M 0 * Real.sqrt (fourierDegree f) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max M 0 * Real.sqrt ((d^k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hdeg)) (le_max_right _ _)
      _ = _ := by rw [Nat.cast_pow, Real.sqrt_pow]
  rw [div_pow] at hk
  have hlt := (div_lt_div_iff₀ ha (pow_pos hsd k)).mp hk
  linarith only [hgain, hs, hbound, hlt]

end RoutedGate
```
