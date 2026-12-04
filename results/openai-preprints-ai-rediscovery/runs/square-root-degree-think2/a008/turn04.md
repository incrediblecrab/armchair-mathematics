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
        simp [singletonSum, pack_coeff_ch, hn, Polynomial.coeff_X_pow, Ne.symm he]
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
  obtain ⟨k,hk⟩ : ∃ k : ℕ, max M 0 / a < (r / Real.sqrt (d : ℝ))^k :=
    pow_unbounded_of_one_lt _ hg
  obtain ⟨p,hp,hgain⟩ := gen k
  obtain ⟨n,f,hf,hdeg,hs⟩ := purify_slope hp
  have hpow (j : ℕ) : Real.sqrt ((d : ℝ)^j) = (Real.sqrt (d : ℝ))^j := by
    induction j with
    | zero => simp
    | succ j ih => simp only [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg d) j), ih]
  have hbound : singletonSum f ≤ max M 0 * (Real.sqrt (d : ℝ))^k := by
    calc
      _ ≤ M * Real.sqrt (fourierDegree f) := hM n f hf
      _ ≤ max M 0 * Real.sqrt (fourierDegree f) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
      _ ≤ max M 0 * Real.sqrt ((d^k : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hdeg)) (le_max_right _ _)
      _ = _ := by rw [Nat.cast_pow, hpow]
  rw [div_pow] at hk
  have hlt := (div_lt_div_iff₀ ha (pow_pos hsd k)).mp hk
  linarith only [hgain, hs, hbound, hlt]

private def Jet (t : ℝ) (p q : Polynomial ℝ) : Prop :=
  p.coeff 0 = q.coeff 0 ∧ p.coeff 1 = t * q.coeff 1

private theorem jet_const (t c : ℝ) : Jet t (C c) (C c) := by
  simp [Jet]

private theorem jet_add {t : ℝ} {a b c d : Polynomial ℝ}
    (h : Jet t a b) (k : Jet t c d) : Jet t (a+c) (b+d) := by
  constructor
  · simp only [Polynomial.coeff_add, h.1, k.1]
  · simp only [Polynomial.coeff_add, h.2, k.2, mul_add]

private theorem jet_mul {t : ℝ} {a b c d : Polynomial ℝ}
    (h : Jet t a b) (k : Jet t c d) : Jet t (a*c) (b*d) := by
  have m0 (p q : Polynomial ℝ) : (p*q).coeff 0 = p.coeff 0*q.coeff 0 := by
    calc
      _ = ∑ j ∈ ({(0,0)} : Finset (ℕ × ℕ)), p.coeff j.1 * q.coeff j.2 := by
        rw [Polynomial.coeff_mul] <;> exact Finset.sum_congr (by decide) (fun _ _ => rfl)
      _ = _ := by simp
  have m1 (p q : Polynomial ℝ) :
      (p*q).coeff 1 = p.coeff 0*q.coeff 1 + p.coeff 1*q.coeff 0 := by
    calc
      _ = ∑ j ∈ ({(0,1),(1,0)} : Finset (ℕ × ℕ)), p.coeff j.1 * q.coeff j.2 := by
        rw [Polynomial.coeff_mul] <;> exact Finset.sum_congr (by decide) (fun _ _ => rfl)
      _ = _ := by simp
  constructor
  · rw [m0, m0, h.1, k.1]
  · rw [m1, m1, h.1, h.2, k.1, k.2]; ring

private theorem jet_subst {ι : Type} [Fintype ι] (w : Finset ι → ℝ)
    {t : ℝ} {p q : ι → Polynomial ℝ} (h : ∀ i, Jet t (p i) (q i)) :
    Jet t (substPoly w p) (substPoly w q) := by
  classical
  have prod (s : Finset ι) : Jet t (∏ i ∈ s, p i) (∏ i ∈ s, q i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty, map_one] using jet_const t 1
    | @insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using jet_mul (h i) ih
  have sums (U : Finset (Finset ι)) :
      Jet t (∑ s ∈ U, C (w s) * ∏ i ∈ s, p i)
        (∑ s ∈ U, C (w s) * ∏ i ∈ s, q i) := by
    induction U using Finset.induction_on with
    | empty => simp [Jet]
    | @insert s U hs ih =>
      simpa only [Finset.sum_insert hs] using jet_add (jet_mul (jet_const t (w s)) (prod s)) ih
  exact sums Finset.univ

noncomputable def aff (b v : ℝ) : Polynomial ℝ := C b + C v * X

inductive Profile {τ : Type} (d : ℕ) (b v : τ → ℝ) : ℝ → ℝ → Prop where
  | gate {ι : Type} [Fintype ι] (w : Finset ι → ℝ)
      (hw : ∀ s, w s ≠ 0 → s.card ≤ d)
      (hb : IsBoolean (fun x => ∑ s, w s * character s x))
      (src : ι → τ) (rev : ι → Bool) :
      Profile d b v
        ((substPoly w (fun i => aff (b (src i)) (sign (rev i) * v (src i)))).coeff 0)
        ((substPoly w (fun i => aff (b (src i)) (sign (rev i) * v (src i)))).coeff 1)
  | mix (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) {u z g h} :
      Profile d b v u g → Profile d b v z h →
      Profile d b v (a*u + (1-a)*z) (a*g + (1-a)*h)

private theorem runProfile {τ : Type} {d D : ℕ} {b v : τ → ℝ} {m g : ℝ}
    (h : Profile d b v m g) (t : ℝ)
    (supply : ∀ i e, ∃ p : Polynomial ℝ, Curve D p ∧
      p.coeff 0 = b i ∧ p.coeff 1 = t * (sign e * v i)) :
    ∃ p : Polynomial ℝ, Curve (d*D) p ∧ p.coeff 0 = m ∧ p.coeff 1 = t*g := by
  classical
  induction h with
  | gate w hw hb src rev =>
    choose p hp h0 h1 using fun i => supply (src i) (rev i)
    have hj (i) : Jet t (p i) (aff (b (src i)) (sign (rev i) * v (src i))) := by
      constructor
      · simpa [aff, Polynomial.coeff_C_mul] using h0 i
      · simpa [aff, Polynomial.coeff_C_mul] using h1 i
    exact ⟨_, routed_substitution w d D hw hb p hp, jet_subst w hj⟩
  | mix a ha ha' _ _ ih ik =>
    obtain ⟨p,hp,p0,p1⟩ := ih
    obtain ⟨q,hq,q0,q1⟩ := ik
    refine ⟨_, Curve.mix a ha ha' hp hq, ?_, ?_⟩
    · simp [p0,q0]
    · simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,p1,q1]; ring

private theorem signedConst (e : Bool) : Curve 1 (C (sign e)) := by
  have he := Expansion.scale (sign e)
    (Expansion.atom (U := (Set.univ : Set Unit)) (d := 1) ∅ (by simp) (by simp))
  apply Curve.pure
  refine ⟨Unit, inferInstance, fun x => sign e * character (∅ : Finset Unit) x, ?_, ?_⟩
  · intro x
    cases e <;> norm_num [character,sign]
  · simpa only [Finset.card_empty,pow_zero,mul_one] using he

private theorem signedVar (e : Bool) : Curve 1 (C (sign e)*X) := by
  have he := Expansion.scale (sign e)
    (Expansion.atom (U := (Set.univ : Set Unit)) (d := 1) {()} (by simp) (by simp))
  apply Curve.pure
  refine ⟨Unit, inferInstance, fun x => sign e * character {()} x, ?_, ?_⟩
  · intro x
    cases e <;> cases h : x () <;> norm_num [character,sign,h]
  · simpa only [Finset.card_singleton,pow_one] using he

private theorem affineSeed (b l : ℝ) (h : |b| + |l| < 1) :
    ∃ p : Polynomial ℝ, Curve 1 p ∧ p.coeff 0 = b ∧ p.coeff 1 = l := by
  have hp : 0 < 1 - |l| := by linarith [abs_nonneg b]
  let c := b / (1 - |l|)
  have hc : |c| ≤ 1 := by
    dsimp [c]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  let u := (1+c)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith [(abs_le.mp hc).1]
  have hu' : u ≤ 1 := by dsimp [u]; linarith [(abs_le.mp hc).2]
  let q : Polynomial ℝ := C u*C (sign false) + C (1-u)*C (sign true)
  have hq : Curve 1 q := .mix u hu hu' (signedConst false) (signedConst true)
  have q0 : q.coeff 0 = c := by simp [q,u,sign] <;> ring
  have q1 : q.coeff 1 = 0 := by
    simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C] <;> norm_num
  let e := decide (l < 0)
  have he : |l| * sign e = l := by
    by_cases hl : l < 0
    · simp [e,hl,sign,abs_of_neg hl]
    · simp [e,hl,sign,abs_of_nonneg (le_of_not_gt hl)]
  refine ⟨_, Curve.mix |l| (abs_nonneg _) (by linarith) (signedVar e) hq, ?_, ?_⟩
  · simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_zero,
      mul_zero,zero_add,q0]
    dsimp [c]
    field_simp [hp.ne']
  · simp only [Polynomial.coeff_add,Polynomial.coeff_C_mul,q1,mul_zero,add_zero]
    simpa using he

theorem notP_of_stationary_routes {τ : Type} (root : τ) (d : ℕ) (hd : 0 < d)
    (b v : τ → ℝ) (hv : ∀ i, 0 < v i) (hseed : ∀ i, |b i| + v i < 1)
    (r : ℝ) (hr : Real.sqrt (d : ℝ) < r)
    (routes : ∀ i, ∃ H, Profile d b v (b i) H ∧ r * v i ≤ H) :
    ¬ P := by
  have hr0 : 0 < r := (Real.sqrt_nonneg _).trans_lt hr
  have build (k : ℕ) : ∀ i (t : ℝ), |t| ≤ r^k →
      ∃ p : Polynomial ℝ, Curve (d^k) p ∧ p.coeff 0 = b i ∧ p.coeff 1 = t * v i := by
    induction k with
    | zero =>
      intro i t ht
      simp only [pow_zero] at ht ⊢
      apply affineSeed
      rw [abs_mul, abs_of_pos (hv i)]
      have hm := mul_le_mul_of_nonneg_right ht (hv i).le
      linarith [hseed i]
    | succ k ih =>
      intro i t ht
      obtain ⟨H,hprof,hdom⟩ := routes i
      have hH : 0 < H := (mul_pos hr0 (hv i)).trans_le hdom
      let u := t * v i / H
      have hu : |u| ≤ r^k := by
        dsimp [u]
        rw [abs_div, abs_of_pos hH, abs_mul, abs_of_pos (hv i), div_le_iff₀ hH]
        calc
          _ ≤ r^(k+1) * v i := mul_le_mul_of_nonneg_right ht (hv i).le
          _ = r^k * (r*v i) := by rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdom (pow_nonneg hr0.le k)
      have supply (j : τ) (e : Bool) :
          ∃ p : Polynomial ℝ, Curve (d^k) p ∧ p.coeff 0 = b j ∧
            p.coeff 1 = u * (sign e * v j) := by
        have he : |u * sign e| ≤ r^k := by cases e <;> simpa [sign] using hu
        simpa only [mul_assoc] using ih j (u * sign e) he
      obtain ⟨p,hp,h0,h1⟩ := runProfile hprof u supply
      refine ⟨p, ?_, h0, ?_⟩
      · simpa only [pow_succ, Nat.mul_comm d (d^k)] using hp
      · rw [h1]
        exact div_mul_cancel₀ _ hH.ne'
  apply notP_of_curve_growth d hd (v root) r (hv root) hr
  intro k
  obtain ⟨p,hp,_,h1⟩ := build k root (r^k) (by rw [abs_of_nonneg (pow_nonneg hr0.le k)])
  exact ⟨p,hp,by rw [h1,mul_comm]⟩

private theorem mirrorProfile {τ : Type} {d : ℕ} {b v : τ → ℝ} {m g : ℝ}
    (h : Profile d b v m g) : Profile d b v (-m) g := by
  classical
  induction h with
  | @gate ι I w hw hb src rev =>
    let x (i : ι) := aff (b (src i)) (sign (rev i) * v (src i))
    let y (i : ι) := aff (b (src i)) (sign (!(rev i)) * v (src i))
    have hj : Jet (-1) (substPoly w y) (substPoly w x) := by
      apply jet_subst
      intro i
      have hn : sign (!(rev i)) = -sign (rev i) := by cases rev i <;> norm_num [sign]
      constructor <;> simp [x,y,aff,hn,Polynomial.coeff_C_mul] <;> ring
    have hb' : IsBoolean (fun z => ∑ s, (-w s)*character s z) := by
      intro z
      simp only [neg_mul, Finset.sum_neg_distrib]
      rcases hb z with h | h <;> rw [h] <;> norm_num
    have hh : Profile d b v ((substPoly (fun s => -w s) y).coeff 0)
        ((substPoly (fun s => -w s) y).coeff 1) :=
      .gate (fun s => -w s) (fun s hn => hw s (by simpa using hn))
        hb' src (fun i => !(rev i))
    have hn : substPoly (fun s => -w s) y = -(substPoly w y) := by
      simp only [substPoly, map_neg, neg_mul, Finset.sum_neg_distrib]
    change Profile d b v (-((substPoly w x).coeff 0)) ((substPoly w x).coeff 1)
    simpa only [hn, Polynomial.coeff_neg, hj.1, hj.2, neg_one_mul, neg_neg] using hh
  | mix a ha ha' _ _ ih ik =>
    have negmix (u z : ℝ) : a*(-u)+(1-a)*(-z) = -(a*u+(1-a)*z) := by ring
    simpa only [negmix] using Profile.mix a ha ha' ih ik

private theorem betweenMeans {τ : Type} {d : ℕ} {b v : τ → ℝ} {u z m g : ℝ}
    (hu : Profile d b v u g) (hz : Profile d b v z g) (h₁ : u ≤ m) (h₂ : m ≤ z) :
    Profile d b v m g := by
  by_cases h : u = z
  · have hm : m = u := by linarith
    simpa only [hm] using hu
  have hp : 0 < z-u := sub_pos.mpr (lt_of_le_of_ne (h₁.trans h₂) h)
  let t := (z-m)/(z-u)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr h₂) hp.le
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have he : t*u+(1-t)*z = m := by
    dsimp [t]
    field_simp [hp.ne'] <;> ring
  simpa only [he, show t*g+(1-t)*g = g by ring] using Profile.mix t ht ht' hu hz

-- Reflecting both the output and all slope directions negates the mean but not
-- the gain. Thus overshooting the target magnitude costs no gain or degree.
theorem trim_profile_mean {τ : Type} {d : ℕ} {b v : τ → ℝ} {m g z : ℝ}
    (h : Profile d b v m g) (hz : |z| ≤ |m|) : Profile d b v z g := by
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm] at hz
    exact betweenMeans (mirrorProfile h) h (abs_le.mp hz).1 (abs_le.mp hz).2
  · rw [abs_of_nonpos hm] at hz
    obtain ⟨hl,hu⟩ := abs_le.mp hz
    exact betweenMeans h (mirrorProfile h) (by linarith) hu

-- For a single gate, equality of input and output biases is unnecessary.
theorem notP_of_overshooting_gate {ι : Type} [Fintype ι] (d : ℕ) (hd : 0 < d)
    (w : Finset ι → ℝ) (hw : ∀ s, w s ≠ 0 → s.card ≤ d)
    (hb : IsBoolean (fun x => ∑ s, w s * character s x))
    (b : ℝ) (hinterior : |b| < 1) (rev : ι → Bool)
    (hm : |b| ≤ |(substPoly w (fun i => aff b (sign (rev i)))).coeff 0|)
    (hg : Real.sqrt (d : ℝ) < (substPoly w (fun i => aff b (sign (rev i)))).coeff 1) :
    ¬ P := by
  let L := substPoly w (fun i => aff b (sign (rev i)))
  let c := (1-|b|)/2
  have hc : 0 < c := by dsimp [c]; linarith
  apply notP_of_stationary_routes () d hd (fun _ => b) (fun _ => c) (fun _ => hc)
    (fun _ => by dsimp [c]; linarith) (L.coeff 1) hg
  intro _
  let K := substPoly w (fun i => aff b (sign (rev i) * c))
  have H : Profile d (fun _ : Unit => b) (fun _ => c) (K.coeff 0) (K.coeff 1) :=
    .gate w hw hb (fun _ => ()) rev
  have hj : Jet c K L := by
    apply jet_subst
    intro i
    constructor <;> simp [aff,Polynomial.coeff_C_mul] <;> ring
  refine ⟨K.coeff 1, trim_profile_mean H ?_, ?_⟩
  · rw [hj.1]
    exact hm
  · rw [hj.2, mul_comm]

end RoutedGate
```
