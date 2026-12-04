```lean
open scoped BigOperators

private theorem marked_real_factorization (n : ℕ) :
    ∀ p : Polynomial ℂ, p.natDegree = n →
      (∀ t : ℂ, p.eval t = 0 → t.im = 0) →
      ∃ k : ℂ, ∃ r : Fin n → ℝ, ∀ t : ℂ,
        p.eval t = k * ∏ i, (t - (r i : ℂ)) := by
  induction n with
  | zero =>
    intro p hd _
    refine ⟨p.coeff 0, fun _ => 0, fun t => ?_⟩
    calc
      p.eval t = (Polynomial.C (p.coeff 0)).eval t :=
        congrArg (fun q : Polynomial ℂ => q.eval t)
          (Polynomial.eq_C_of_natDegree_eq_zero hd)
      _ = _ := by simp
  | succ n ih =>
    intro p hd hr
    have hn : p.natDegree ≠ 0 := by omega
    have hp : p ≠ 0 := by rintro rfl; simp at hn
    obtain ⟨w, hw⟩ : ∃ w : ℂ, p.IsRoot w := by
      first
      | apply IsAlgClosed.exists_root
        first
        | exact Nat.pos_of_ne_zero hn
        | simpa [Polynomial.degree_eq_natDegree hp, hd]
        | omega
      | have hc : p.roots.card = p.natDegree := by
          first
          | exact (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
          | exact (IsAlgClosed.splits p).card_roots
          | exact?
        obtain ⟨w, hw⟩ := Multiset.card_pos_iff_exists_mem.mp
          (show 0 < p.roots.card by omega)
        exact ⟨w, (Polynomial.mem_roots hp).mp hw⟩
    have hwR : (w.re : ℂ) = w := by
      apply Complex.ext <;> simp [hr w hw]
    obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hw
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hp (by simpa using hq)
    have hdq : q.natDegree = n := by
      rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hq0,
        Polynomial.natDegree_X_sub_C] at hd
      omega
    obtain ⟨k, r, hk⟩ := ih q hdq (fun t ht => hr t (by simp [hq, ht]))
    refine ⟨k, Fin.cons w.re r, fun t => ?_⟩
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, hk, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, hwR]
    ring

private noncomputable def markedScale (p : Polynomial ℝ) (u : ℂ) (s : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (p.natDegree + 1),
    (p.coeff i : ℂ) * u ^ i * (s : ℂ) ^ (p.natDegree - i)

private theorem markedScale_zero (p : Polynomial ℝ) (u : ℂ) :
    markedScale p u 0 = (p.leadingCoeff : ℂ) * u ^ p.natDegree := by
  unfold markedScale
  rw [Finset.sum_eq_single p.natDegree]
  · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_natDegree]
  · intro j hj hjn
    have h := Finset.mem_range.mp hj
    have h' : p.natDegree - j ≠ 0 := by omega
    simp [h']
  · simp

private theorem markedScale_pos (p : Polynomial ℝ) (u : ℂ) {s : ℝ} (hs : 0 < s) :
    markedScale p u s = (s : ℂ) ^ p.natDegree * Polynomial.aeval (u / (s : ℂ)) p := by
  have he (v : ℂ) : Polynomial.aeval v p =
      ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℂ) * v ^ i := by
    conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
    simp
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [markedScale, he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hp : (s : ℂ) ^ p.natDegree =
      (s : ℂ) ^ i * (s : ℂ) ^ (p.natDegree - i) := by
    rw [← pow_add, show i + (p.natDegree - i) = p.natDegree by omega]
  rw [hp, div_pow]
  field_simp [hsc]

private theorem marked_ratio_from_real_pencil (a b : Polynomial ℝ)
    (hd : b.natDegree = a.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff)
    (hr : ∀ (s : ℝ) (v : ℂ),
      Polynomial.aeval v b + (s : ℂ) * Polynomial.aeval v a = 0 → v.im = 0)
    (u : ℂ) (hu : 0 < u.im) :
    Polynomial.aeval u a ≠ 0 ∧
      0 < (Polynomial.aeval u b / Polynomial.aeval u a).im := by
  classical
  let A := fun t : ℂ => Polynomial.aeval t a
  let B := fun t : ℂ => Polynomial.aeval t b
  have ha : a.leadingCoeff ≠ 0 := by
    intro h
    simp [h] at hp
  have hf (s : ℝ) : ∃ k : ℂ, ∃ r : Fin b.natDegree → ℝ, ∀ t : ℂ,
      B t + (s : ℂ) * A t = k * ∏ i, (t - (r i : ℂ)) := by
    let q := (b + Polynomial.C s * a).map (algebraMap ℝ ℂ)
    have he (t : ℂ) : q.eval t = B t + (s : ℂ) * A t := by
      change ((b + Polynomial.C s * a).map (algebraMap ℝ ℂ)).eval t = _
      rw [Polynomial.eval_map]
      change Polynomial.aeval t (b + Polynomial.C s * a) = _
      simp [A, B]
    have hc : (Polynomial.C s * a).natDegree ≤ a.natDegree := by
      have h : (Polynomial.C s * a).natDegree ≤
          (Polynomial.C s).natDegree + a.natDegree := Polynomial.natDegree_mul_le
      simpa using h
    have hq : q.natDegree = b.natDegree := by
      calc
        q.natDegree = (b + Polynomial.C s * a).natDegree := by
          dsimp only [q]
          apply Polynomial.natDegree_map_eq_of_injective
          exact (algebraMap ℝ ℂ).injective
        _ = _ := Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega)
    obtain ⟨k, r, hk⟩ := marked_real_factorization b.natDegree q hq
      (fun t ht => hr s t ((he t).symm.trans ht))
    exact ⟨k, r, fun t => (he t).symm.trans (hk t)⟩
  have hav : ∃ v : ℂ, A v ≠ 0 := by
    by_contra! h
    have he : a.map (algebraMap ℝ ℂ) = 0 := by
      apply Polynomial.funext
      intro t
      simpa [A, Polynomial.aeval_def, Polynomial.eval_map] using h t
    have haz : a = 0 := by
      ext i
      have hh := congrArg (fun q : Polynomial ℂ => q.coeff i) he
      simpa [Polynomial.coeff_map] using hh
    exact ha (by simp [haz])
  have hA (v : ℂ) (hv : 0 < v.im) : A v ≠ 0 :=
    glue_marked_slope_nonzero A B hf hav hv
  have hIm (v : ℂ) (hv : 0 < v.im) : (B v / A v).im ≠ 0 := by
    intro hz
    have he : ((B v / A v).re : ℂ) = B v / A v := by
      apply Complex.ext <;> simp [hz]
    apply hv.ne'
    apply hr (-(B v / A v).re) v
    change B v + ((-(B v / A v).re : ℝ) : ℂ) * A v = 0
    rw [Complex.ofReal_neg, he, neg_mul, div_mul_cancel₀ _ (hA v hv), add_neg_cancel]
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have haC : (a.leadingCoeff : ℂ) ≠ 0 := by exact_mod_cast ha
  have hdiv (s : ℝ) (hs : 0 < s) : 0 < (u / (s : ℂ)).im := by
    simpa only [Complex.div_ofReal_im] using div_pos hu hs
  let F : ℝ → ℝ := fun s => (markedScale b u s / markedScale a u s).im
  have hF0 : 0 < F 0 := by
    have he : markedScale b u 0 / markedScale a u 0 =
        ((b.leadingCoeff / a.leadingCoeff : ℝ) : ℂ) * u := by
      rw [markedScale_zero, markedScale_zero, hd, pow_succ]
      push_cast
      field_simp [haC, hu0]
    change 0 < (markedScale b u 0 / markedScale a u 0).im
    rw [he]
    simpa [Complex.mul_im] using mul_pos hp hu
  have hFs (s : ℝ) (hs : 0 < s) :
      F s = s * (B (u / (s : ℂ)) / A (u / (s : ℂ))).im := by
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hAv := hA _ (hdiv s hs)
    have he : markedScale b u s / markedScale a u s =
        (s : ℂ) * (B (u / (s : ℂ)) / A (u / (s : ℂ))) := by
      rw [markedScale_pos b u hs, markedScale_pos a u hs, hd, pow_succ]
      change ((s : ℂ) ^ a.natDegree * s * B _) / ((s : ℂ) ^ a.natDegree * A _) = _
      field_simp [hsC, hAv]
    change (markedScale b u s / markedScale a u s).im = _
    rw [he]
    simp [Complex.mul_im]
  have hscale (p : Polynomial ℝ) : Continuous (markedScale p u) := by
    unfold markedScale
    fun_prop
  have hcont : ContinuousOn F (Set.Icc 0 1) := by
    apply Complex.continuous_im.comp_continuousOn
    apply (hscale b).continuousOn.div (hscale a).continuousOn
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst s
      rw [markedScale_zero]
      exact mul_ne_zero haC (pow_ne_zero _ hu0)
    · rw [markedScale_pos a u h]
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast h.ne')) (hA _ (hdiv s h))
  have hF1 : 0 < F 1 := by
    by_contra! hle
    obtain ⟨s, hs, hzero⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hcont
      (show (0 : ℝ) ∈ Set.Icc (F 1) (F 0) from ⟨hle, hF0.le⟩)
    rcases hs.1.eq_or_lt with h | h
    · subst s
      exact hF0.ne' hzero
    · rw [hFs s h] at hzero
      exact (mul_ne_zero h.ne' (hIm _ (hdiv s h))) hzero
  rw [hFs 1 zero_lt_one] at hF1
  exact ⟨hA u hu, by simpa [A, B] using hF1⟩

theorem markedGlue_upper_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z u : ℂ) (hz : 0 ≤ z.im) (hu : 0 < u.im) :
    z * Polynomial.aeval u a * Polynomial.aeval u c +
      Polynomial.aeval u b * Polynomial.aeval u c +
      Polynomial.aeval u a * Polynomial.aeval u d ≠ 0 := by
  obtain ⟨hA, hBA⟩ := marked_ratio_from_real_pencil a b hab hp
    (fun s v h => hF s v (by simpa using h)) u hu
  obtain ⟨hC, hDC⟩ := marked_ratio_from_real_pencil c d hcd hq
    (fun s v h => hG s v (by simpa using h)) u hu
  have hn : z + Polynomial.aeval u b / Polynomial.aeval u a +
      Polynomial.aeval u d / Polynomial.aeval u c ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp only [Complex.add_im, Complex.zero_im] at hi
    linarith
  intro h
  apply hn
  field_simp [hA, hC]
  linear_combination h

private theorem marked_real_roots_of_upper (p : Polynomial ℝ)
    (hn : ∀ u : ℂ, 0 < u.im → Polynomial.aeval u p ≠ 0) :
    ∀ u : ℂ, Polynomial.aeval u p = 0 → u.im = 0 := by
  intro u hu
  rcases lt_trichotomy 0 u.im with h | h | h
  · exact (hn u h hu).elim
  · exact h.symm
  · have he (q : Polynomial ℝ) : Polynomial.aeval ((starRingEnd ℂ) u) q =
        (starRingEnd ℂ) (Polynomial.aeval u q) := by
      induction q using Polynomial.induction_on' with
      | add f g hf hg => simp only [map_add, hf, hg]
      | monomial n r =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp
    have hpos : 0 < ((starRingEnd ℂ) u).im := by
      change 0 < -u.im
      exact neg_pos.mpr h
    exact (hn _ hpos (by rw [he, hu, map_zero])).elim

theorem markedGlue_real_roots_from_real_pencils (a b c d : Polynomial ℝ)
    (hab : b.natDegree = a.natDegree + 1) (hcd : d.natDegree = c.natDegree + 1)
    (hp : 0 < b.leadingCoeff / a.leadingCoeff) (hq : 0 < d.leadingCoeff / c.leadingCoeff)
    (hF : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (b + Polynomial.C s * a) = 0 → v.im = 0)
    (hG : ∀ (s : ℝ) (v : ℂ), Polynomial.aeval v (d + Polynomial.C s * c) = 0 → v.im = 0)
    (z k : ℝ) (hk : 0 ≤ k) :
    ∀ u : ℂ, Polynomial.aeval u
      ((Polynomial.C z + Polynomial.C k * Polynomial.X) * a * c + b * c + a * d) = 0 →
      u.im = 0 := by
  apply marked_real_roots_of_upper
  intro u hu
  have hz : 0 ≤ ((z : ℂ) + (k : ℂ) * u).im := by
    simpa [Complex.mul_im] using mul_nonneg hk hu.le
  simpa using markedGlue_upper_from_real_pencils a b c d hab hcd hp hq hF hG
    ((z : ℂ) + (k : ℂ) * u) u hz hu

private structure MarkJet (n : ℕ) (f g : Polynomial ℝ) (r : ℝ) : Prop where
  bound : f.natDegree ≤ n
  top : f.coeff n = r
  axis : g = Polynomial.C r * Polynomial.X ^ n

private theorem markJet_const (r : ℝ) :
    MarkJet 0 (Polynomial.C r) (Polynomial.C r) r := by
  constructor <;> simp

private theorem markJet_mul {n m : ℕ} {f g h k : Polynomial ℝ} {a b : ℝ}
    (hf : MarkJet n f g a) (hh : MarkJet m h k b) :
    MarkJet (n + m) (f * h) (g * k) (a * b) := by
  have hdeg : (f * h).natDegree ≤ f.natDegree + h.natDegree :=
    Polynomial.natDegree_mul_le
  refine ⟨hdeg.trans (Nat.add_le_add hf.bound hh.bound), ?_, ?_⟩
  · rw [← hf.top, ← hh.top]
    exact Polynomial.coeff_mul_add_eq_of_natDegree_le hf.bound hh.bound
  · rw [hf.axis, hh.axis, map_mul, pow_add]
    ring

private theorem markJet_prod {α : Type} (S : Finset α) (n : α → ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet (n i) (f i) (g i) (r i)) :
    MarkJet (∑ i ∈ S, n i) (∏ i ∈ S, f i) (∏ i ∈ S, g i) (∏ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using markJet_const 1
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, Finset.prod_insert hi]
    exact markJet_mul (H i (Finset.mem_insert_self ..))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

private theorem markJet_sum {α : Type} (S : Finset α) (n : ℕ)
    (f g : α → Polynomial ℝ) (r : α → ℝ) (H : ∀ i ∈ S, MarkJet n (f i) (g i) (r i)) :
    MarkJet n (∑ i ∈ S, f i) (∑ i ∈ S, g i) (∑ i ∈ S, r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => constructor <;> simp
  | insert i S hi ih =>
    have h₁ := H i (Finset.mem_insert_self ..)
    have h₂ := ih fun j hj => H j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le h₁.bound h₂.bound),
      by rw [Polynomial.coeff_add, h₁.top, h₂.top],
      by rw [h₁.axis, h₂.axis, map_add, add_mul]⟩

private theorem markJet_var (a b : ℝ) (n : ℕ) :
    MarkJet n ((Polynomial.C a * Polynomial.X - Polynomial.C b) ^ n)
      ((Polynomial.C a * Polynomial.X) ^ n) (a ^ n) := by
  have hv : MarkJet 1 (Polynomial.C a * Polynomial.X - Polynomial.C b)
      (Polynomial.C a * Polynomial.X) a := by
    refine ⟨?_, ?_, by simp⟩
    · apply (Polynomial.natDegree_sub_le ..).trans
      apply max_le
      · exact Polynomial.natDegree_mul_le.trans (by simp)
      · simp
    · simp
  induction n with
  | zero => simpa using markJet_const 1
  | succ n ih => simpa only [pow_succ] using markJet_mul ih hv

set_option maxHeartbeats 2000000 in
private theorem marked_line_jet {ι : Type} {p : MvPolynomial ι ℝ} {n : ℕ}
    (hp : p.IsHomogeneous n) (e x : ι → ℝ) :
    MarkJet n (linePolynomial p e x) (linePolynomial p e 0) (MvPolynomial.eval e p) := by
  classical
  let c : (ι →₀ ℕ) → ℝ := by
    first
    | exact fun m => p.coeff m
    | exact fun m => p m
    | exact fun m => p.toFinsupp m
  let S : Finset (ι →₀ ℕ) := by
    first | exact p.support | exact p.coeff.support | exact p.toFinsupp.support
  let T (m : ι →₀ ℕ) := MvPolynomial.monomial m (c m)
  let L (y : ι → ℝ) := MvPolynomial.eval₂Hom Polynomial.C
    (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  have hs : ∑ m ∈ S, T m = p := by
    dsimp only [S, T, c]
    first
    | exact (MvPolynomial.as_sum p).symm
    | exact p.as_sum.symm
    | exact p.support_sum_monomial_coeff
    | exact MvPolynomial.sum_monomial_eq p
    | exact Finsupp.sum_single p
    | exact AddMonoidAlgebra.sum_single p
    | exact?
    | symm; exact?
  change MarkJet n (L x p) (L 0 p) (MvPolynomial.eval e p)
  rw [← hs]
  simp only [map_sum]
  apply markJet_sum
  intro m hm
  have hc : c m ≠ 0 := by
    first
    | exact MvPolynomial.mem_support_iff.mp hm
    | exact Finsupp.mem_support_iff.mp hm
    | exact AddMonoidAlgebra.mem_support_iff.mp hm
    | simpa [S, c] using hm
  have hm' : ∑ i ∈ m.support, m i = n := by
    first
    | have hh := @hp m hm
    | have hh := @hp m hc
    | have hh := hp m hm
    | have hh := hp m hc
    | have hh := hp hm
    | have hh := hp hc
    first
    | exact hh
    | simpa [Finsupp.sum] using hh
    | simpa [Finsupp.degree_apply, Finsupp.sum] using hh
    | simpa [Finsupp.weight_apply, Finsupp.sum] using hh
    | simpa [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum] using hh
    | simpa [Finsupp.weight, Finsupp.linearCombination, Finsupp.sum] using hh
    | change m.sum (fun _ j => j • (1 : ℕ)) = n at hh
      simpa [Finsupp.sum] using hh
  have hprod := markJet_prod m.support (fun i => m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i)) ^ m i)
    (fun i => (Polynomial.C (e i) * Polynomial.X) ^ m i) (fun i => (e i) ^ m i)
    (fun i _ => markJet_var (e i) (x i) (m i))
  have ht := markJet_mul (markJet_const (c m)) hprod
  rw [zero_add, hm'] at ht
  change MarkJet n
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (x i))
      (MvPolynomial.monomial m (c m)))
    (MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (e i) * Polynomial.X - Polynomial.C (0 : ℝ))
      (MvPolynomial.monomial m (c m)))
    (MvPolynomial.eval e (MvPolynomial.monomial m (c m)))
  first
  | simpa [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, Finsupp.prod] using ht
  | simpa [Finsupp.prod] using ht
  | simpa [MvPolynomial.eval, MvPolynomial.eval₂_monomial, Finsupp.prod] using ht

noncomputable def markedAffine {ι : Type} (b a : MvPolynomial ι ℝ) :
    MvPolynomial (Option ι) ℝ :=
  MvPolynomial.rename some b + MvPolynomial.X none * MvPolynomial.rename some a

def markedPoint {ι : Type} (x : ι → ℝ) (s : ℝ) : Option ι → ℝ
  | none => s
  | some i => x i

theorem markedAffine_line {ι : Type} (b a : MvPolynomial ι ℝ) (e x : ι → ℝ) (s : ℝ) :
    linePolynomial (markedAffine b a) (pairSection e) (markedPoint x s) =
      linePolynomial b e x - Polynomial.C s * linePolynomial a e x := by
  let L := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι =>
      Polynomial.C (pairSection e i) * Polynomial.X - Polynomial.C (markedPoint x s i))
  have h : L (MvPolynomial.X none) = -Polynomial.C s := by
    simp [L, pairSection, markedPoint]
  change L (_ + _ * _) = _
  rw [map_add, map_mul, h]
  change linePolynomial (MvPolynomial.rename some b) _ _ +
    -Polynomial.C s * linePolynomial (MvPolynomial.rename some a) _ _ = _
  rw [linePolynomial_rename, linePolynomial_rename]
  change linePolynomial b e x + -Polynomial.C s * linePolynomial a e x = _
  ring

theorem markedAffine_oriented_line_data {ι : Type} (b a : MvPolynomial ι ℝ)
    (e : ι → ℝ) (n : ℕ) (hb : b.IsHomogeneous (n + 1)) (ha : a.IsHomogeneous n)
    (hh : IsHyperbolic (markedAffine b a) (pairSection e))
    (hplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine b a) (pairSection e)) :
    ∀ x : ι → ℝ,
      (linePolynomial b e x).natDegree = (linePolynomial a e x).natDegree + 1 ∧
      0 < (linePolynomial b e x).leadingCoeff / (linePolynomial a e x).leadingCoeff ∧
      ∀ (s : ℝ) (u : ℂ), Polynomial.aeval u
        (linePolynomial b e x + Polynomial.C s * linePolynomial a e x) = 0 → u.im = 0 := by
  let B := MvPolynomial.eval e b
  let A := MvPolynomial.eval e a
  have axis (s : ℝ) (t : ℂ) :
      Polynomial.aeval t (linePolynomial (markedAffine b a) (pairSection e) (markedPoint 0 s)) =
        t ^ n * ((B : ℂ) * t - (s : ℂ) * (A : ℂ)) := by
    rw [markedAffine_line, (marked_line_jet hb e 0).axis, (marked_line_jet ha e 0).axis]
    simp [B, A, pow_succ] <;> ring
  have hB : B ≠ 0 := by
    intro hz
    have hi := hh.2.2 (markedPoint 0 0) Complex.I (by simp [axis, hz])
    simpa using hi
  have hA : A ≠ 0 := by
    intro hz
    apply hminus
    intro t ht
    apply hplus t
    rw [axis] at ht ⊢
    simpa [hz] using ht
  have hr : 0 < B / A := by
    have hr₀ : 0 ≤ A / B := by
      have hBC : (B : ℂ) ≠ 0 := by exact_mod_cast hB
      have he := hplus ((A / B : ℝ) : ℂ) (by
        rw [axis]
        push_cast
        field_simp [hBC] <;> ring)
      simpa using he.2
    simpa only [inv_div] using inv_pos.mpr (lt_of_le_of_ne hr₀ (Ne.symm (div_ne_zero hA hB)))
  have data {k : ℕ} {f g : Polynomial ℝ} {r : ℝ} (h : MarkJet k f g r) (hr' : r ≠ 0) :
      f.natDegree = k ∧ f.leadingCoeff = r := by
    have he := le_antisymm h.bound (Polynomial.le_natDegree_of_ne_zero (h.top.trans_ne hr'))
    exact ⟨he, by simpa only [← he, Polynomial.coeff_natDegree] using h.top⟩
  intro x
  obtain ⟨hdB, hcB⟩ := data (marked_line_jet hb e x) hB
  obtain ⟨hdA, hcA⟩ := data (marked_line_jet ha e x) hA
  refine ⟨by rw [hdB, hdA], by simpa only [hcB, hcA] using hr, ?_⟩
  intro s u hu
  apply hh.2.2 (markedPoint x (-s)) u
  rw [markedAffine_line]
  simpa only [map_neg, neg_mul, sub_neg_eq_add] using hu

theorem markedGlue_real_lines_of_oriented_axes {ι : Type}
    (a b c d : MvPolynomial ι ℝ) (e : ι → ℝ) (n m : ℕ)
    (hb : b.IsHomogeneous (n + 1)) (ha : a.IsHomogeneous n)
    (hd : d.IsHomogeneous (m + 1)) (hc : c.IsHomogeneous m)
    (hF : IsHyperbolic (markedAffine b a) (pairSection e))
    (hG : IsHyperbolic (markedAffine d c) (pairSection e))
    (hFplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hFminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine b a) (pairSection e))
    (hGplus : markedPoint (0 : ι → ℝ) 1 ∈ hyperbolicityCone (markedAffine d c) (pairSection e))
    (hGminus : markedPoint (0 : ι → ℝ) (-1) ∉ hyperbolicityCone (markedAffine d c) (pairSection e))
    (k : ℝ) (hk : 0 ≤ k) (x : Option ι → ℝ) (u : ℂ)
    (hu : Polynomial.aeval u
      (linePolynomial (markedAffine (b * c + a * d) (a * c)) (markedPoint e k) x) = 0) :
    u.im = 0 := by
  let y : ι → ℝ := x ∘ some
  let L := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : ι => Polynomial.C (e i) * Polynomial.X - Polynomial.C (y i))
  let M := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Option ι => Polynomial.C (markedPoint e k i) * Polynomial.X - Polynomial.C (x i))
  have hX : M (MvPolynomial.X none) =
      Polynomial.C k * Polynomial.X - Polynomial.C (x none) := by
    simp [M, markedPoint]
  have hren (p : MvPolynomial ι ℝ) : M (MvPolynomial.rename some p) = L p := by
    change linePolynomial (MvPolynomial.rename some p) (markedPoint e k) x = _
    rw [linePolynomial_rename] <;> rfl
  obtain ⟨h₁, h₂, h₃⟩ := markedAffine_oriented_line_data b a e n hb ha hF hFplus hFminus y
  obtain ⟨h₄, h₅, h₆⟩ := markedAffine_oriented_line_data d c e m hd hc hG hGplus hGminus y
  refine markedGlue_real_roots_from_real_pencils (L a) (L b) (L c) (L d)
    h₁ h₄ h₂ h₅ h₃ h₆ (-(x none)) k hk u ?_
  have he :
      (Polynomial.C (-(x none)) + Polynomial.C k * Polynomial.X) * L a * L c +
        L b * L c + L a * L d =
      linePolynomial (markedAffine (b * c + a * d) (a * c)) (markedPoint e k) x := by
    change _ = M (MvPolynomial.rename some (b * c + a * d) +
      MvPolynomial.X none * MvPolynomial.rename some (a * c))
    simp only [map_add, map_mul, map_neg, hren, hX]
    ring
  rwa [he]
```
