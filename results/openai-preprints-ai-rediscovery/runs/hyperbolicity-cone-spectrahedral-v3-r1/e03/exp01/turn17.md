```lean
open Polynomial
open scoped BigOperators

private theorem hp_enum_exists {d : ℕ} (s : Multiset ℂ) (h : s.card = d) :
    ∃ a : Fin d → ℂ, Finset.univ.val.map a = s := by
  subst d
  let l := s.toList
  have hn : l.length = s.card := by simp [l]
  let a : Fin s.card → ℂ := fun i => l.get (i.cast hn.symm)
  refine ⟨a, ?_⟩
  have he : List.ofFn a = l := by
    apply List.ext_getElem
    · simp [hn]
    · intro i hi hj
      simp [a, List.get_eq_getElem]
  rw [Fin.univ_val_map, he]
  exact Multiset.coe_toList _

private theorem hp_factor_roots {d : ℕ} (a : Fin d → ℂ) :
    (∏ i, (X - C (a i))).roots = Finset.univ.val.map a := by
  classical
  have hs (s : Finset (Fin d)) :
      (∏ i ∈ s, (X - C (a i))).roots = s.val.map a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Polynomial.roots_mul, Polynomial.roots_X_sub_C, ih]
      · simp [Finset.insert_val_of_notMem hj]
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Finset.prod_ne_zero_iff.mpr
          fun i _ => Polynomial.X_sub_C_ne_zero _)
  exact hs _

private theorem hp_roots_of_eval_prod {d : ℕ} (p : Polynomial ℂ) (a : Fin d → ℂ)
    (h : ∀ z, p.eval z = ∏ i, (z - a i)) :
    p.roots = Finset.univ.val.map a := by
  have he : p = ∏ i, (X - C (a i)) := by
    apply Polynomial.funext
    intro z
    rw [h z]
    change _ = Polynomial.evalRingHom z (∏ i, (X - C (a i)))
    simp
  rw [he, hp_factor_roots]

private theorem hp_exists_eval_prod {d : ℕ} (p : Polynomial ℂ) (hm : p.Monic)
    (hd : p.natDegree = d) : ∃ a : Fin d → ℂ, ∀ z, p.eval z = ∏ i, (z - a i) := by
  obtain ⟨a,ha⟩ := hp_enum_exists p.roots
    ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hd)
  refine ⟨a, fun z => ?_⟩
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, hm.leadingCoeff, one_mul, ← ha, Multiset.map_map]
  rfl

noncomputable def hpUpperCount (p : Polynomial ℂ) : ℕ :=
  p.roots.countP (fun z => 0 < z.im)

private theorem hp_count_of_eval_prod {d : ℕ} (p : Polynomial ℂ) (a : Fin d → ℂ)
    (h : ∀ z, p.eval z = ∏ i, (z - a i)) :
    hpUpperCount p = (Finset.univ.filter (fun i => 0 < (a i).im)).card := by
  rw [hpUpperCount, hp_roots_of_eval_prod p a h, Multiset.countP_map]
  rfl

private theorem hp_eval_prod_zero {d : ℕ} (p : Polynomial ℂ) (a : Fin d → ℂ)
    (h : ∀ z, p.eval z = ∏ i, (z - a i)) (i : Fin d) : p.eval (a i) = 0 := by
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem hp_upperCount_invariant {U : Type} [TopologicalSpace U] [PreconnectedSpace U]
    (q : U → Polynomial ℂ) (d : ℕ) (R : ℝ)
    (hm : ∀ u, (q u).Monic) (hd : ∀ u, (q u).natDegree = d)
    (hc : Continuous (fun t : U × ℂ => (q t.1).eval t.2))
    (hR : ∀ u z, (q u).eval z = 0 → ‖z‖ ≤ R)
    (hn : ∀ u z, (q u).eval z = 0 → z.im ≠ 0)
    (u₀ : U) : ∀ u, hpUpperCount (q u) = hpUpperCount (q u₀) := by
  classical
  let B := Metric.closedBall (0 : ℂ) R
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) R)
  let W := U × (Fin d → B)
  let a (t : W) (i : Fin d) : ℂ := t.2 i
  have hca (i : Fin d) : Continuous (fun t : W => a t i) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  let E : Set W := {t | ∀ z : ℂ, (q t.1).eval z = ∏ i, (z - a t i)}
  have hE : IsClosed E := by
    simp only [E, Set.ofPred_forall]
    exact isClosed_iInter fun z => isClosed_eq
      (hc.comp (continuous_fst.prodMk continuous_const))
      (continuous_finsetProd _ (fun i _ => continuous_const.sub (hca i)))
  let D (s : Finset (Fin d)) : Set W :=
    {t | ∀ i, if i ∈ s then 0 ≤ (a t i).im else (a t i).im ≤ 0}
  have hD (s : Finset (Fin d)) : IsClosed (D s) := by
    simp only [D, Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    by_cases hi : i ∈ s
    · simp only [if_pos hi]
      exact isClosed_le continuous_const (Complex.continuous_im.comp (hca i))
    · simp only [if_neg hi]
      exact isClosed_le (Complex.continuous_im.comp (hca i)) continuous_const
  let H (s : Finset (Fin d)) : Set U := Prod.fst '' (E ∩ D s)
  have hH (s : Finset (Fin d)) : IsClosed (H s) :=
    isClosedMap_fst_of_compactSpace _ (hE.inter (hD s))
  have hcover (u : U) : ∃ s, u ∈ H s := by
    obtain ⟨b,hb⟩ := hp_exists_eval_prod (q u) (hm u) (hd u)
    let v : Fin d → B := fun i => ⟨b i, by
      simpa [B, Metric.mem_closedBall] using hR u _ (hp_eval_prod_zero _ b hb i)⟩
    let s := Finset.univ.filter (fun i => 0 < (b i).im)
    refine ⟨s, (u,v), ⟨hb,?_⟩, rfl⟩
    intro i
    change if i ∈ s then 0 ≤ (b i).im else (b i).im ≤ 0
    by_cases hi : 0 < (b i).im
    · simp [s, hi, hi.le]
    · simp [s, hi, le_of_not_gt hi]
  have hcount (u : U) (s : Finset (Fin d)) (hu : u ∈ H s) :
      hpUpperCount (q u) = s.card := by
    obtain ⟨⟨u',v⟩,⟨he,hs⟩,rfl⟩ := hu
    let b : Fin d → ℂ := fun i => v i
    have he' : ∀ z : ℂ, (q u').eval z = ∏ i, (z - b i) := he
    have hs' : ∀ i, if i ∈ s then 0 ≤ (b i).im else (b i).im ≤ 0 := hs
    rw [hp_count_of_eval_prod _ b he']
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hn' := hn u' _ (hp_eval_prod_zero _ b he' i)
    by_cases hi : i ∈ s
    · have hle : 0 ≤ (b i).im := by simpa only [if_pos hi] using hs' i
      exact iff_of_true (lt_of_le_of_ne hle hn'.symm) hi
    · have hle : (b i).im ≤ 0 := by simpa only [if_neg hi] using hs' i
      exact iff_of_false (not_lt_of_ge hle) hi
  have hclosed (T : Set ℕ) : IsClosed {u : U | hpUpperCount (q u) ∈ T} := by
    have heq : {u : U | hpUpperCount (q u) ∈ T} =
        ⋃ s : {s : Finset (Fin d) // s.card ∈ T}, H s.val := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hu
        obtain ⟨s,hs⟩ := hcover u
        exact ⟨⟨s, (hcount u s hs) ▸ hu⟩, hs⟩
      · rintro ⟨s,hs⟩
        rw [hcount u s.val hs]
        exact s.property
    rw [heq]
    exact isClosed_iUnion_of_finite (fun s => hH s.val)
  let G : Set U := {u | hpUpperCount (q u) = hpUpperCount (q u₀)}
  have hg : IsClopen G := ⟨hclosed {n | n = hpUpperCount (q u₀)},
    isClosed_compl_iff.mp (hclosed {n | n ≠ hpUpperCount (q u₀)})⟩
  have hall := hg.eq_univ ⟨u₀, rfl⟩
  intro u
  exact (show u ∈ G from hall ▸ Set.mem_univ _)
```
