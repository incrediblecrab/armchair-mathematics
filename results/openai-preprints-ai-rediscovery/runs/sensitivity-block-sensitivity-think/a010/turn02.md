```lean
namespace GuardMass

noncomputable def load {I J : Type*} [DecidableEq I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (i : I) : ℝ :=
  ∑ a, if i ∈ D a then w a else 0

private theorem load_nonneg {I J : Type*} [DecidableEq I] [Fintype J]
    {w : J → ℝ} (hw : ∀ a, 0 ≤ w a) (D : J → Finset I) (i : I) :
    0 ≤ load w D i := by
  unfold load
  apply Finset.sum_nonneg
  intro a _
  split_ifs <;> simp [hw]

private theorem incidence_swap {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (D : J → Finset I) (p : I → ℝ) :
    (∑ a, w a * ∑ i ∈ D a, p i) = ∑ i, p i * load w D i := by
  classical
  calc
    _ = ∑ a, ∑ i : I, if i ∈ D a then w a * p i else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have hf : Finset.univ.filter (fun i => i ∈ D a) = D a := by
        ext i
        simp
      rw [Finset.mul_sum, ← Finset.sum_filter, hf]
    _ = ∑ i : I, ∑ a : J, if i ∈ D a then w a * p i else 0 := Finset.sum_comm
    _ = _ := by
      simp only [load, Finset.mul_sum, mul_ite, mul_zero, mul_comm]

private def mark {I : Type*} [DecidableEq I] (K : Finset I) (i : I) : ℝ :=
  if i ∈ K then 1 else 0

private theorem mark_nonneg {I : Type*} [DecidableEq I] (K : Finset I) (i : I) :
    0 ≤ mark K i := by
  unfold mark
  split_ifs <;> norm_num

private theorem mark_sum {I : Type*} [DecidableEq I] [Fintype I]
    (K : Finset I) (p : I → ℝ) :
    (∑ i, mark K i * p i) = ∑ i ∈ K, p i := by
  classical
  have hf : Finset.univ.filter (fun i => i ∈ K) = K := by ext i; simp
  simp only [mark, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hf]

private theorem mark_hit {I : Type*} [DecidableEq I] {U K : Finset I}
    (h : ¬ Disjoint U K) : 1 ≤ ∑ i ∈ U, mark K i := by
  obtain ⟨i, hi, hk⟩ := Finset.not_disjoint_iff.mp h
  calc
    (1 : ℝ) = mark K i := by simp [mark, hk]
    _ ≤ _ := Finset.single_le_sum (fun j _ => mark_nonneg K j) hi

theorem fractional_guard_cut {I J : Type*} [DecidableEq I] [Fintype I] [Fintype J]
    (w : J → ℝ) (B G : J → Finset I) (s c : ℕ)
    (hw : ∀ a, 0 ≤ w a) (hload : ∀ i, load w B i ≤ 1)
    (hfree : ∀ H : Finset I, ∃ T : Finset I, T.card ≤ s ∧
      ∀ a, G a ⊆ H → ¬ Disjoint (B a) (H ∪ T))
    (hcut : ∀ a, ∀ g ∈ G a, ∃ K : Finset I, K.card ≤ c ∧
      ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) (insert g (B a))) :
    ((∑ a, w a) - (s : ℝ)) * max 0 ((∑ a, w a) - (c : ℝ)) ≤
      2 * ∑ a, w a * ((G a).card : ℝ) := by
  classical
  let W := ∑ a, w a
  change (W - (s : ℝ)) * max 0 (W - (c : ℝ)) ≤ _
  by_cases hc : W ≤ (c : ℝ)
  · rw [max_eq_left (sub_nonpos.mpr hc), mul_zero]
    exact mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (Nat.cast_nonneg _))
  have hc' : 0 ≤ W - (c : ℝ) := by linarith
  rw [max_eq_right hc']
  let d := (W - (c : ℝ)) / 2
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have cut_cost (K D : Finset I)
      (hit : ∀ b, ¬ Disjoint (B b) K ∨ ¬ Disjoint (G b) D) :
      W ≤ (K.card : ℝ) + ∑ i ∈ D, load w G i := by
    calc
      W ≤ ∑ b, (w b * (∑ i ∈ B b, mark K i) + w b * (∑ i ∈ G b, mark D i)) := by
        apply Finset.sum_le_sum
        intro b _
        have hnB := Finset.sum_nonneg (s := B b) (fun i _ => mark_nonneg K i)
        have hnG := Finset.sum_nonneg (s := G b) (fun i _ => mark_nonneg D i)
        have hone : 1 ≤ (∑ i ∈ B b, mark K i) + ∑ i ∈ G b, mark D i := by
          rcases hit b with h | h
          · linarith [mark_hit h]
          · linarith [mark_hit h]
        simpa only [mul_one, mul_add] using mul_le_mul_of_nonneg_left hone (hw b)
      _ = (∑ i ∈ K, load w B i) + ∑ i ∈ D, load w G i := by
        rw [Finset.sum_add_distrib, incidence_swap, incidence_swap, mark_sum, mark_sum]
      _ ≤ _ := by
        have hK : (∑ i ∈ K, load w B i) ≤ ∑ _i ∈ K, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hload i
        have hk' : (∑ i ∈ K, load w B i) ≤ (K.card : ℝ) := by simpa using hK
        linarith only [hk']
  let H := Finset.univ.filter fun i => d ≤ load w G i
  obtain ⟨T, hTs, hT⟩ := hfree H
  let p := fun i => load w G i + d * mark T i
  have hp (i : I) : 0 ≤ p i :=
    add_nonneg (load_nonneg hw G i) (mul_nonneg hd (mark_nonneg T i))
  have hprice (a : J) : d ≤ ∑ i ∈ B a, p i := by
    by_cases hit : Disjoint (B a) (H ∪ T)
    · have ex : ∃ g ∈ G a, g ∉ H := by
        by_contra! hh
        exact hT a (fun i hi => hh i hi) hit
      obtain ⟨g, hg, hout⟩ := ex
      have low : load w G g ≤ d := by
        apply le_of_not_ge
        intro h
        exact hout (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨K, hK, hKB⟩ := hcut a g hg
      have hcost := cut_cost K (insert g (B a)) hKB
      have hk : (K.card : ℝ) ≤ c := by exact_mod_cast hK
      have hins : (∑ i ∈ insert g (B a), load w G i) ≤
          load w G g + ∑ i ∈ B a, load w G i := by
        by_cases hm : g ∈ B a
        · rw [Finset.insert_eq_of_mem hm]
          linarith [load_nonneg hw G g]
        · rw [Finset.sum_insert hm]
      calc
        d ≤ ∑ i ∈ B a, load w G i := by
          dsimp only [d] at low ⊢
          linarith
        _ ≤ _ := Finset.sum_le_sum fun i _ =>
          le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i))
    · obtain ⟨i, hi, hi'⟩ := Finset.not_disjoint_iff.mp hit
      apply le_trans _ (Finset.single_le_sum (fun j _ => hp j) hi)
      rcases Finset.mem_union.mp hi' with hH | hTin
      · exact le_trans (Finset.mem_filter.mp hH).2
          (le_add_of_nonneg_right (mul_nonneg hd (mark_nonneg T i)))
      · simpa [p, mark, hTin] using
          (le_add_of_nonneg_left (load_nonneg hw G i) : d ≤ load w G i + d)
  have spent : W * d ≤ ∑ i, p i := by
    calc
      W * d = ∑ a, w a * d := by simp only [W, Finset.sum_mul]
      _ ≤ ∑ a, w a * ∑ i ∈ B a, p i :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hprice a) (hw a)
      _ = ∑ i, p i * load w B i := incidence_swap w B p
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        simpa using mul_le_mul_of_nonneg_left (hload i) (hp i)
  have guards : (∑ i, load w G i) = ∑ a, w a * ((G a).card : ℝ) := by
    simpa using (incidence_swap w G (fun _ => (1 : ℝ))).symm
  have marked : (∑ i, mark T i) = (T.card : ℝ) := by
    simpa using mark_sum T (fun _ => (1 : ℝ))
  have cost : (∑ i, p i) = (∑ a, w a * ((G a).card : ℝ)) + d * T.card := by
    calc
      _ = (∑ i, load w G i) + d * ∑ i, mark T i := by
        simp only [p, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [guards, marked]
  have hs : (T.card : ℝ) ≤ s := by exact_mod_cast hTs
  have bound := spent.trans (cost.le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hs hd) _))
  dsimp only [d] at bound
  nlinarith only [bound]

section Cube

variable {I : Type*} [DecidableEq I] [Fintype I]

def rises (f : Finset I → Bool) (X : Finset I) : Finset I :=
  Finset.univ.filter fun j => j ∉ X ∧ f (insert j X) = true

private theorem stop_at (p : Finset I → Prop) {U : Finset I} (hu : p U) :
    ∃ X, p X ∧ ∀ j, j ∉ X → ¬ p (insert j X) := by
  classical
  let M := Finset.univ.filter p
  have hm : U ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  obtain ⟨X, hx, hmax⟩ := M.exists_max_image Finset.card ⟨U, hm⟩
  refine ⟨X, (Finset.mem_filter.mp hx).2, ?_⟩
  intro j hj hp
  have hh := hmax (insert j X) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
  simp [hj] at hh

private theorem stop_reject (f : Finset I → Bool) {U H : Finset I}
    (hd : Disjoint U H) (hu : f U = false) :
    ∃ X, U ⊆ X ∧ Disjoint X H ∧ f X = false ∧
      ∀ j, j ∉ X → j ∉ H → j ∈ rises f X := by
  classical
  obtain ⟨X, ⟨hUX, hXH, hr⟩, hm⟩ :=
    stop_at (fun X => U ⊆ X ∧ Disjoint X H ∧ f X = false)
      (U := U) ⟨Finset.Subset.rfl, hd, hu⟩
  refine ⟨X, hUX, hXH, hr, ?_⟩
  intro j hj hjH
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hj, ?_⟩
  cases e : f (insert j X)
  · exfalso
    apply hm j hj
    refine ⟨hUX.trans (Finset.subset_insert _ _), ?_, e⟩
    exact Finset.disjoint_left.mpr fun k hk hkH => by
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hjH hkH
      · exact Finset.disjoint_left.mp hXH hk' hkH
  · rfl

/-- On a face whose bottom layer accepts, a rejecting point in the adjacent
layer forces the entire interval below it in that layer to reject. -/
private theorem reject_interval (f : Finset I → Bool)
    (uniqueDel : ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true →
      ∀ j ∈ X, f (X.erase j) = true → i = j)
    {U X : Finset I} {g : I} (hg : g ∈ U) (hr : f X = false)
    (bottom : ∀ Z, U ⊆ Z → Z ⊆ X → f (Z.erase g) = true)
    {Y : Finset I} (hUY : U ⊆ Y) (hYX : Y ⊆ X) : f Y = false := by
  classical
  cases e : f Y
  · rfl
  · exfalso
    obtain ⟨Z, ⟨hUZ, hZX, hz⟩, hm⟩ :=
      stop_at (fun Z => U ⊆ Z ∧ Z ⊆ X ∧ f Z = true)
        (U := Y) ⟨hUY, hYX, e⟩
    have hex : ∃ j ∈ X, j ∉ Z := by
      by_contra! hall
      have heq : X = Z := by ext j; exact ⟨hall j, fun hj => hZX hj⟩
      simp [heq, hz] at hr
    obtain ⟨j, hjX, hjZ⟩ := hex
    have hzi : Z ⊆ insert j Z := Finset.subset_insert _ _
    have hix : insert j Z ⊆ X := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hjX
      · exact hZX hk'
    have hfalse : f (insert j Z) = false := by
      cases h : f (insert j Z)
      · rfl
      · exact (hm j hjZ ⟨hUZ.trans hzi, hix, h⟩).elim
    have heq := uniqueDel _ hfalse j (Finset.mem_insert_self _ _)
      (by simpa [hjZ] using hz) g (hzi (hUZ hg)) (bottom _ (hUZ.trans hzi) hix)
    exact hjZ (heq.symm ▸ hUZ hg)

theorem one_deletion_fractional_cut {J : Type*} [Fintype J]
    (f : Finset I → Bool) (w : J → ℝ) (B G : J → Finset I) (s r t : ℕ)
    (zero : f ∅ = false)
    (hw : ∀ a, 0 ≤ w a) (hload : ∀ i, load w B i ≤ 1)
    (uniqueDel : ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true →
      ∀ j ∈ X, f (X.erase j) = true → i = j)
    (riseCap : ∀ X, f X = false → (rises f X).card ≤ s)
    (mixedCap : ∀ X, f X = false → ∀ i ∈ X, f (X.erase i) = true →
      (rises f X).card ≤ t)
    (disj : ∀ a, Disjoint (B a) (G a))
    (cert : ∀ a X, B a ⊆ X → Disjoint X (G a) → f X = true)
    (trip : ∀ a, ∀ g ∈ G a, f (insert g (B a)) = false)
    (guardCap : ∀ a, (G a).card ≤ r) :
    ((∑ a, w a) - (s : ℝ)) * max 0 ((∑ a, w a) - ((r + t - 1 : ℕ) : ℝ)) ≤
      2 * ∑ a, w a * ((G a).card : ℝ) := by
  classical
  apply fractional_guard_cut w B G s (r + t - 1) hw hload
  · intro H
    obtain ⟨X, _, hXH, hr, hstop⟩ :=
      stop_reject f (U := ∅) (H := H) (by simp) zero
    refine ⟨rises f X, riseCap _ hr, ?_⟩
    intro a hGH hd
    have hb : B a ⊆ X := by
      intro j hj
      by_contra hjX
      have hn := Finset.disjoint_left.mp hd hj
      exact hn (Finset.mem_union_right _ (hstop j hjX
        (fun h => hn (Finset.mem_union_left _ h))))
    have he := cert a X hb
      (Finset.disjoint_left.mpr fun j hj hjG => Finset.disjoint_left.mp hXH hj (hGH hjG))
    simp [hr] at he
  · intro a g hg
    let U := insert g (B a)
    let H := (G a).erase g
    have hgU : g ∈ U := Finset.mem_insert_self _ _
    have hUH : Disjoint U H := by
      apply Finset.disjoint_left.mpr
      intro j hj hH
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact (Finset.mem_erase.mp hH).1 rfl
      · exact Finset.disjoint_left.mp (disj a) hj' (Finset.mem_erase.mp hH).2
    obtain ⟨X, hUX, hXH, hr, hstop⟩ :=
      stop_reject f (U := U) (H := H) hUH (trip a g hg)
    have bottom (Z : Finset I) (hUZ : U ⊆ Z) (hZX : Z ⊆ X) :
        f (Z.erase g) = true := by
      apply cert a
      · intro j hj
        exact Finset.mem_erase.mpr
          ⟨fun e => Finset.disjoint_left.mp (disj a) hj (e.symm ▸ hg),
           hUZ (Finset.mem_insert_of_mem hj)⟩
      · apply Finset.disjoint_left.mpr
        intro j hj hjG
        exact Finset.disjoint_left.mp hXH (hZX (Finset.mem_erase.mp hj).2)
          (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, hjG⟩)
    let K := H ∪ rises f X
    have hK : K.card ≤ r + t - 1 := by
      have h₁ := Finset.card_union_le H (rises f X)
      have h₂ := mixedCap X hr g (hUX hgU) (bottom X hUX Finset.Subset.rfl)
      have h₃ := guardCap a
      have h₄ : 0 < (G a).card := Finset.card_pos.mpr ⟨g, hg⟩
      have h₅ : H.card = (G a).card - 1 := Finset.card_erase_of_mem hg
      change (H ∪ rises f X).card ≤ _
      omega
    refine ⟨K, hK, ?_⟩
    intro b
    by_cases hb : Disjoint (B b) K
    · right
      intro hGU
      have hbX : B b ⊆ X := by
        intro j hj
        by_contra hjX
        have hn := Finset.disjoint_left.mp hb hj
        exact hn (Finset.mem_union_right _ (hstop j hjX
          (fun h => hn (Finset.mem_union_left _ h))))
      have hY : f (U ∪ B b) = true := by
        apply cert b _ Finset.subset_union_right
        apply Finset.disjoint_left.mpr
        intro j hj hjG
        rcases Finset.mem_union.mp hj with hu | hB
        · exact Finset.disjoint_left.mp hGU hjG hu
        · exact Finset.disjoint_left.mp (disj b) hB hjG
      have hrY := reject_interval f uniqueDel hgU hr bottom
        (Y := U ∪ B b) Finset.subset_union_left (Finset.union_subset hUX hbX)
      simp [hrY] at hY
    · exact Or.inl hb

end Cube
end GuardMass
```
