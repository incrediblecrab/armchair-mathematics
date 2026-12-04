```lean
namespace AnnealedGate

open Polynomial

abbrev Poly := Polynomial ℝ

noncomputable def response {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (u : ι → Poly) : Poly :=
  ∑ s : Finset ι, C (a s) * ∏ j ∈ s, u j

inductive Tree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) : ℕ → Poly → Prop
  | input : Tree A 0 X
  | pin (b : Bool) : Tree A 0 (C (sign b))
  | node {k : ℕ} (b : Bool) (u : ι → Poly) (hu : ∀ i, Tree A k (u i)) :
      Tree A (k+1) (response (A b) u)

private inductive Blend (s : Poly → Prop) : Poly → Prop
  | atom {p : Poly} (hp : s p) : Blend s p
  | mix {p q : Poly} (w : ℝ) (hw : 0 ≤ w) (hw' : w ≤ 1)
      (hp : Blend s p) (hq : Blend s q) :
      Blend s (C w * p + C (1-w) * q)

private theorem update_mix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (u : ι → Poly) (i : ι) (p q : Poly) (w : ℝ) :
    response a (Function.update u i (C w * p + C (1-w) * q)) =
      C w * response a (Function.update u i p) +
      C (1-w) * response a (Function.update u i q) := by
  classical
  unfold response
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hi : i ∈ s
  · have factor (r : Poly) :
        (∏ j ∈ s, Function.update u i r j) = r * ∏ j ∈ s.erase i, u j := by
      calc
        _ = Function.update u i r i *
            ∏ j ∈ s.erase i, Function.update u i r j :=
          (Finset.mul_prod_erase s (Function.update u i r) hi).symm
        _ = _ := by
          rw [Function.update_self]
          exact congrArg (r * ·) (Finset.prod_congr rfl fun j hj =>
            Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _)
    simp only [factor]
    ring
  · have unchanged (r : Poly) :
        (∏ j ∈ s, Function.update u i r j) = ∏ j ∈ s, u j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hji : j ≠ i := by
        intro he
        subst j
        exact hi hj
      exact Function.update_of_ne hji _ _
    simp only [unchanged, map_sub, map_one]
    ring

private theorem independent_children {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Bool → Finset ι → ℝ} {k : ℕ} (b : Bool) (u : ι → Poly)
    (hu : ∀ i, Blend (Tree A k) (u i)) :
    Blend (Tree A (k+1)) (response (A b) u) := by
  classical
  have work (s : Finset ι) (v : ι → Poly)
      (hs : ∀ i ∈ s, Blend (Tree A k) (v i))
      (hc : ∀ i, i ∉ s → Tree A k (v i)) :
      Blend (Tree A (k+1)) (response (A b) v) := by
    induction s using Finset.induction_on generalizing v with
    | empty =>
      exact Blend.atom (Tree.node b v fun i => hc i (by simp))
    | @insert i s hi ih =>
      have one (p : Poly) (hp : Blend (Tree A k) p) :
          Blend (Tree A (k+1)) (response (A b) (Function.update v i p)) := by
        induction hp with
        | atom h =>
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne hji]
            exact hs j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa using h
            · rw [Function.update_of_ne hji]
              exact hc j (by simp [hji, hj])
        | mix w h0 h1 _ _ ihp ihq =>
          rw [update_mix]
          exact Blend.mix w h0 h1 ihp ihq
      have same : Function.update v i (v i) = v := by
        funext j
        by_cases h : j = i
        · subst j; simp
        · exact Function.update_of_ne h _ _
      simpa only [same] using one (v i) (hs i (Finset.mem_insert_self i s))
  exact work Finset.univ u (fun i _ => hu i)
    (fun i h => (h (Finset.mem_univ i)).elim)

private theorem pick_slope {s : Poly → Prop} {z : Poly} (hz : Blend s z) :
    ∃ p, s p ∧ z.derivative.eval 0 ≤ p.derivative.eval 0 := by
  induction hz with
  | atom h => exact ⟨_, h, le_rfl⟩
  | @mix p q w h0 h1 _ _ ihp ihq =>
    obtain ⟨P, hP, hp⟩ := ihp
    obtain ⟨Q, hQ, hq⟩ := ihq
    have he : (C w * p + C (1-w) * q).derivative.eval 0 =
        w * p.derivative.eval 0 + (1-w) * q.derivative.eval 0 := by
      simp [Polynomial.derivative_mul]
    rw [he]
    rcases le_total (p.derivative.eval 0) (q.derivative.eval 0) with h | h
    · refine ⟨Q, hQ, le_trans ?_ hq⟩
      nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h)]
    · refine ⟨P, hP, le_trans ?_ hp⟩
      nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

noncomputable def mixedMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) (w : ℝ) : Poly :=
  C w * response (A false) (fun _ => X) +
  C (1-w) * response (A true) (fun _ => X)

private theorem diagonal_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Finset ι → ℝ) (z : Poly) :
    (response a (fun _ => X)).comp z = response a (fun _ => z) := by
  classical
  have xp (m : ℕ) : ((X : Poly)^m).comp z = z^m := by
    induction m with
    | zero => simp
    | succ m ih => simp [pow_succ, Polynomial.mul_comp, ih]
  unfold response
  simp only [Finset.prod_const]
  generalize (Finset.univ : Finset (Finset ι)) = U
  induction U using Finset.induction_on with
  | empty => simp
  | @insert t U ht ih =>
    simp only [Finset.sum_insert ht, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp, xp, ih]

theorem deterministic_tree_of_mixed_fixed_point
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) (pin : Bool) (r w : ℝ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hfix : (mixedMap A w).eval (r * sign pin) = r * sign pin) (k : ℕ) :
    ∃ p : Poly, Tree A k p ∧
      (1-r) * ((mixedMap A w).derivative.eval (r * sign pin))^k ≤
        p.derivative.eval 0 := by
  let H := mixedMap A w
  let base : Poly := C r * C (sign pin) + C (1-r) * X
  have grow (t : ℕ) : ∃ z : Poly, Blend (Tree A t) z ∧
      z.eval 0 = r * sign pin ∧
      z.derivative.eval 0 = (1-r) * (H.derivative.eval (r * sign pin))^t := by
    induction t with
    | zero =>
      refine ⟨base, Blend.mix r hr hr' (Blend.atom (Tree.pin pin))
        (Blend.atom Tree.input), ?_, ?_⟩
      · simp [base]
      · simp [base, Polynomial.derivative_mul]
    | succ t ih =>
      obtain ⟨z, hz, he, hd⟩ := ih
      refine ⟨H.comp z, ?_, ?_, ?_⟩
      · change Blend _ ((mixedMap A w).comp z)
        simp only [mixedMap, Polynomial.add_comp, Polynomial.mul_comp,
          Polynomial.C_comp, diagonal_comp]
        exact Blend.mix w hw hw'
          (independent_children false (fun _ => z) (fun _ => hz))
          (independent_children true (fun _ => z) (fun _ => hz))
      · rw [Polynomial.eval_comp, he]
        exact hfix
      · rw [Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp,
          he, hd, pow_succ] <;> ring
  obtain ⟨z, hz, _, hd⟩ := grow k
  obtain ⟨p, hp, hle⟩ := pick_slope hz
  exact ⟨p, hp, hd ▸ hle⟩

private inductive Rep {α : Type*} (U : Finset α) (d : ℕ) :
    (Cube α → ℝ) → Poly → Prop
  | ch (s : Finset α) (hs : s ⊆ U) (hd : s.card ≤ d) :
      Rep U d (character s) (X ^ s.card)
  | add {f g : Cube α → ℝ} {p q : Poly} (hf : Rep U d f p) (hg : Rep U d g q) :
      Rep U d (fun x => f x + g x) (p + q)
  | scale (a : ℝ) {f : Cube α → ℝ} {p : Poly} (hf : Rep U d f p) :
      Rep U d (fun x => a * f x) (C a * p)

private theorem rep_const {α : Type*} (U : Finset α) (d : ℕ) (a : ℝ) :
    Rep U d (fun _ => a) (C a) := by
  simpa [character] using
    Rep.scale a (Rep.ch (U := U) (d := d) ∅ (Finset.empty_subset _) (by simp))

private theorem rep_widen {α : Type*} {U V : Finset α} {d e : ℕ}
    {f : Cube α → ℝ} {p : Poly} (hU : U ⊆ V) (hd : d ≤ e) (h : Rep U d f p) :
    Rep V e f p := by
  induction h with
  | ch s hs ht => exact Rep.ch s (hs.trans hU) (ht.trans hd)
  | add _ _ ih jh => exact Rep.add ih jh
  | scale a _ ih => exact Rep.scale a ih

private theorem rep_map {α β : Type*} {U : Finset α} {d : ℕ}
    {f : Cube α → ℝ} {p : Poly} (e : α ↪ β) (h : Rep U d f p) :
    Rep (U.map e) d (fun x => f (fun j => x (e j))) p := by
  induction h with
  | ch s hs hd =>
    have hm : s.map e ⊆ U.map e := by
      intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_map.mpr ⟨j, hs hj, rfl⟩
    have hc : character (s.map e) =
        (fun x : Cube β => character s (fun j => x (e j))) := by
      funext x
      simp [character]
    rw [← hc]
    simpa only [Finset.card_map] using Rep.ch (d := d) (s.map e) hm (by simpa using hd)
  | add _ _ ih jh => exact Rep.add ih jh
  | scale a _ ih => exact Rep.scale a ih

private theorem rep_mul {α : Type*} [DecidableEq α] {U V : Finset α} {d e : ℕ}
    {f g : Cube α → ℝ} {p q : Poly} (dis : Disjoint U V)
    (hf : Rep U d f p) (hg : Rep V e g q) :
    Rep (U ∪ V) (d+e) (fun x => f x * g x) (p*q) := by
  have leftChar (s : Finset α) (hs : s ⊆ U) (hd : s.card ≤ d) :
      Rep (U ∪ V) (d+e) (fun x => character s x * g x) (X^s.card * q) := by
    induction hg with
    | ch t ht he =>
      have hst : Disjoint s t := dis.mono hs ht
      have hsize : (s ∪ t).card ≤ d+e := by
        rw [Finset.card_union_of_disjoint hst]
        exact Nat.add_le_add hd he
      have hc : character (s ∪ t) =
          (fun x : Cube α => character s x * character t x) := by
        funext x
        exact Finset.prod_union hst
      rw [← hc]
      simpa only [Finset.card_union_of_disjoint hst, pow_add] using
        Rep.ch (s ∪ t) (Finset.union_subset_union hs ht) hsize
    | add _ _ ih jh => simpa only [mul_add] using Rep.add ih jh
    | scale a _ ih => simpa only [mul_left_comm] using Rep.scale a ih
  induction hf with
  | ch s hs hd => exact leftChar s hs hd
  | add _ _ ih jh => simpa only [add_mul] using Rep.add ih jh
  | scale a _ ih => simpa only [mul_assoc] using Rep.scale a ih

private theorem rep_blocks {ι α : Type*} [DecidableEq α] {U : ι → Finset α}
    {d : ℕ} {f : ι → Cube α → ℝ} {p : ι → Poly}
    (hr : ∀ i, Rep (U i) d (f i) (p i))
    (hdis : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (s : Finset ι) :
    Rep (s.biUnion U) (s.card * d) (fun x => ∏ i ∈ s, f i x) (∏ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_const (α := α) ∅ 0 1
  | @insert i s hi ih =>
    have dis : Disjoint (U i) (s.biUnion U) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨j, hj, haj⟩ := Finset.mem_biUnion.mp hb
      have hij : i ≠ j := by rintro rfl; exact hi hj
      exact Finset.disjoint_left.mp (hdis i j hij) ha haj
    simpa [hi, Nat.succ_mul, Nat.add_mul, Nat.add_comm, Finset.union_comm] using
      rep_mul dis (hr i) ih

private theorem rep_sum {ι α : Type*} {U : Finset α} {d : ℕ}
    {f : ι → Cube α → ℝ} {p : ι → Poly}
    (h : ∀ i, Rep U d (f i) (p i)) (s : Finset ι) :
    Rep U d (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using rep_const U d 0
  | @insert i s hi ih => simpa [hi] using Rep.add (h i) ih

private theorem coeff_add {α : Type*} [Fintype α] (f g : Cube α → ℝ) (s : Finset α) :
    fourierCoeff (fun x => f x + g x) s = fourierCoeff f s + fourierCoeff g s := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube α)), average, add_mul,
    Finset.sum_add_distrib, mul_add]

private theorem char_slope {α : Type*} [Fintype α] (s : Finset α) :
    singletonSum (character s) = ((X : Poly)^s.card).derivative.eval 0 := by
  classical
  unfold singletonSum
  simp_rw [pack_coeff_ch]
  by_cases hs : s.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    simp
  · have noHit (i : α) : s ≠ {i} := by rintro rfl; simp at hs
    rw [Finset.sum_eq_zero (fun i _ => if_neg (noHit i))]
    cases he : s.card with
    | zero => simp
    | succ k =>
      cases k with
      | zero => omega
      | succ k => simp [pow_succ, Polynomial.derivative_mul]

private theorem rep_spec {α : Type*} [Fintype α] {U : Finset α} {d : ℕ}
    {f : Cube α → ℝ} {p : Poly} (hr : Rep U d f p) :
    (∀ s : Finset α, d < s.card → fourierCoeff f s = 0) ∧
      singletonSum f = p.derivative.eval 0 := by
  classical
  induction hr with
  | ch s hs hd =>
    refine ⟨?_, char_slope s⟩
    intro t ht
    have hne : s ≠ t := by rintro rfl; omega
    rw [pack_coeff_ch, if_neg hne]
  | add _ _ ih jh =>
    refine ⟨fun s hs => by rw [coeff_add, ih.1 s hs, jh.1 s hs, add_zero], ?_⟩
    simpa only [singletonSum, coeff_add, Finset.sum_add_distrib,
      Polynomial.derivative_add, Polynomial.eval_add] using
      congrArg₂ (fun a b : ℝ => a+b) ih.2 jh.2
  | scale a _ ih =>
    refine ⟨fun s hs => by rw [pack_coeff_scale, ih.1 s hs, mul_zero], ?_⟩
    simpa only [singletonSum, pack_coeff_scale, ← Finset.mul_sum,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add, add_zero,
      Polynomial.eval_mul, Polynomial.eval_C] using congrArg (a * ·) ih.2

private theorem tree_rep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Bool → Finset ι → ℝ} {d : ℕ}
    (hB : ∀ b, IsBoolean (fun x : Cube ι => ∑ s : Finset ι, A b s * character s x))
    (hD : ∀ b s, A b s ≠ 0 → s.card ≤ d) {k : ℕ} {p : Poly} (hp : Tree A k p) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ Rep Finset.univ (d^k) f p := by
  classical
  induction hp with
  | input =>
    refine ⟨1, character {0}, ?_, ?_⟩
    · intro x
      cases he : x 0 <;> norm_num [character, sign, he]
    · have h : Rep (Finset.univ : Finset (Fin 1)) 1 (character {0}) X := by
        simpa only [Finset.card_singleton, pow_one] using
          Rep.ch (U := (Finset.univ : Finset (Fin 1))) (d := 1)
            {0} (Finset.subset_univ _) (by simp)
      first | exact h | rw [pow_zero]; exact h
  | pin b =>
    refine ⟨0, fun _ => sign b, ?_, rep_const _ _ _⟩
    intro x
    cases b <;> norm_num [sign]
  | @node k b u hu ih =>
    choose n g B R using ih
    let N := Fintype.card (Σ i, Fin (n i))
    let e := Fintype.equivFin (Σ i, Fin (n i))
    let emb (i : ι) : Fin (n i) ↪ Fin N :=
      ⟨fun j => e ⟨i,j⟩, by
        intro j t he
        have hh : (⟨i,j⟩ : Σ i, Fin (n i)) = ⟨i,t⟩ := e.injective he
        simpa using hh⟩
    let V (i : ι) := Finset.univ.map (emb i)
    let v (i : ι) (x : Cube (Fin N)) := g i (fun j => x (emb i j))
    have R' (i : ι) : Rep (V i) (d^k) (v i) (u i) := rep_map (emb i) (R i)
    have dis (i j : ι) (hij : i ≠ j) : Disjoint (V i) (V j) := by
      apply Finset.disjoint_left.mpr
      intro z hz ht
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hz
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp ht
      have H : (⟨i,a⟩ : Σ i, Fin (n i)) = ⟨j,c⟩ := e.injective (ha.trans hc.symm)
      exact hij (congrArg (fun t : Σ i, Fin (n i) => t.1) H)
    refine ⟨N, fun x => ∑ s : Finset ι, A b s * ∏ i ∈ s, v i x, ?_, ?_⟩
    · intro x
      let z (i : ι) : Bool := decide (v i x = -1)
      have hz (i : ι) : sign (z i) = v i x := by
        have hb : v i x = -1 ∨ v i x = 1 := B i (fun j => x (emb i j))
        rcases hb with hh | hh <;> norm_num [z, hh, sign]
      simpa only [character, hz] using hB b z
    · have term (s : Finset ι) :
          Rep Finset.univ (d^(k+1)) (fun x => A b s * ∏ i ∈ s, v i x)
            (C (A b s) * ∏ i ∈ s, u i) := by
        by_cases hs : A b s = 0
        · simpa only [hs, map_zero, zero_mul] using
            (show Rep (Finset.univ : Finset (Fin N)) (d^(k+1)) (fun _ => 0) 0 by
              simpa using rep_const (Finset.univ : Finset (Fin N)) (d^(k+1)) 0)
        · have hd : s.card * d^k ≤ d^(k+1) := calc
            _ ≤ d * d^k := Nat.mul_le_mul_right _ (hD b s hs)
            _ = d^(k+1) := (pow_succ' d k).symm
          exact Rep.scale _ (rep_widen (Finset.subset_univ _) hd (rep_blocks R' dis s))
      exact rep_sum term Finset.univ

theorem tree_realization {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Bool → Finset ι → ℝ} {d : ℕ}
    (hB : ∀ b, IsBoolean (fun x : Cube ι => ∑ s : Finset ι, A b s * character s x))
    (hD : ∀ b s, A b s ≠ 0 → s.card ≤ d) {k : ℕ} {p : Poly} (hp : Tree A k p) :
    ∃ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f ∧ fourierDegree f ≤ d^k ∧
      singletonSum f = p.derivative.eval 0 := by
  classical
  obtain ⟨n, f, hf, hr⟩ := tree_rep hB hD hp
  obtain ⟨hz, hL⟩ := rep_spec hr
  refine ⟨n, f, hf, ?_, hL⟩
  apply Finset.sup_le
  intro s hm
  by_contra! hs
  exact (Finset.mem_filter.mp hm).2 (hz s hs)

theorem notP_of_mixed_fixed_point {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Bool → Finset ι → ℝ) (d : ℕ) (hd : 0 < d)
    (hB : ∀ b, IsBoolean (fun x : Cube ι => ∑ s : Finset ι, A b s * character s x))
    (hD : ∀ b s, A b s ≠ 0 → s.card ≤ d)
    (pin : Bool) (r w : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hfix : (mixedMap A w).eval (r * sign pin) = r * sign pin)
    (hslope : Real.sqrt (d : ℝ) < (mixedMap A w).derivative.eval (r * sign pin)) :
    ¬ P := by
  rintro ⟨M, hM⟩
  let K := max M 0
  let Z := Real.sqrt (d : ℝ)
  let L := (mixedMap A w).derivative.eval (r * sign pin)
  have hZ : 0 < Z := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hratio : 1 < L/Z := (lt_div_iff₀ hZ).mpr (by simpa only [one_mul] using hslope)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (K/(1-r)) hratio
  have hwin : K * Z^k < (1-r) * L^k := by
    have h₁ : K/(1-r) * Z^k < L^k := (lt_div_iff₀ (pow_pos hZ k)).mp
      (by simpa only [div_pow] using hk)
    have h₂ : (K*Z^k)/(1-r) < L^k := by
      convert h₁ using 1 <;> ring
    have h₃ := (div_lt_iff₀ (sub_pos.mpr hr')).mp h₂
    simpa only [mul_comm (1-r)] using h₃
  obtain ⟨p, hp, hgain⟩ :=
    deterministic_tree_of_mixed_fixed_point A pin r w hr hr'.le hw hw' hfix k
  obtain ⟨n, f, hb, hdeg, hL⟩ := tree_realization hB hD hp
  have hsqrt : Real.sqrt (fourierDegree f : ℝ) ≤ Z^k := by
    have h₁ : (fourierDegree f : ℝ) ≤ (d : ℝ)^k := by exact_mod_cast hdeg
    have he : (Z^k)^2 = (d : ℝ)^k := calc
      _ = (Z^2)^k := by simp only [← pow_mul, Nat.mul_comm]
      _ = _ := by rw [show Z^2 = (d : ℝ) from Real.sq_sqrt (Nat.cast_nonneg d)]
    calc
      _ ≤ Real.sqrt ((d : ℝ)^k) := Real.sqrt_le_sqrt h₁
      _ = Z^k := by rw [← he, Real.sqrt_sq (pow_pos hZ k).le]
  have hbound : singletonSum f ≤ K * Z^k := (hM n f hb).trans
    (mul_le_mul (le_max_left M 0) hsqrt (Real.sqrt_nonneg _) (le_max_right M 0))
  rw [hL] at hbound
  exact (not_lt_of_ge (hgain.trans hbound)) hwin

private theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have kernel (y : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then c else 0 := by
    calc
      _ = ∑ s ∈ (Finset.univ : Finset ι).powerset,
          ∏ i ∈ s, (sign (y i) * sign (x i)) := by
            simp [character, Finset.prod_mul_distrib]
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := (Finset.prod_one_add _).symm
      _ = _ := by
        by_cases h : y = x
        · subst y
          simp [pack_sign_sq, c, Cube, show (1+1:ℝ) = 2 by norm_num]
        · rw [if_neg h]
          obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hn
            exact h (funext hn)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  simp_rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι, f y * (character s y * character s x) := by
      simp [c, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * (∑ s : Finset ι, character s y * character s x) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = c⁻¹ * (f x * c) := by simp [kernel, mul_ite]
    _ = f x := by field_simp [hc]

private theorem diag_rep {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ) :
    Rep Finset.univ (Fintype.card ι) f (response (fourierCoeff f) (fun _ => X)) := by
  classical
  have h (s : Finset ι) := Rep.scale (fourierCoeff f s)
    (Rep.ch s (Finset.subset_univ s) (Finset.card_le_univ s))
  simpa only [response, Finset.prod_const, inversion] using rep_sum h Finset.univ

private theorem rep_zero {ι : Type*} [Fintype ι] {U : Finset ι} {d : ℕ}
    {f : Cube ι → ℝ} {p : Poly} (h : Rep U d f p) : p.eval 0 = fourierCoeff f ∅ := by
  classical
  induction h with
  | ch s hs hd =>
    rw [pack_coeff_ch]
    by_cases he : s = ∅
    · simp [he]
    · have hn : s.card ≠ 0 := fun hz => he (Finset.card_eq_zero.mp hz)
      simp [he, hn]
  | add _ _ ih jh => rw [Polynomial.eval_add, coeff_add, ih, jh]
  | scale a _ ih => rw [Polynomial.eval_mul, Polynomial.eval_C, pack_coeff_scale, ih]

theorem notP_of_unbalanced_seed {n : ℕ} {f : Cube (Fin n) → ℝ} (hf : IsBoolean f)
    (hwin : Real.sqrt (fourierDegree f : ℝ) < singletonSum f) : ¬ P := by
  classical
  let mask : Cube (Fin n) := fun _ => true
  let g (b : Bool) (x : Cube (Fin n)) := if b then -f (delayReflect mask x) else f x
  let A (b : Bool) : Finset (Fin n) → ℝ := fourierCoeff (g b)
  have flip (s : Finset (Fin n)) :
      A true s = -(character s mask * fourierCoeff f s) := by
    have he : g true = fun x => (-1 : ℝ) * f (delayReflect mask x) := by
      funext x
      simp [g]
    change fourierCoeff (g true) s = _
    rw [he, pack_coeff_scale, (delay_reflect_laws f mask).2 s, neg_one_mul]
  have cap (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
      s.card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  have hd : 0 < fourierDegree f := by
    by_contra! h
    have hz (i : Fin n) : fourierCoeff f {i} = 0 := by
      by_contra he
      have ht := cap {i} he
      simp only [Finset.card_singleton] at ht
      omega
    have hL : singletonSum f = 0 := by simp [singletonSum, hz]
    rw [hL] at hwin
    exact (not_lt_of_ge (Real.sqrt_nonneg _)) hwin
  have hB (b : Bool) : IsBoolean (fun x => ∑ s : Finset (Fin n), A b s * character s x) := by
    intro x
    change (∑ s, fourierCoeff (g b) s * character s x) = -1 ∨
      (∑ s, fourierCoeff (g b) s * character s x) = 1
    rw [inversion]
    cases b
    · exact hf x
    · change -f (delayReflect mask x) = -1 ∨ -f (delayReflect mask x) = 1
      rcases hf (delayReflect mask x) with h | h <;> norm_num [h]
  have hD (b : Bool) (s : Finset (Fin n)) (hs : A b s ≠ 0) : s.card ≤ fourierDegree f := by
    apply cap s
    intro hz
    apply hs
    cases b
    · exact hz
    · rw [flip, hz, mul_zero, neg_zero]
  have h0 (b : Bool) : (response (A b) (fun _ => X)).eval 0 = A b ∅ :=
    rep_zero (diag_rep (g b))
  have h1 (b : Bool) : (response (A b) (fun _ => X)).derivative.eval 0 = singletonSum (g b) :=
    (rep_spec (diag_rep (g b))).2.symm
  have hm : A true ∅ = - A false ∅ := by
    change A true ∅ = -fourierCoeff f ∅
    simpa [character] using flip ∅
  have hL : singletonSum (g true) = singletonSum f := by
    apply Finset.sum_congr rfl
    intro i _
    change A true {i} = fourierCoeff f {i}
    simp [flip, character, mask, sign]
  have hLf : singletonSum (g false) = singletonSum f := rfl
  apply notP_of_mixed_fixed_point A (fourierDegree f) hd hB hD false 0 (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp only [zero_mul, mixedMap, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, h0, hm]
    ring
  · have he : (mixedMap A (1/2)).derivative.eval 0 = singletonSum f := by
      simp only [mixedMap, Polynomial.derivative_add, Polynomial.derivative_mul,
        Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, h1, hL, hLf]
      ring
    simpa only [zero_mul, he] using hwin

theorem P_iff_constant_one :
    P ↔ ∀ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f →
      singletonSum f ≤ Real.sqrt (fourierDegree f : ℝ) := by
  constructor
  · intro h n f hf
    by_contra! hwin
    exact notP_of_unbalanced_seed hf hwin h
  · intro h
    exact ⟨1, fun n f hf => by simpa only [one_mul] using h n f hf⟩

noncomputable def diagonal {n : ℕ} (f : Cube (Fin n) → ℝ) : Poly :=
  response (fourierCoeff f) (fun _ => X)

-- A crossing test on two truth tables. The weight is determined by their
-- output biases; the search need not guess a weight or solve a fixed point.
theorem notP_of_crossing {n d : ℕ} (hd : 0 < d)
    (f g : Cube (Fin n) → ℝ) (hf : IsBoolean f) (hg : IsBoolean g)
    (df : fourierDegree f ≤ d) (dg : fourierDegree g ≤ d)
    (t : ℝ) (ht₀ : -1 < t) (ht₁ : t < 1)
    (hlo : (diagonal f).eval t ≤ t) (hhi : t ≤ (diagonal g).eval t)
    (hsep : (diagonal f).eval t < (diagonal g).eval t)
    (hwin : Real.sqrt (d : ℝ) * ((diagonal g).eval t - (diagonal f).eval t) <
      ((diagonal g).eval t - t) * (diagonal f).derivative.eval t +
      (t - (diagonal f).eval t) * (diagonal g).derivative.eval t) : ¬ P := by
  classical
  let a := (diagonal f).eval t
  let b := (diagonal g).eval t
  let u := (diagonal f).derivative.eval t
  let v := (diagonal g).derivative.eval t
  let w := (b-t)/(b-a)
  have hden : 0 < b-a := sub_pos.mpr hsep
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hhi) hden.le
  have hw' : w ≤ 1 := (div_le_iff₀ hden).mpr (by
    have ha : a ≤ t := hlo
    linarith)
  have fixw : w*a+(1-w)*b = t := by
    dsimp only [w]
    field_simp [hden.ne'] <;> ring
  have slopew : Real.sqrt (d : ℝ) < w*u+(1-w)*v := by
    apply (mul_lt_mul_iff_of_pos_right hden).mp
    have he : (w*u+(1-w)*v)*(b-a) = (b-t)*u+(t-a)*v := by
      dsimp only [w]
      field_simp [hden.ne'] <;> ring
    rw [he]
    exact hwin
  let gates (i : Bool) := if i then g else f
  let A (i : Bool) := fourierCoeff (gates i)
  have hb (i : Bool) :
      IsBoolean (fun x => ∑ s : Finset (Fin n), A i s * character s x) := by
    intro x
    change (∑ s, fourierCoeff (gates i) s * character s x) = -1 ∨
      (∑ s, fourierCoeff (gates i) s * character s x) = 1
    rw [inversion]
    cases i
    · exact hf x
    · exact hg x
  have hD (i : Bool) (s : Finset (Fin n)) (hs : A i s ≠ 0) : s.card ≤ d := by
    have hc : s.card ≤ fourierDegree (gates i) :=
      Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
    apply hc.trans
    cases i
    · exact df
    · exact dg
  let pin := decide (t < 0)
  have ht : |t| * sign pin = t := by
    by_cases hn : t < 0
    · simp [pin, sign, hn, abs_of_neg hn]
    · simp [pin, sign, hn, abs_of_nonneg (le_of_not_gt hn)]
  apply notP_of_mixed_fixed_point A d hd hb hD pin |t| w (abs_nonneg _)
    (abs_lt.mpr ⟨ht₀, ht₁⟩) hw hw'
  · rw [ht]
    change (C w * diagonal f + C (1-w) * diagonal g).eval t = t
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using fixw
  · rw [ht]
    change Real.sqrt (d : ℝ) <
      (C w * diagonal f + C (1-w) * diagonal g).derivative.eval t
    simpa only [Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, zero_add, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] using slopew

end AnnealedGate
```
