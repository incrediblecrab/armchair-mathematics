```lean
namespace AbelianOrbit

variable {G : Type*} [NormedAddCommGroup G]

def Covers (G : Type*) [NormedAddCommGroup G] (b : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : Finset G, C.card ≤ b ∧
    ∀ x : G, ‖x‖ < 2*r → ∃ c ∈ C, ‖x-c‖ < r

def orbitK (b q : ℕ) : ℝ := 1 + 3 * ((q-1 : ℕ) : ℝ) * b

private theorem increment_coeff (q : ℕ) (hq : 0 < q) (hexp : ∀ x : G, q • x = 0)
    (C : Finset G) (f : G → ℕ) (hf : ∀ i ∈ C, f i < q) (c : G) (hc : c ∈ C) :
    ∃ g : G → ℕ, (∀ i ∈ C, g i < q) ∧
      (∑ i ∈ C, g i • i) = (∑ i ∈ C, f i • i) + c := by
  classical
  let m := if f c + 1 = q then 0 else f c + 1
  have hm : m < q := by
    have := hf c hc
    dsimp [m]
    split <;> omega
  have he : m • c = f c • c + c := by
    dsimp [m]
    split
    · rename_i h
      rw [← succ_nsmul, h, hexp, zero_nsmul]
    · exact succ_nsmul _ _
  let g := Function.update f c m
  refine ⟨g, ?_, ?_⟩
  · intro i hi
    by_cases h : i = c
    · simpa [g, h] using hm
    · simpa [g, Function.update_of_ne h] using hf i hi
  · have H : (∑ i ∈ C.erase c, g i • i) = ∑ i ∈ C.erase c, f i • i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, Function.update_of_ne (Finset.mem_erase.mp hi).1]
    calc
      _ = (∑ i ∈ C.erase c, g i • i) + g c • c :=
        (Finset.sum_erase_add C _ hc).symm
      _ = (∑ i ∈ C.erase c, f i • i) + (f c • c + c) := by simp [H, g, he]
      _ = _ := by rw [← add_assoc, Finset.sum_erase_add C _ hc]

theorem ball_closure_bound {b q : ℕ} (hcov : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (r : ℝ) (hr : 0 < r) :
    ∀ x ∈ AddSubgroup.closure {a : G | ‖a‖ < r}, ‖x‖ < orbitK b q * r := by
  classical
  unfold orbitK
  obtain ⟨C₀, hcard₀, cover⟩ := hcov r hr
  let C := C₀.filter (fun c => ‖c‖ < 3*r)
  have hcard : C.card ≤ b := (Finset.card_filter_le ..).trans hcard₀
  have step (a z : G) (ha : ‖a‖ < r) (hz : ‖z‖ < r) :
      ∃ c ∈ C, ∃ w : G, ‖w‖ < r ∧ a+z = c+w := by
    obtain ⟨c, hc, hw⟩ := cover (a+z) ((norm_add_le ..).trans_lt (by linarith))
    have hc' : ‖c‖ < 3*r := by
      have htriangle := norm_add_le (a+z) (-(a+z-c))
      have he : a+z + -(a+z-c) = c := by abel
      rw [he, norm_neg] at htriangle
      linarith [norm_add_le a z]
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, hc'⟩, a+z-c, hw, by abel⟩
  let T : Set G := {t | ∃ f : G → ℕ, (∀ i ∈ C, f i < q) ∧
    ∃ z : G, ‖z‖ < r ∧ t = (∑ i ∈ C, f i • i) + z}
  have T0 : (0 : G) ∈ T := ⟨fun _ => 0, fun _ _ => hq, 0, by simpa using hr, by simp⟩
  have stable (a : G) (ha : ‖a‖ < r) (t : G) (ht : t ∈ T) : a+t ∈ T := by
    obtain ⟨f, hf, z, hz, rfl⟩ := ht
    obtain ⟨c, hc, w, hw, he⟩ := step a z ha hz
    obtain ⟨g, hg, hsum⟩ := increment_coeff q hq hexp C f hf c hc
    refine ⟨g, hg, w, hw, ?_⟩
    rw [hsum]
    calc
      _ = (∑ i ∈ C, f i • i) + (a+z) := by abel
      _ = _ := by rw [he]; abel
  let H : AddSubgroup G := {
    carrier := {a | ∀ t ∈ T, a+t ∈ T ∧ -a+t ∈ T}
    zero_mem' := by intro t ht; simpa using And.intro ht ht
    add_mem' := by
      intro a b ha hb t ht
      exact ⟨by simpa [add_assoc] using (ha _ (hb t ht).1).1,
        by simpa [add_assoc, add_comm, add_left_comm] using (ha _ (hb t ht).2).2⟩
    neg_mem' := by
      intro a ha t ht
      simpa using And.intro (ha t ht).2 (ha t ht).1 }
  have hgen : {a : G | ‖a‖ < r} ⊆ (H : Set G) := by
    intro a ha t ht
    exact ⟨stable a ha t ht, stable (-a) (by simpa using ha) t ht⟩
  have hsub : AddSubgroup.closure {a : G | ‖a‖ < r} ≤ H := sInf_le hgen
  intro x hx
  have hT : x ∈ T := by simpa using ((hsub hx) 0 T0).1
  obtain ⟨f, hf, z, hz, rfl⟩ := hT
  have hn (n : ℕ) (i : G) : ‖n • i‖ ≤ (n : ℝ) * ‖i‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
      exact (norm_add_le ..).trans (add_le_add ih le_rfl)
  have hsum : ‖∑ i ∈ C, f i • i‖ ≤ (b : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := calc
    _ ≤ ∑ i ∈ C, ‖f i • i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ C, (((q-1 : ℕ) : ℝ) * (3*r)) := by
      apply Finset.sum_le_sum
      intro i hi
      have hfi := hf i hi
      have hle : f i ≤ q-1 := by omega
      exact (hn ..).trans (mul_le_mul (by exact_mod_cast hle)
        (Finset.mem_filter.mp hi).2.le (norm_nonneg _) (by positivity))
    _ = (C.card : ℝ) * (((q-1 : ℕ) : ℝ) * (3*r)) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  linarith only [norm_add_le (∑ i ∈ C, f i • i) z, hsum, hz]

theorem power_cover {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ C : Finset G, C.card ≤ b^n ∧
      ∀ x : G, ‖x‖ < (2:ℝ)^n*r → ∃ c ∈ C, ‖x-c‖ < r := by
  classical
  induction n with
  | zero =>
    exact ⟨{0}, by simp, fun x hx => ⟨0, by simp, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨A, hA, ha⟩ := ih
    obtain ⟨D, hD, hd⟩ := hc ((2:ℝ)^n*r) (by positivity)
    let T (d : G) := A.image (fun a => d+a)
    refine ⟨D.biUnion T, ?_, ?_⟩
    · calc
        _ ≤ ∑ d ∈ D, (T d).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ D, b^n := Finset.sum_le_sum fun d _ =>
          (Finset.card_image_le : (T d).card ≤ A.card).trans hA
        _ = D.card * b^n := by simp
        _ ≤ b * b^n := Nat.mul_le_mul_right _ hD
        _ = b^(n+1) := by rw [pow_succ, mul_comm]
    · intro x hx
      obtain ⟨d, hdD, hxd⟩ := hd x (by rw [pow_succ] at hx; linarith only [hx])
      obtain ⟨a, haA, hxa⟩ := ha (x-d) hxd
      exact ⟨d+a, Finset.mem_biUnion.mpr ⟨d, hdD, Finset.mem_image.mpr ⟨a, haA, rfl⟩⟩,
        by simpa [sub_sub] using hxa⟩

theorem parent_digits {b : ℕ} (hc : Covers G b) (n : ℕ) (r : ℝ) (hr : 0 < r)
    (H J : AddSubgroup G) (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ < (2:ℝ)^n*r) :
    ∃ p : J → Fin (b^n), ∀ x y : J, p x = p y ↔ (x:G)-(y:G) ∈ H := by
  classical
  obtain ⟨C, hC, cover⟩ := power_cover hc n r hr
  let A (x : G) : Set C := {c | x - (c : G) ∈ H}
  have occupied (x : J) : (A x).Nonempty := by
    obtain ⟨c, hc', hxc⟩ := cover x (hout x x.property)
    exact ⟨⟨c,hc'⟩, hin _ hxc⟩
  let pick (s : Set C) : C :=
    if hs : s.Nonempty then hs.choose else (occupied 0).choose
  let p (x : J) := pick (A x)
  have hp (x : J) : (x : G) - (p x : G) ∈ H := by
    have hs := occupied x
    change pick (A x) ∈ A x
    simpa [pick, hs] using hs.choose_spec
  let tag (c : C) : Fin (b^n) :=
    ⟨(Fintype.equivFin C c).val, (Fintype.equivFin C c).isLt.trans_le (by simpa using hC)⟩
  have htag : Function.Injective tag := by
    intro c d h
    apply (Fintype.equivFin C).injective
    apply Fin.ext
    exact congrArg (fun i : Fin (b^n) => i.val) h
  refine ⟨fun x => tag (p x), fun x y => ⟨?_, ?_⟩⟩
  · intro he
    have hx := hp x
    rw [htag he] at hx
    convert H.sub_mem hx (hp y) using 1 <;> abel
  · intro hxy
    apply congrArg tag
    apply congrArg pick
    ext c
    change (x:G) - (c : G) ∈ H ↔ (y:G) - (c : G) ∈ H
    constructor
    · intro h
      convert H.sub_mem h hxy using 1 <;> abel
    · intro h
      convert H.add_mem hxy h using 1 <;> abel

def ChartAt (H : AddSubgroup G) (E : Type*) [NormedAddCommGroup E] (r K : ℝ) : Prop :=
  ∃ f : H → E, ∀ x y : H,
    ‖(x : G) - (y : G)‖ ≤ 2*K*‖f x-f y‖ ∧
    ‖f x-f y‖ ≤ 4*‖(x : G) - (y : G)‖ ∧ ‖f x-f y‖ ≤ r

theorem simplex_tags (k : ℕ) (r : ℝ) (hr : 0 < r) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin k),
      ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r := by
  let e := EuclideanSpace.basisFun (Fin k) ℝ
  refine ⟨fun i => (3*r / Real.sqrt 2) • e i, ?_⟩
  intro i j hij
  have hi : ‖e i‖ = 1 := e.orthonormal.1 i
  have hj : ‖e j‖ = 1 := e.orthonormal.1 j
  have ho : inner ℝ (e i) (e j) = 0 := e.orthonormal.2 hij
  have hs : ‖e i-e j‖^2 = 2 := by
    rw [norm_sub_sq_real, hi, hj, ho]
    norm_num
  have hlen : ‖e i-e j‖ = Real.sqrt 2 := by
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  rw [← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ 3*r / Real.sqrt 2), hlen]
  exact div_mul_cancel₀ _ (by positivity)

theorem enlarge {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (H J : AddSubgroup G) {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ ≤ K*(4*r))
    (p : J → Fin k) (hp : ∀ x y : J, p x = p y ↔ (x:G)-(y:G) ∈ H)
    (v : Fin k → E) (hv : ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r)
    (prev : ChartAt H E r K) : ChartAt J E (4*r) K := by
  classical
  obtain ⟨f,hf⟩ := prev
  let rep (i : Fin k) : J := if h : ∃ x : J, p x = i then h.choose else 0
  have tag (x : J) : p (rep (p x)) = p x := by
    have h : ∃ y : J, p y = p x := ⟨x,rfl⟩
    simpa only [rep, dif_pos h] using h.choose_spec
  let loc (x : J) : H := ⟨(x:G) - (rep (p x) : G), (hp x _).mp (tag x).symm⟩
  refine ⟨fun x => v (p x) + f (loc x), ?_⟩
  intro x y
  have he : v (p x) + f (loc x) - (v (p y) + f (loc y)) =
      (v (p x) - v (p y)) + (f (loc x) - f (loc y)) := by abel
  rw [he]
  obtain ⟨lo,up,diam⟩ := hf (loc x) (loc y)
  by_cases h : p x = p y
  · rw [h, sub_self, zero_add]
    have hsub : (loc x : G) - (loc y : G) = (x:G) - (y:G) := by
      change ((x:G) - (rep (p x) : G)) - ((y:G) - (rep (p y) : G)) = _
      rw [h]
      abel
    rw [hsub] at lo up
    exact ⟨lo, up, by linarith only [diam,hr]⟩
  · have hd : r ≤ ‖(x:G)-(y:G)‖ :=
      le_of_not_gt fun hlt => h ((hp x y).mpr (hin _ hlt))
    let a := v (p x) - v (p y)
    let z := f (loc x) - f (loc y)
    have hl : ‖a‖ ≤ ‖a+z‖+‖z‖ := by simpa using norm_sub_le (a+z) z
    have hu := norm_add_le a z
    have hz : ‖z‖ ≤ r := diam
    have ha : ‖a‖ = 3*r := hv _ _ h
    have low : 2*r ≤ ‖a+z‖ := by linarith only [hl,hz,ha]
    have high : ‖a+z‖ ≤ 4*r := by linarith only [hu,hz,ha]
    have hg := hout _ (J.sub_mem x.property y.property)
    change ‖(x:G)-(y:G)‖ ≤ 2*K*‖a+z‖ ∧ ‖a+z‖ ≤ 4*‖(x:G)-(y:G)‖ ∧ ‖a+z‖ ≤ 4*r
    exact ⟨by linarith only [hg, mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*K)],
      by linarith only [hd,high], high⟩

theorem finite_norm_window [Finite G] :
    ∃ t M : ℝ, 0 < t ∧ (∀ x : G, ‖x‖ < t → x = 0) ∧ ∀ x : G, ‖x‖ ≤ M := by
  classical
  letI := Fintype.ofFinite G
  have aux (A : Finset G) : ∃ t M : ℝ, 0 < t ∧
      (∀ x ∈ A, ‖x‖ < t → x = 0) ∧ ∀ x ∈ A, ‖x‖ ≤ M := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,0,by norm_num,by simp,by simp⟩
    | insert x A hx ih =>
      obtain ⟨t,M,ht,hs,hb⟩ := ih
      let w : ℝ := if x = 0 then 1 else ‖x‖
      have hw : 0 < w := by by_cases h : x=0 <;> simp [w,h,norm_pos_iff]
      refine ⟨min t w, max M ‖x‖, lt_min ht hw, ?_, ?_⟩
      · intro y hy hy'
        rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          by_contra hn
          have hxw := hy'.trans_le (min_le_right t w)
          simpa [w,hn] using hxw
        · exact hs _ hy (hy'.trans_le (min_le_left ..))
      · intro y hy
        rcases Finset.mem_insert.mp hy with he | hy
        · subst y
          exact le_max_right ..
        · exact (hb _ hy).trans (le_max_left ..)
  obtain ⟨t,M,ht,hs,hb⟩ := aux Finset.univ
  exact ⟨t,M,ht,fun x => hs x (Finset.mem_univ _),fun x => hb x (Finset.mem_univ _)⟩

theorem chart_from_filtration [Finite G] (k : ℕ) (K : ℝ) (hK : 0 < K)
    (H : ℝ → AddSubgroup G)
    (hin : ∀ r : ℝ, 0 < r → ∀ x : G, ‖x‖ < r → x ∈ H r)
    (hout : ∀ r : ℝ, 0 < r → ∀ x ∈ H r, ‖x‖ < K*r)
    (digits : ∀ r : ℝ, 0 < r → ∃ p : H (4*r) → Fin k,
      ∀ x y : H (4*r), p x = p y ↔ (x:G)-(y:G) ∈ H r) :
    ∃ f : G → EuclideanSpace ℝ (Fin k), ∀ x y : G,
      ‖x-y‖ ≤ 2*K*‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  obtain ⟨t,M,ht,hs,hb⟩ := finite_norm_window (G := G)
  let r := t / K
  have hr : 0 < r := div_pos ht hK
  have hKr : K*r = t := by dsimp [r]; field_simp
  have base (x : H r) : (x:G) = 0 := hs _ (by simpa only [hKr] using hout r hr x x.property)
  have charts (n : ℕ) : ChartAt (H ((4:ℝ)^n*r)) (EuclideanSpace ℝ (Fin k)) ((4:ℝ)^n*r) K := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul]
      refine ⟨fun _ => 0, ?_⟩
      intro x y
      simp [base x, base y, hr.le]
    | succ n ih =>
      let s := (4:ℝ)^n*r
      have hs' : 0 < s := by dsimp [s]; positivity
      have he : (4:ℝ)^(n+1)*r = 4*s := by rw [pow_succ]; dsimp [s]; ring
      rw [he]
      obtain ⟨p,hp⟩ := digits s hs'
      obtain ⟨v,hv⟩ := simplex_tags k s hs'
      exact enlarge (H s) (H (4*s)) hs' hK.le (hin s hs')
        (fun x hx => (hout (4*s) (by positivity) x hx).le) p hp v hv ih
  obtain ⟨n,hn⟩ : ∃ n : ℕ, M/r < (4:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
  have hall (x : G) : x ∈ H ((4:ℝ)^n*r) :=
    hin _ (by positivity) x ((hb x).trans_lt ((div_lt_iff₀ hr).mp hn))
  obtain ⟨f,hf⟩ := charts n
  refine ⟨fun x => f ⟨x,hall x⟩, fun x y => ?_⟩
  obtain ⟨lo,up,_⟩ := hf ⟨x,hall x⟩ ⟨y,hall y⟩
  exact ⟨lo,up⟩

theorem finite_group_chart [Finite G] {b q n : ℕ} (hc : Covers G b)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (hn : 4 * orbitK b q ≤ (2:ℝ)^n) :
    ∃ f : G → EuclideanSpace ℝ (Fin (b^n)), ∀ x y : G,
      ‖x-y‖ ≤ 2 * orbitK b q * ‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  let H (r : ℝ) : AddSubgroup G := AddSubgroup.closure {a : G | ‖a‖ < r}
  have hin (r : ℝ) (_ : 0 < r) (x : G) (hx : ‖x‖ < r) : x ∈ H r :=
    AddSubgroup.subset_closure hx
  have hout (r : ℝ) (hr : 0 < r) (x : G) (hx : x ∈ H r) : ‖x‖ < orbitK b q * r :=
    ball_closure_bound hc hq hexp r hr x hx
  apply chart_from_filtration (b^n) (orbitK b q) (by unfold orbitK; positivity) H hin hout
  intro r hr
  apply parent_digits hc n r hr (H r) (H (4*r)) (hin r hr)
  intro x hx
  calc
    ‖x‖ < orbitK b q * (4*r) := hout _ (by positivity) x hx
    _ = (4 * orbitK b q) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hn hr.le

theorem finite_orbit_embedding [Finite G] {S : Set RealL2} {b q n : ℕ}
    (hd : DoublingAtMost S b) (e : G ≃ S)
    (he : ∀ x y : G, dist (e x) (e y) = dist x y)
    (hq : 0 < q) (hexp : ∀ x : G, q • x = 0) (hn : 4 * orbitK b q ≤ (2:ℝ)^n) :
    AdmitsBiLipschitzEmbedding S (b^n) := by
  classical
  have hc : Covers G b := by
    intro r hr
    obtain ⟨C,hC,hcover⟩ := hd (e 0) (2*r) (by positivity)
    refine ⟨C.image e.symm, Finset.card_image_le.trans hC, ?_⟩
    intro x hx
    obtain ⟨c,hc',hxc⟩ := hcover (e x) (by simpa only [he, dist_zero_right] using hx)
    refine ⟨e.symm c, Finset.mem_image.mpr ⟨c,hc',rfl⟩, ?_⟩
    have hx' : ‖x-e.symm c‖ = dist (e x) c := by
      simpa only [Equiv.apply_symm_apply, dist_eq_norm] using (he x (e.symm c)).symm
    rw [hx']
    linarith only [hxc]
  obtain ⟨f,hf⟩ := finite_group_chart hc hq hexp hn
  let K := orbitK b q
  have hK1 : 1 ≤ K := by
    dsimp [K,orbitK]
    exact le_add_of_nonneg_right (by positivity)
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  refine ⟨fun x => f (e.symm x), 1/(2*K), by positivity, 8*K, by linarith, ?_⟩
  intro x y
  obtain ⟨lo,up⟩ := hf (e.symm x) (e.symm y)
  have hxy : dist x y = ‖e.symm x - e.symm y‖ := by
    simpa only [Equiv.apply_symm_apply, dist_eq_norm] using he (e.symm x) (e.symm y)
  have hscale : 8*K*(1/(2*K)) = 4 := by field_simp [ne_of_gt hK] <;> ring
  rw [hxy, hscale, dist_eq_norm]
  constructor
  · change ‖e.symm x - e.symm y‖ ≤ 2*K*‖f (e.symm x)-f (e.symm y)‖ at lo
    calc
      _ = ‖e.symm x - e.symm y‖ / (2*K) := by ring
      _ ≤ _ := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith only [lo])
  · exact up

end AbelianOrbit
```
