```lean
namespace AbelianChart

variable {G : Type*} [NormedAddCommGroup G]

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

end AbelianChart
```
