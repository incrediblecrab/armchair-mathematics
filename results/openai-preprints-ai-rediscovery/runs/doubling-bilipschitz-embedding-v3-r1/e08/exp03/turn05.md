```lean
namespace OrbitExhaustion

variable {G : Type*} [NormedAddCommGroup G]

private theorem compact_realize {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    (C : I → Set X) (hc : ∀ i, IsClosed (C i))
    (hf : ∀ A : Finset I, ∃ x : X, ∀ i ∈ A, x ∈ C i) :
    ∃ x : X, ∀ i, x ∈ C i := by
  classical
  by_contra hn
  have cover : (Set.univ : Set X) ⊆ ⋃ i, (C i)ᶜ := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_contra h
    apply hn
    refine ⟨x, fun i => ?_⟩
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover
    (fun i => (C i)ᶜ) (fun i => (hc i).isOpen_compl) cover
  obtain ⟨x,hx⟩ := hf A
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ x))
  obtain ⟨hm,hb⟩ := Set.mem_iUnion.mp hi
  exact hb (hx i hm)

private theorem test_window (A : Finset (G × G)) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ p ∈ A, ‖p.1‖ ≤ M ∧ ‖p.2‖ ≤ M ∧
      (p.1 ≠ p.2 → δ ≤ ‖p.1 - p.2‖) := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1,0,by norm_num,by simp⟩
  | insert p A _ ih =>
    obtain ⟨δ,M,hδ,h⟩ := ih
    let u : ℝ := if p.1 = p.2 then 1 else ‖p.1-p.2‖
    have hu : 0 < u := by
      by_cases he : p.1 = p.2
      · simp [u,he]
      · simpa only [u,if_neg he] using (norm_pos_iff.mpr (sub_ne_zero.mpr he))
    refine ⟨min δ u, max M (max ‖p.1‖ ‖p.2‖), lt_min hδ hu, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with he | hi
    · subst i
      refine ⟨(le_max_left ..).trans (le_max_right ..),
        (le_max_right ..).trans (le_max_right ..), fun hne => ?_⟩
      simpa only [u,if_neg hne] using (min_le_right δ u)
    · obtain ⟨h1,h2,h3⟩ := h i hi
      exact ⟨h1.trans (le_max_left ..), h2.trans (le_max_left ..),
        fun hne => (min_le_left ..).trans (h3 hne)⟩

private def WindowChart (J : AddSubgroup G) (E : Type*) [NormedAddCommGroup E]
    (δ r K : ℝ) : Prop :=
  ∃ f : J → E, ∀ x y : J,
    (δ ≤ ‖(x:G)-(y:G)‖ → ‖(x:G)-(y:G)‖ ≤ 2*K*‖f x-f y‖) ∧
    ‖f x-f y‖ ≤ 4*‖(x:G)-(y:G)‖ ∧ ‖f x-f y‖ ≤ r

private theorem grow {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (H J : AddSubgroup G) {δ r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K)
    (hin : ∀ x : G, ‖x‖ < r → x ∈ H)
    (hout : ∀ x ∈ J, ‖x‖ ≤ K*(4*r))
    (p : J → Fin k) (hp : ∀ x y : J, p x = p y ↔ (x:G)-(y:G) ∈ H)
    (v : Fin k → E) (hv : ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r)
    (prev : WindowChart H E δ r K) : WindowChart J E δ (4*r) K := by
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
    exact ⟨lo,up,by linarith only [diam,hr]⟩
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
    change (_ → ‖(x:G)-(y:G)‖ ≤ 2*K*‖a+z‖) ∧ ‖a+z‖ ≤ 4*‖(x:G)-(y:G)‖ ∧ ‖a+z‖ ≤ 4*r
    exact ⟨fun _ => by
      linarith only [hg, mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ 2*K)],
      by linarith only [hd,high], high⟩

theorem global_chart_from_filtration (k : ℕ) (K : ℝ) (hK : 0 < K)
    (H : ℝ → AddSubgroup G)
    (hin : ∀ r : ℝ, 0 < r → ∀ x : G, ‖x‖ < r → x ∈ H r)
    (hout : ∀ r : ℝ, 0 < r → ∀ x ∈ H r, ‖x‖ < K*r)
    (digits : ∀ r : ℝ, 0 < r → ∃ p : H (4*r) → Fin k,
      ∀ x y : H (4*r), p x = p y ↔ (x:G)-(y:G) ∈ H r)
    (simplex : ∀ r : ℝ, 0 < r → ∃ v : Fin k → EuclideanSpace ℝ (Fin k),
      ∀ i j, i ≠ j → ‖v i-v j‖ = 3*r) :
    ∃ f : G → EuclideanSpace ℝ (Fin k), ∀ x y : G,
      ‖x-y‖ ≤ 2*K*‖f x-f y‖ ∧ ‖f x-f y‖ ≤ 4*‖x-y‖ := by
  classical
  let E := EuclideanSpace ℝ (Fin k)
  let B (x : G) : Set E := Metric.closedBall 0 (4*‖x‖)
  let Z := (x : G) → ↥(B x)
  letI (x : G) : CompactSpace (B x) := by
    change CompactSpace (Metric.closedBall (0:E) (4*‖x‖))
    first
    | infer_instance
    | exact isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let C (p : G × G) : Set Z := {F |
    ‖p.1-p.2‖ ≤ 2*K*‖(F p.1 : E)-(F p.2 : E)‖ ∧
      ‖(F p.1 : E)-(F p.2 : E)‖ ≤ 4*‖p.1-p.2‖}
  have closed (p : G × G) : IsClosed (C p) := by
    have ev (x : G) : Continuous (fun F : Z => (F x : E)) :=
      continuous_subtype_val.comp (continuous_apply x)
    have h := ((ev p.1).sub (ev p.2)).norm
    exact (isClosed_le continuous_const (continuous_const.mul h)).inter
      (isClosed_le h continuous_const)
  have feasible (A : Finset (G × G)) : ∃ F : Z, ∀ p ∈ A, F ∈ C p := by
    obtain ⟨δ,M,hδ,win⟩ := test_window A
    let r := δ / K
    have hr : 0 < r := div_pos hδ hK
    have hKr : K*r = δ := by dsimp [r]; field_simp
    have charts (n : ℕ) : WindowChart (H ((4:ℝ)^n*r)) E δ ((4:ℝ)^n*r) K := by
      induction n with
      | zero =>
        simp only [pow_zero,one_mul]
        refine ⟨fun _ => 0, fun x y => ?_⟩
        have hxy := hout r hr _ ((H r).sub_mem x.property y.property)
        rw [hKr] at hxy
        refine ⟨fun h => False.elim ((not_le_of_gt hxy) h), ?_, ?_⟩ <;>
          simp [hr.le] <;> positivity
      | succ n ih =>
        let s := (4:ℝ)^n*r
        have hs : 0 < s := by dsimp [s]; positivity
        have he : (4:ℝ)^(n+1)*r = 4*s := by rw [pow_succ]; dsimp [s]; ring
        rw [he]
        obtain ⟨p,hp⟩ := digits s hs
        obtain ⟨v,hv⟩ := simplex s hs
        exact grow (H s) (H (4*s)) hs hK.le (hin s hs)
          (fun x hx => (hout (4*s) (by positivity) x hx).le) p hp v hv ih
    obtain ⟨n,hn⟩ : ∃ n : ℕ, M/r < (4:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
    let R := (4:ℝ)^n*r
    have inside (x : G) (hx : ‖x‖ ≤ M) : x ∈ H R :=
      hin R (by dsimp [R]; positivity) x (hx.trans_lt ((div_lt_iff₀ hr).mp hn))
    obtain ⟨f,hf⟩ := charts n
    let f₀ (x : H R) : E := f x - f 0
    have bound (x : H R) : ‖f₀ x‖ ≤ 4*‖(x:G)‖ := by simpa [f₀] using (hf x 0).2.1
    let extf (x : G) : E := if hx : x ∈ H R then f₀ ⟨x,hx⟩ else 0
    have hb (x : G) : ‖extf x‖ ≤ 4*‖x‖ := by
      by_cases hx : x ∈ H R
      · simpa only [extf,dif_pos hx] using bound ⟨x,hx⟩
      · simp only [extf,dif_neg hx,norm_zero]; positivity
    let F (x : G) : B x := ⟨extf x,by
      simpa only [B,Metric.mem_closedBall,dist_zero_right] using hb x⟩
    refine ⟨F, ?_⟩
    intro p hp
    obtain ⟨h1,h2,hd⟩ := win p hp
    let x : H R := ⟨p.1,inside _ h1⟩
    let y : H R := ⟨p.2,inside _ h2⟩
    have he : extf p.1 - extf p.2 = f x - f y := by
      simp only [extf,dif_pos (inside _ h1),dif_pos (inside _ h2),f₀,x,y] <;> abel
    change ‖p.1-p.2‖ ≤ 2*K*‖extf p.1-extf p.2‖ ∧ ‖extf p.1-extf p.2‖ ≤ 4*‖p.1-p.2‖
    rw [he]
    obtain ⟨lo,up,_⟩ := hf x y
    refine ⟨?_,up⟩
    by_cases h : p.1 = p.2
    · rw [h,sub_self,norm_zero]; positivity
    · exact lo (hd h)
  obtain ⟨F,hF⟩ := compact_realize C closed feasible
  exact ⟨fun x => (F x : E), fun x y => hF (x,y)⟩

end OrbitExhaustion
```
