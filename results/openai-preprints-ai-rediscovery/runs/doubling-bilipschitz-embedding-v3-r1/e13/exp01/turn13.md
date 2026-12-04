```lean
namespace BoxVertexChart

-- The only net input is the constant-radius specialization of colored_radius_net:
-- take r = R/4, Q = 32, m = 12. This gives J = Fin (b^12+1).
def ScaleNets (X J : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : Finset X, ∃ col : X → J,
    (∀ x, ∃ c ∈ C, dist x c ≤ R/2) ∧
    ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e → 8*R ≤ dist c e

theorem single {X J : Type*} [PseudoMetricSpace X]
    (tri : ∀ x y z : X, dist x z ^ 2 ≤ dist x y ^ 2 + dist y z ^ 2)
    (nets : ScaleNets X J) (R : ℝ) (hR : 0 < R) :
    ∃ G : J → X → ℝ,
      (∀ j x, 0 ≤ G j x ∧ G j x ≤ R) ∧
      (∀ j x y, |G j x-G j y| ≤ dist x y^2/R) ∧
      ∀ x y, 2*R ≤ dist x y → dist x y ≤ 4*R →
        ∃ j, 3*R/4 ≤ |G j x-G j y| := by
  classical
  obtain ⟨C,col,cover,sep⟩ := nets R hR
  let V (j : J) (x : X) : Set ℝ :=
    {z | z = R ∨ ∃ c ∈ C, col c = j ∧ z = dist x c^2/R}
  have ne (j : J) (x : X) : (V j x).Nonempty := ⟨R, Or.inl rfl⟩
  have pos (j : J) (x : X) (z : ℝ) (hz : z ∈ V j x) : 0 ≤ z := by
    rcases hz with h | ⟨c, _, _, h⟩
    · exact h ▸ hR.le
    · rw [h]; positivity
  have bd (j : J) (x : X) : BddBelow (V j x) := ⟨0, fun z hz => pos j x z hz⟩
  let G (j : J) (x : X) := sInf (V j x)
  have cap (j : J) (x : X) : G j x ≤ R := csInf_le (bd j x) (Or.inl rfl)
  have upper (j : J) (x c : X) (hc : c ∈ C) (he : col c = j) :
      G j x ≤ dist x c^2/R := csInf_le (bd j x) (Or.inr ⟨c,hc,he,rfl⟩)
  have lower (j : J) (x : X) (L : ℝ) (hl : L ≤ R)
      (hc : ∀ c ∈ C, col c = j → L ≤ dist x c^2/R) : L ≤ G j x := by
    apply le_csInf (ne j x)
    rintro z (h | ⟨c, hC, he, h⟩)
    · rwa [h]
    · rw [h]; exact hc c hC he
  have one (j : J) (x y : X) : G j x - dist x y^2/R ≤ G j y := by
    refine lower j y _ ?_ ?_
    · linarith only [cap j x, div_nonneg (sq_nonneg (dist x y)) hR.le]
    · intro c hc he
      have t := div_le_div_of_nonneg_right (tri x y c) hR.le
      rw [add_div] at t
      linarith only [upper j x c hc he, t]
  refine ⟨G, fun j x => ⟨le_csInf (ne j x) (pos j x), cap j x⟩, ?_, ?_⟩
  · intro j x y
    have H := one j y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith only [H], by linarith only [one j x y]⟩
  · intro x y hlo hhi
    obtain ⟨c,hC,hc⟩ := cover x
    have small : G (col c) x ≤ R/4 := by
      apply (upper (col c) x c hC rfl).trans
      apply (div_le_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ dist_nonneg hc 2]
    have far (e : X) (heC : e ∈ C) (he : col e = col c) : R ≤ dist y e := by
      by_cases h : c = e
      · subst e
        have t := dist_triangle x c y
        rw [dist_comm c y] at t
        linarith only [t,hlo,hc,hR]
      · have t := dist_triangle c x e
        rw [dist_comm c x] at t
        linarith only [sep c hC e heC h he.symm,t,dist_triangle x y e,hc,hhi,hR]
    have sat : R ≤ G (col c) y := by
      refine lower _ _ _ le_rfl ?_
      intro e heC he
      apply (le_div_iff₀ hR).mpr
      nlinarith only [pow_le_pow_left₀ hR.le (far e heC he) 2]
    exact ⟨col c, by linarith only [small,sat,neg_abs_le (G (col c) x-G (col c) y)]⟩

private theorem scale_sum (h s : ℕ → ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hp : ∀ i, 0 < h i) (step : ∀ i, 64*h i ≤ h (i+1))
    (osc : ∀ i, |s (i+1)-s i| ≤ h i) (smooth : ∀ i, |s (i+1)-s i| ≤ d^2/h i)
    (n : ℕ) :
    |s n-s 0| ≤ 3*d ∧ ∀ m < n, d ≤ 4*h m → 3*h m/4 ≤ |s (m+1)-s m| →
      d ≤ 12*|s n-s 0| := by
  have tri (a b c : ℝ) : |a-c| ≤ |a-b|+|b-c| := by
    calc
      |a-c| = |(a-b)+(b-c)| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le ..
  have preBound (m : ℕ) : 63*|s m-s 0| ≤ h m := by
    induction m with
    | zero => simpa using (hp 0).le
    | succ m ih => linarith only [tri (s (m+1)) (s m) (s 0), osc m, ih, step m]
  have debt (i : ℕ) : 64*(d^2/h (i+1)) ≤ d^2/h i := by
    rw [← mul_div_assoc, div_le_div_iff₀ (hp (i+1)) (hp i)]
    nlinarith only [mul_le_mul_of_nonneg_left (step i) (sq_nonneg d)]
  have tailBound (m k : ℕ) (hm : m ≤ k) :
      63*|s k-s m| ≤ 64*(d^2/h m-d^2/h k) := by
    induction k with
    | zero =>
      have he : m = 0 := by omega
      simp [he]
    | succ k ih =>
      by_cases hmk : m ≤ k
      · linarith only [tri (s (k+1)) (s k) (s m), ih hmk, smooth k, debt k]
      · have he : m = k+1 := by omega
        simp [he]
  have cut (k : ℕ) : ∃ m ≤ k,
      (m = 0 ∨ ∃ l, m = l+1 ∧ h l ≤ d) ∧ (m = k ∨ d ≤ h m) := by
    induction k with
    | zero => exact ⟨0, le_rfl, Or.inl rfl, Or.inl rfl⟩
    | succ k ih =>
      by_cases hh : h k ≤ d
      · exact ⟨k+1, le_rfl, Or.inr ⟨k,rfl,hh⟩, Or.inl rfl⟩
      · obtain ⟨m,hm,hl,hr⟩ := ih
        refine ⟨m, Nat.le_succ_of_le hm, hl, Or.inr ?_⟩
        rcases hr with he | hdm
        · rw [he]; exact le_of_not_ge hh
        · exact hdm
  have nn (k : ℕ) : 0 ≤ d^2/h k := div_nonneg (sq_nonneg d) (hp k).le
  constructor
  · obtain ⟨m,hm,hl,hr⟩ := cut n
    have fine : 63*|s m-s 0| ≤ 64*d := by
      rcases hl with he | ⟨l,he,hl⟩
      · simpa [he] using (show 0 ≤ 64*d by positivity)
      · rw [he]
        linarith only [tri (s (l+1)) (s l) (s 0), preBound l, osc l, hl]
    rcases hr with he | hdm
    · rw [he] at fine; linarith only [fine,hd]
    · have hcap : d^2/h m ≤ d := by
        apply (div_le_iff₀ (hp m)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hdm hd]
      linarith only [tri (s n) (s m) (s 0), fine, tailBound m n hm, hcap, nn n, hd]
  · intro m hm hhi hgain
    have hcap : d^2/h m ≤ 16*h m := by
      apply (div_le_iff₀ (hp m)).mpr
      nlinarith only [pow_le_pow_left₀ hd hhi 2]
    have A := tri (s (m+1)) (s n) (s m)
    have B := tri (s n) (s 0) (s m)
    rw [abs_sub_comm (s (m+1)) (s n)] at A
    rw [abs_sub_comm (s 0) (s m)] at B
    linarith only [A,B,hgain,tailBound (m+1) n hm,debt m,preBound m,hcap,nn n,hhi,(hp m).le]

private theorem windows {X : Type*} [PseudoMetricSpace X] [Fintype X] :
    ∃ a : ℝ, 0 < a ∧ ∃ n : ℕ, ∀ x y : X, 0 < dist x y →
      ∃ k < n, 2*((2:ℝ)^k*a) ≤ dist x y ∧ dist x y ≤ 4*((2:ℝ)^k*a) := by
  classical
  let D := (Finset.univ.image (fun z : X × X => dist z.1 z.2)).filter (0 < ·)
  have memD (x y : X) (hd : 0 < dist x y) : dist x y ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y), Finset.mem_univ _,rfl⟩,hd⟩
  by_cases hn : D.Nonempty
  · let a := D.min' hn
    let M := D.max' hn
    have ha : 0 < a := (Finset.mem_filter.mp (D.min'_mem hn)).2
    obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (M/a) (by norm_num : (1:ℝ) < 2)
    have hmax : M ≤ (2:ℝ)^n*a := ((div_lt_iff₀ ha).mp hn').le
    have bracket (d : ℝ) (had : a ≤ d) (m : ℕ) (hup : d ≤ (2:ℝ)^m*a) :
        ∃ k ≤ m, (2:ℝ)^k*a ≤ d ∧ d ≤ 2*((2:ℝ)^k*a) := by
      induction m with
      | zero =>
        refine ⟨0, le_rfl, by simpa using had, ?_⟩
        simp only [pow_zero, one_mul] at hup ⊢
        linarith only [ha,hup]
      | succ m ih =>
        by_cases H : d ≤ (2:ℝ)^m*a
        · obtain ⟨k,hk,hl,hr⟩ := ih H
          exact ⟨k,Nat.le_succ_of_le hk,hl,hr⟩
        · refine ⟨m,Nat.le_succ m,le_of_not_ge H,?_⟩
          rw [pow_succ] at hup
          linarith only [hup]
    refine ⟨a/2, by positivity, n+1, ?_⟩
    intro x y hd
    have hm := memD x y hd
    obtain ⟨k,hk,hl,hr⟩ := bracket (dist x y) (Finset.min'_le D _ hm) n
      ((Finset.le_max' D _ hm).trans hmax)
    exact ⟨k,Nat.lt_succ_of_le hk,by linarith only [hl],by linarith only [hr]⟩
  · exact ⟨1,by norm_num,0,fun x y hd => (hn ⟨_,memD x y hd⟩).elim⟩

theorem finite_vertex_chart {X J : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty J]
    (tri : ∀ x y z : X, dist x z^2 ≤ dist x y^2+dist y z^2) (nets : ScaleNets X J) :
    ∃ f : Fin 6 × J → X → ℝ,
      (∀ c x y, |f c x-f c y| ≤ dist x y) ∧
      ∀ x y, ∃ c, dist x y ≤ 36*|f c x-f c y| := by
  classical
  obtain ⟨a,ha,n,cover⟩ := windows (X := X)
  let h (k : ℕ) := (2:ℝ)^k*a
  have hp (k : ℕ) : 0 < h k := by dsimp [h]; positivity
  choose G rangeG smooth detect using fun k => single tri nets (h k) (hp k)
  let F (c : Fin 6 × J) (x : X) (m : ℕ) :=
    ∑ i ∈ Finset.range m, G (6*i+c.1.val) c.2 x
  have fzero (c : Fin 6 × J) (x : X) : F c x 0 = 0 := by simp [F]
  have incr (c : Fin 6 × J) (x y : X) (i : ℕ) :
      F c x (i+1)-F c y (i+1)-(F c x i-F c y i) =
        G (6*i+c.1.val) c.2 x-G (6*i+c.1.val) c.2 y := by
    simp only [F,Finset.sum_range_succ]; ring
  have osc (k : ℕ) (j : J) (x y : X) : |G k j x-G k j y| ≤ h k := by
    apply abs_le.mpr
    constructor <;> linarith only [(rangeG k j x).1,(rangeG k j x).2,
      (rangeG k j y).1,(rangeG k j y).2]
  have est (c : Fin 6 × J) (x y : X) :
      |F c x n-F c y n| ≤ 3*dist x y ∧
      ∀ m < n, dist x y ≤ 4*h (6*m+c.1.val) →
        3*h (6*m+c.1.val)/4 ≤ |G (6*m+c.1.val) c.2 x-G (6*m+c.1.val) c.2 y| →
        dist x y ≤ 12*|F c x n-F c y n| := by
    have H := scale_sum (fun i => h (6*i+c.1.val)) (fun i => F c x i-F c y i)
      (dist x y) dist_nonneg (fun _ => hp _)
      (fun i => by
        change 64*h (6*i+c.1.val) ≤ h (6*(i+1)+c.1.val)
        rw [show 6*(i+1)+c.1.val = (6*i+c.1.val)+6 by omega]
        dsimp only [h]
        rw [pow_add]
        norm_num <;> ring_nf <;> rfl)
      (fun i => (incr c x y i) ▸ osc _ _ x y)
      (fun i => (incr c x y i) ▸ smooth _ _ x y) n
    simpa only [fzero,sub_self,sub_zero,incr] using H
  refine ⟨fun c x => F c x n/3, ?_, ?_⟩
  · intro c x y
    rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [(est c x y).1]
  · intro x y
    by_cases hpos : 0 < dist x y
    · obtain ⟨k,hk,hlo,hhi⟩ := cover x y hpos
      obtain ⟨j,hj⟩ := detect k x y hlo hhi
      let c : Fin 6 × J := (⟨k%6,Nat.mod_lt _ (by decide)⟩,j)
      have he : 6*(k/6)+c.1.val = k := by dsimp [c]; omega
      have H := (est c x y).2 (k/6) (by omega) (by rw [he]; exact hhi)
        (by rw [he]; exact hj)
      refine ⟨c,?_⟩
      rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 3)]
      linarith only [H]
    · refine ⟨(0,Classical.arbitrary J), (le_of_not_gt hpos).trans ?_⟩
      positivity

end BoxVertexChart
```
