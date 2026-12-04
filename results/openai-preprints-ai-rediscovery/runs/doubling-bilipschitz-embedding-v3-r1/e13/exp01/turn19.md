```lean
namespace BoxFaces

noncomputable section

abbrev Ax {n : ℕ} (w v : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => v i ≠ 0 ∧ v i ≠ w i)

@[simp] theorem mem_ax {n : ℕ} {w v : Fin n → ℝ} {i : Fin n} :
    i ∈ Ax w v ↔ v i ≠ 0 ∧ v i ≠ w i := by simp [Ax]

def Chart (X I : Type*) [PseudoMetricSpace X] (K : ℝ) : Prop :=
  ∃ g : I → X → ℝ, (∀ i x y, |g i x-g i y| ≤ dist x y) ∧
    ∀ x y, ∃ i, dist x y ≤ K*|g i x-g i y|

def Pack (X : Type*) [PseudoMetricSpace X] (b : ℕ) : Prop :=
  ∀ (m : ℕ) (x : X) (t : ℝ), 0 < t → ∀ A : Finset X,
    (∀ y ∈ A, dist y x < (2:ℝ)^m*t) →
    (∀ y ∈ A, ∀ z ∈ A, y ≠ z → 2*t ≤ dist y z) → A.card ≤ b^m

def PinClosed {X : Type*} {n : ℕ} (v : X → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ x i, i ∈ Ax w (v x) → ∀ t : ℝ, t = 0 ∨ t = w i →
    ∃ z, v z = Function.update (v x) i t

def Chord {X : Type*} [PseudoMetricSpace X] {n : ℕ} (v : X → Fin n → ℝ) : Prop :=
  ∀ x y, dist x y^2 = ∑ k, (v x k-v y k)^2

def Nets (X J : Type*) [PseudoMetricSpace X] (Q : ℝ) : Prop :=
  ∀ r : X → ℝ, (∀ x, 0 ≤ r x) → (∀ x y, 128*|r x-r y| ≤ dist x y) →
    ∃ C : Finset X, (∀ c ∈ C, 0 < r c) ∧
      (∀ x, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x) ∧
      ∃ col : X → J, ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e →
        Q*min (r c) (r e) ≤ dist c e

def BallChart {X : Type*} [PseudoMetricSpace X] (L : Type*) (c : X) (h K : ℝ) : Prop :=
  ∃ F : L → X → ℝ,
    (∀ l x y, dist x c < h → dist y c < h → |F l x-F l y| ≤ dist x y) ∧
    ∀ x y, dist x c < h → dist y c < h → ∃ l, dist x y ≤ K*|F l x-F l y|

abbrev Ix (I J L : Type*) := Unit ⊕ (I ⊕ (J ⊕ (J × L)))

open Classical in
theorem finite_color {X : Type*} (R : X → X → Prop)
    (sym : ∀ x y, R x y → R y x) (N : ℕ) (A : Finset X)
    (deg : ∀ x ∈ A, (A.filter (R x)).card ≤ N) :
    ∃ f : X → Fin (N+1), ∀ x ∈ A, ∀ y ∈ A, x ≠ y → R x y → f x ≠ f y := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert x A hx ih =>
    have mono (y : X) : (A.filter (R y)).card ≤ ((insert x A).filter (R y)).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hz, hR⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hz, hR⟩
    obtain ⟨f, hf⟩ := ih (fun y hy => (mono y).trans (deg y (Finset.mem_insert_of_mem hy)))
    let bad := (A.filter (R x)).image f
    have hcard : bad.card ≤ N :=
      Finset.card_image_le.trans ((mono x).trans (deg x (Finset.mem_insert_self ..)))
    have spare : ∃ k : Fin (N+1), k ∉ bad := by
      by_contra! h
      have sub : Finset.univ ⊆ bad := fun k _ => h k
      have H := (Finset.card_le_card sub).trans hcard
      simp at H
    obtain ⟨k, hk⟩ := spare
    have fresh (y : X) (hy : y ∈ A) (hr : R x y) : k ≠ f y := by
      intro he
      exact hk (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hr⟩, he.symm⟩)
    refine ⟨Function.update f x k, ?_⟩
    intro y hy z hz hyz hr
    by_cases hyx : y = x
    · subst y
      have hzx := Ne.symm hyz
      have hz' := (Finset.mem_insert.mp hz).resolve_left hzx
      simpa only [Function.update_self, Function.update_of_ne hzx] using fresh z hz' hr
    have hy' := (Finset.mem_insert.mp hy).resolve_left hyx
    by_cases hzx : z = x
    · subst z
      simpa only [Function.update_self, Function.update_of_ne hyx] using
        (fresh y hy' (sym _ _ hr)).symm
    have hz' := (Finset.mem_insert.mp hz).resolve_left hzx
    simpa only [Function.update_of_ne hyx, Function.update_of_ne hzx] using hf y hy' z hz' hyz hr

theorem finite_radius_net {X : Type*} [PseudoMetricSpace X]
    (r : X → ℝ) (slow : ∀ x y, 128*|r x-r y| ≤ dist x y) (A : Finset X) :
    ∃ C : Finset X, C ⊆ A ∧ (∀ c ∈ C, 0 < r c) ∧
      (∀ c ∈ C, ∀ e ∈ C, c ≠ e → max (r c) (r e) ≤ dist c e) ∧
      ∀ x ∈ A, 0 < r x → ∃ c ∈ C, dist x c ≤ 2*r x := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp⟩
  | insert x A hx ih =>
    obtain ⟨C,hC,pos,sep,cover⟩ := ih
    have sub : C ⊆ insert x A := fun _ h => Finset.mem_insert_of_mem (hC h)
    by_cases hpos : 0 < r x
    · by_cases hit : ∃ e ∈ C, dist x e < max (r x) (r e)
      · obtain ⟨e,he,hd⟩ := hit
        have hn : dist x e ≤ 2*r x := by
          rcases le_total (r e) (r x) with H | H
          · rw [max_eq_left H] at hd
            linarith
          · rw [max_eq_right H] at hd
            linarith only [slow x e, neg_abs_le (r x-r e), hd, hpos]
        refine ⟨C,sub,pos,sep,?_⟩
        intro y hy hp
        by_cases heq : y = x
        · subst y
          exact ⟨e,he,hn⟩
        exact cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp
      · have gap (e : X) (he : e ∈ C) : max (r x) (r e) ≤ dist x e :=
          le_of_not_gt (fun h => hit ⟨e,he,h⟩)
        refine ⟨insert x C,Finset.insert_subset_insert _ hC,?_,?_,?_⟩
        · intro y hy
          by_cases heq : y = x
          · subst y
            exact hpos
          exact pos y ((Finset.mem_insert.mp hy).resolve_left heq)
        · intro y hy z hz hne
          by_cases hyx : y = x
          · subst y
            exact gap z ((Finset.mem_insert.mp hz).resolve_left hne.symm)
          have hy' := (Finset.mem_insert.mp hy).resolve_left hyx
          by_cases hzx : z = x
          · subst z
            simpa only [max_comm, dist_comm] using gap y hy'
          exact sep y hy' z ((Finset.mem_insert.mp hz).resolve_left hzx) hne
        · intro y hy hp
          by_cases heq : y = x
          · subst y
            exact ⟨x,Finset.mem_insert_self ..,by rw [dist_self]; positivity⟩
          obtain ⟨e,he,hd⟩ := cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp
          exact ⟨e,Finset.mem_insert_of_mem he,hd⟩
    · refine ⟨C,sub,pos,sep,?_⟩
      intro y hy hp
      by_cases heq : y = x
      · subst y
        exact (hpos hp).elim
      exact cover y ((Finset.mem_insert.mp hy).resolve_left heq) hp

theorem make_nets {X : Type*} [PseudoMetricSpace X] [Fintype X] {b : ℕ} (pack : Pack X b)
    (Q : ℝ) (hQ : 1 ≤ Q) (m : ℕ) (hm : 2*Q*(Q+1) ≤ (2:ℝ)^m) :
    Nets X (Fin (b^m+1)) Q := by
  classical
  intro r hr slow
  obtain ⟨C,_,pos,sep,cover⟩ := finite_radius_net r slow Finset.univ
  let R (c e : X) : Prop := dist c e < Q*min (r c) (r e)
  have sym (x y : X) : R x y → R y x := by
    simpa only [R,dist_comm y x,min_comm (r y) (r x)] using (id : R x y → R x y)
  have den : 0 < 2*(Q+1) := by linarith
  have deg (c : X) (hc : c ∈ C) : (C.filter (R c)).card ≤ b^m := by
    let t := r c / (2*(Q+1))
    have ht : 0 < t := div_pos (pos c hc) den
    have H (e : X) (he : e ∈ C.filter (R c)) :
        dist c e < Q*r c ∧ dist c e < Q*r e := by
      have h : dist c e < Q*min (r c) (r e) := (Finset.mem_filter.mp he).2
      exact ⟨h.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) (by linarith)),
        h.trans_le (mul_le_mul_of_nonneg_left (min_le_right ..) (by linarith))⟩
    apply pack m c t ht
    · intro e he
      rw [dist_comm e c]
      apply (H e he).1.trans_le
      dsimp [t]
      rw [← mul_div_assoc,le_div_iff₀ den]
      have h := mul_le_mul_of_nonneg_right hm (hr c)
      linarith only [h]
    · intro e he z hz hne
      have near := (H e he).2
      have bound : 2*t ≤ r e := by
        dsimp [t]
        rw [← mul_div_assoc,div_le_iff₀ den]
        linarith only [near,slow c e,le_abs_self (r c-r e),abs_nonneg (r c-r e)]
      exact (bound.trans (le_max_left ..)).trans
        (sep e (Finset.mem_filter.mp he).1 z (Finset.mem_filter.mp hz).1 hne)
  obtain ⟨col,hcol⟩ := finite_color R sym (b^m) C deg
  exact ⟨C,pos,fun x => cover x (Finset.mem_univ _),col,fun c hc e he hne eqc =>
    le_of_not_gt (fun h => hcol c hc e he hne h eqc)⟩

def ScaleNets (X J : Type*) [PseudoMetricSpace X] : Prop :=
  ∀ R : ℝ, 0 < R → ∃ C : Finset X, ∃ col : X → J,
    (∀ x, ∃ c ∈ C, dist x c ≤ R/2) ∧
    ∀ c ∈ C, ∀ e ∈ C, c ≠ e → col c = col e → 8*R ≤ dist c e

theorem make_scale_nets {X : Type*} [PseudoMetricSpace X] [Fintype X] {b : ℕ}
    (p : Pack X b) : ScaleNets X (Fin (b^12+1)) := by
  intro R hR
  obtain ⟨C,_,hc,col,sep⟩ :=
    make_nets p 32 (by norm_num) 12 (by norm_num) (fun _ => R/4)
      (fun _ => by positivity) (fun x y => by simp)
  refine ⟨C,col,?_,?_⟩
  · intro x
    obtain ⟨c,hm,hd⟩ := hc x (by positivity)
    exact ⟨c,hm,by linarith only [hd]⟩
  · intro c hm e he hne hcol
    have H := sep c hm e he hne hcol
    simp only [min_self] at H
    linarith only [H]

theorem single {X J : Type*} [PseudoMetricSpace X]
    (tri : ∀ x y z : X, dist x z^2 ≤ dist x y^2 + dist y z^2)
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
    rcases hz with h | ⟨c,_,_,h⟩
    · exact h ▸ hR.le
    · rw [h]; positivity
  have bd (j : J) (x : X) : BddBelow (V j x) := ⟨0,fun z hz => pos j x z hz⟩
  let G (j : J) (x : X) := sInf (V j x)
  have cap (j : J) (x : X) : G j x ≤ R := csInf_le (bd j x) (Or.inl rfl)
  have upper (j : J) (x c : X) (hc : c ∈ C) (he : col c = j) :
      G j x ≤ dist x c^2/R := csInf_le (bd j x) (Or.inr ⟨c,hc,he,rfl⟩)
  have lower (j : J) (x : X) (L : ℝ) (hl : L ≤ R)
      (hc : ∀ c ∈ C, col c = j → L ≤ dist x c^2/R) : L ≤ G j x := by
    apply le_csInf (ne j x)
    rintro z (h | ⟨c,hC,he,h⟩)
    · rwa [h]
    · rw [h]; exact hc c hC he
  have one (j : J) (x y : X) : G j x - dist x y^2/R ≤ G j y := by
    refine lower j y _ ?_ ?_
    · linarith only [cap j x,div_nonneg (sq_nonneg (dist x y)) hR.le]
    · intro c hc he
      have t := div_le_div_of_nonneg_right (tri x y c) hR.le
      rw [add_div] at t
      linarith only [upper j x c hc he,t]
  refine ⟨G,fun j x => ⟨le_csInf (ne j x) (pos j x),cap j x⟩,?_,?_⟩
  · intro j x y
    have H := one j y x
    rw [dist_comm y x] at H
    exact abs_le.mpr ⟨by linarith only [H],by linarith only [one j x y]⟩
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
    exact ⟨col c,by linarith only [small,sat,neg_abs_le (G (col c) x-G (col c) y)]⟩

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
    | succ m ih => linarith only [tri (s (m+1)) (s m) (s 0),osc m,ih,step m]
  have debt (i : ℕ) : 64*(d^2/h (i+1)) ≤ d^2/h i := by
    rw [← mul_div_assoc,div_le_div_iff₀ (hp (i+1)) (hp i)]
    nlinarith only [mul_le_mul_of_nonneg_left (step i) (sq_nonneg d)]
  have tailBound (m k : ℕ) (hm : m ≤ k) :
      63*|s k-s m| ≤ 64*(d^2/h m-d^2/h k) := by
    induction k with
    | zero =>
      have he : m = 0 := by omega
      simp [he]
    | succ k ih =>
      by_cases hmk : m ≤ k
      · linarith only [tri (s (k+1)) (s k) (s m),ih hmk,smooth k,debt k]
      · have he : m = k+1 := by omega
        simp [he]
  have cut (k : ℕ) : ∃ m ≤ k,
      (m = 0 ∨ ∃ l, m = l+1 ∧ h l ≤ d) ∧ (m = k ∨ d ≤ h m) := by
    induction k with
    | zero => exact ⟨0,le_rfl,Or.inl rfl,Or.inl rfl⟩
    | succ k ih =>
      by_cases hh : h k ≤ d
      · exact ⟨k+1,le_rfl,Or.inr ⟨k,rfl,hh⟩,Or.inl rfl⟩
      · obtain ⟨m,hm,hl,hr⟩ := ih
        refine ⟨m,Nat.le_succ_of_le hm,hl,Or.inr ?_⟩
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
        linarith only [tri (s (l+1)) (s l) (s 0),preBound l,osc l,hl]
    rcases hr with he | hdm
    · rw [he] at fine; linarith only [fine,hd]
    · have hcap : d^2/h m ≤ d := by
        apply (div_le_iff₀ (hp m)).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hdm hd]
      linarith only [tri (s n) (s m) (s 0),fine,tailBound m n hm,hcap,nn n,hd]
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
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(x,y),Finset.mem_univ _,rfl⟩,hd⟩
  by_cases hn : D.Nonempty
  · let a := D.min' hn
    let M := D.max' hn
    have ha : 0 < a := (Finset.mem_filter.mp (D.min'_mem hn)).2
    obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt (M/a) (by norm_num : (1:ℝ) < 2)
    have hmax : M ≤ (2:ℝ)^n*a := ((div_lt_iff₀ ha).mp hn').le
    have bracket (d : ℝ) (had : a ≤ d) (m : ℕ) (hup : d ≤ (2:ℝ)^m*a) :
        ∃ k ≤ m, (2:ℝ)^k*a ≤ d ∧ d ≤ 2*((2:ℝ)^k*a) := by
      induction m with
      | zero =>
        refine ⟨0,le_rfl,by simpa using had,?_⟩
        simp only [pow_zero,one_mul] at hup ⊢
        linarith only [ha,hup]
      | succ m ih =>
        by_cases H : d ≤ (2:ℝ)^m*a
        · obtain ⟨k,hk,hl,hr⟩ := ih H
          exact ⟨k,Nat.le_succ_of_le hk,hl,hr⟩
        · refine ⟨m,Nat.le_succ m,le_of_not_ge H,?_⟩
          rw [pow_succ] at hup
          linarith only [hup]
    refine ⟨a/2,by positivity,n+1,?_⟩
    intro x y hd
    have hm := memD x y hd
    obtain ⟨k,hk,hl,hr⟩ := bracket (dist x y) (Finset.min'_le D _ hm) n
      ((Finset.le_max' D _ hm).trans hmax)
    exact ⟨k,Nat.lt_succ_of_le hk,by linarith only [hl],by linarith only [hr]⟩
  · exact ⟨1,by norm_num,0,fun x y hd => (hn ⟨_,memD x y hd⟩).elim⟩

theorem finite_vertex_chart {X J : Type*} [PseudoMetricSpace X] [Fintype X] [Nonempty J]
    (tri : ∀ x y z : X, dist x z^2 ≤ dist x y^2+dist y z^2) (nets : ScaleNets X J) :
    Chart X (Fin 6 × J) 36 := by
  classical
  obtain ⟨a,ha,n,cover⟩ := windows (X := X)
  let h (k : ℕ) := (2:ℝ)^k*a
  have hp (k : ℕ) : 0 < h k := by dsimp [h]; positivity
  choose G rangeG smooth detect using fun k => single tri nets (h k) (hp k)
  let F (c : Fin 6 × J) (x : X) (m : ℕ) := ∑ i ∈ Finset.range m, G (6*i+c.1.val) c.2 x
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
  refine ⟨fun c x => F c x n/3,?_,?_⟩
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
    · refine ⟨(0,Classical.arbitrary J),(le_of_not_gt hpos).trans ?_⟩
      positivity

theorem pin_drop {n j : ℕ} {w v : Fin n → ℝ} {i : Fin n} {t : ℝ}
    (hi : i ∈ Ax w v) (ht : t = 0 ∨ t = w i) (hd : (Ax w v).card ≤ j+1) :
    (Ax w (Function.update v i t)).card ≤ j := by
  classical
  have sub : Ax w (Function.update v i t) ⊆ (Ax w v).erase i := by
    intro k hk
    have H := mem_ax.mp hk
    by_cases he : k = i
    · subst k
      simp only [Function.update_self] at H
      exact (ht.elim H.1 H.2).elim
    · exact Finset.mem_erase.mpr ⟨he,mem_ax.mpr (by
        simpa only [Function.update_of_ne he] using H)⟩
  have H := Finset.card_le_card sub
  rw [Finset.card_erase_of_mem hi] at H
  omega

section
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}

theorem coord_sq_bound (u : X → Fin n → ℝ) (chord : Chord u)
    (x y : X) (i : Fin n) : (u x i-u y i)^2 ≤ dist x y^2 := by
  rw [chord x y]
  exact Finset.single_le_sum (f := fun k => (u x k-u y k)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem one_pin_sq (u : X → Fin n → ℝ) (chord : Chord u)
    (x z : X) (i : Fin n) (t : ℝ) (hz : u z = Function.update (u x) i t) :
    dist x z^2 = (u x i-t)^2 := by
  classical
  rw [chord x z,hz,Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [Function.update_of_ne hki]
  · simp

theorem parallel_pin_sq (u : X → Fin n → ℝ) (chord : Chord u)
    (x y p q : X) (i : Fin n) (t : ℝ)
    (hp : u p = Function.update (u x) i t) (hq : u q = Function.update (u y) i t) :
    dist x y^2 = (u x i-u y i)^2 + dist p q^2 := by
  classical
  have H : dist x y^2 = ∑ k,
      ((if k = i then (u x i-u y i)^2 else 0) + (u p k-u q k)^2) := by
    rw [chord x y]
    apply Finset.sum_congr rfl
    intro k _
    rw [hp,hq]
    by_cases hk : k = i
    · subst k; simp
    · simp [hk]
  rw [chord p q]
  simpa [Finset.sum_add_distrib] using H

theorem one_pin_local_chart {I : Type*}
    (u : X → Fin n → ℝ) (w : Fin n → ℝ) (j : ℕ) (chord : Chord u)
    (dim : ∀ x, (Ax w (u x)).card ≤ j+1) (pins : PinClosed u w)
    (B : I → X → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (lip : ∀ l x y, (Ax w (u x)).card ≤ j → (Ax w (u y)).card ≤ j →
      |B l x-B l y| ≤ dist x y)
    (detect : ∀ x y, (Ax w (u x)).card ≤ j → (Ax w (u y)).card ≤ j →
      ∃ l, dist x y ≤ K*|B l x-B l y|)
    (c : X) (h : ℝ) (hh : 0 < h)
    (lower : ∀ z, (Ax w (u z)).card ≤ j → h ≤ dist c z) :
    BallChart (Option I) c h (K+1) := by
  classical
  have hc : ¬ (Ax w (u c)).card ≤ j := by
    intro H
    have H' := lower c H
    rw [dist_self] at H'
    exact (not_le_of_gt hh) H'
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Ax w (u c)).card by omega)
  have stays (y : X) (hy : dist y c < h) : i ∈ Ax w (u y) := by
    by_contra hn
    have endpt : u y i = 0 ∨ u y i = w i := by
      by_cases hz : u y i = 0
      · exact Or.inl hz
      · right
        by_contra hw
        exact hn (mem_ax.mpr ⟨hz,hw⟩)
    obtain ⟨z,hz⟩ := pins c i hi (u y i) endpt
    have rankz : (Ax w (u z)).card ≤ j := by
      rw [hz]; exact pin_drop hi endpt (dim c)
    have H : dist c z ≤ dist c y :=
      (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        ((one_pin_sq u chord c z i (u y i) hz).le.trans (coord_sq_bound u chord c y i))
    have L := (lower z rankz).trans H
    rw [dist_comm c y] at L
    exact (not_le_of_gt hy) L
  have project (y : X) : ∃ z : X, dist y c < h →
      u z = Function.update (u y) i 0 ∧ (Ax w (u z)).card ≤ j := by
    by_cases hy : dist y c < h
    · obtain ⟨z,hz⟩ := pins y i (stays y hy) 0 (Or.inl rfl)
      refine ⟨z,fun _ => ⟨hz,?_⟩⟩
      rw [hz]
      exact pin_drop (stays y hy) (Or.inl rfl) (dim y)
    · exact ⟨y,fun H => (hy H).elim⟩
  choose q hq using project
  let F : Option I → X → ℝ
    | none, x => u x i
    | some l, x => B l (q x)
  have splitSq (x y : X) (hx : dist x c < h) (hy : dist y c < h) :
      dist x y^2 = (u x i-u y i)^2 + dist (q x) (q y)^2 :=
    parallel_pin_sq u chord x y (q x) (q y) i 0 (hq x hx).1 (hq y hy).1
  refine ⟨F,?_,?_⟩
  · intro l x y hx hy
    cases l with
    | none =>
      change |u x i-u y i| ≤ dist x y
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs]
      exact coord_sq_bound u chord x y i
    | some l =>
      apply (lip l (q x) (q y) (hq x hx).2 (hq y hy).2).trans
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      linarith only [splitSq x y hx hy,sq_nonneg (u x i-u y i)]
  · intro x y hx hy
    obtain ⟨l,hl⟩ := detect (q x) (q y) (hq x hx).2 (hq y hy).2
    have sumBound : dist x y ≤ |u x i-u y i| + dist (q x) (q y) := by
      apply (sq_le_sq₀ dist_nonneg (add_nonneg (abs_nonneg _) dist_nonneg)).mp
      nlinarith only [splitSq x y hx hy,sq_abs (u x i-u y i),
        mul_nonneg (abs_nonneg (u x i-u y i)) (dist_nonneg : 0 ≤ dist (q x) (q y))]
    rcases le_total |u x i-u y i| |B l (q x)-B l (q y)| with H | H
    · refine ⟨some l,?_⟩
      change dist x y ≤ (K+1)*|B l (q x)-B l (q y)|
      nlinarith only [sumBound,hl,H]
    · refine ⟨none,?_⟩
      change dist x y ≤ (K+1)*|u x i-u y i|
      nlinarith only [sumBound,hl,mul_le_mul_of_nonneg_left H hK]
end

theorem envelope {X T : Type*} [PseudoMetricSpace X]
    (p : T → X) (v : T → ℝ) (hv : ∀ s t, |v s-v t| ≤ dist (p s) (p t)) :
    ∃ g : X → ℝ, (∀ x y, |g x-g y| ≤ dist x y) ∧ (∀ t, g (p t) = v t) ∧
      ∀ x L, Nonempty T → (∀ t, L ≤ v t + dist x (p t)) → L ≤ g x := by
  classical
  by_cases hn : Nonempty T
  · obtain ⟨o⟩ := hn
    let V (x : X) := Set.range (fun t => v t + dist x (p t))
    have ne (x : X) : (V x).Nonempty := ⟨_,o,rfl⟩
    have bd (x : X) : BddBelow (V x) := by
      refine ⟨v o-dist (p o) x,?_⟩
      rintro _ ⟨t,rfl⟩
      linarith [le_abs_self (v o-v t),hv o t,dist_triangle (p o) x (p t)]
    let g (x : X) := sInf (V x)
    have upper (x : X) (t : T) : g x ≤ v t + dist x (p t) := csInf_le (bd x) ⟨t,rfl⟩
    have lower (x : X) (L : ℝ) (h : ∀ t, L ≤ v t + dist x (p t)) : L ≤ g x := by
      apply le_csInf (ne x)
      rintro _ ⟨t,rfl⟩
      exact h t
    have one (x y : X) : g x-g y ≤ dist x y := by
      have H := lower y (g x-dist x y) (fun t => by
        linarith [upper x t,dist_triangle x y (p t)])
      linarith
    refine ⟨g,?_,?_,fun x L _ => lower x L⟩
    · intro x y
      exact abs_le.mpr ⟨by linarith [one y x,dist_comm y x],one x y⟩
    · intro t
      apply le_antisymm
      · simpa using upper (p t) t
      · apply lower
        intro s
        linarith [hv t s,le_abs_self (v t-v s)]
  · exact ⟨fun _ => 0,fun _ _ => by simp,fun t => (hn ⟨t⟩).elim,
      fun _ _ H => (hn H).elim⟩

theorem whitney_with_centers {X C I J L : Type*} [PseudoMetricSpace X]
    (K : ℝ) (hK : 1 ≤ K) (U : ℝ) (hU : U = 1024*(K+1))
    (r : X → ℝ) (hr : ∀ x, 0 ≤ r x)
    (slow : ∀ x y, 128*|r x-r y| ≤ dist x y)
    (a : X → X) (ha : ∀ x, dist x (a x) ≤ 128*r x)
    (B : I → X → ℝ) (blip : ∀ i x y, |B i x-B i y| ≤ dist x y)
    (base : ∀ x y, ∃ i, dist (a x) (a y) ≤ K*|B i (a x)-B i (a y)|)
    (p : C → X) (col : C → J)
    (cover : ∀ x, 0 < r x → ∃ c, dist x (p c) ≤ 2*r x)
    (sep : ∀ c e, c ≠ e → col c = col e →
      (2*(U+8))*min (r (p c)) (r (p e)) ≤ dist (p c) (p e))
    (F : C → L → X → ℝ)
    (flip' : ∀ c l x y, dist x (p c) ≤ 16*r (p c) → dist y (p c) ≤ 16*r (p c) →
      |F c l x-F c l y| ≤ dist x y)
    (flocal : ∀ c x y, dist x (p c) ≤ 16*r (p c) → dist y (p c) ≤ 16*r (p c) →
      ∃ l, dist x y ≤ (K+1)*|F c l x-F c l y|) :
    Chart X (Ix I J L) U := by
  classical
  have upos : 0 ≤ U := by linarith
  let R (c : C) := 16*r (p c)
  have disjoint (c e : C) (hne : c ≠ e) (hcol : col c = col e) :
      2*(R c+R e) ≤ dist (p c) (p e) := by
    have H := (mul_le_mul_of_nonneg_right (show (128:ℝ) ≤ 2*(U+8) by linarith)
      (le_min (hr (p c)) (hr (p e)))).trans (sep c e hne hcol)
    have S := slow (p c) (p e)
    dsimp [R]
    rcases le_total (r (p c)) (r (p e)) with h | h
    · rw [min_eq_left h] at H
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at S
      linarith
    · rw [min_eq_right h] at H
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at S
      linarith
  let V (c : C) (l : L) (x : X) := F c l x-F c l (p c)
  have size (c : C) (l : L) (x : X) (hx : dist x (p c) ≤ R c) : |V c l x| ≤ R c :=
    (flip' c l x (p c) hx (by rw [dist_self]; exact mul_nonneg (by norm_num) (hr _))).trans hx
  have extendCore (j : J) (l : L) : ∃ g : X → ℝ,
      (∀ x y, |g x-g y| ≤ dist x y) ∧
      ∀ c, col c = j → ∀ x, dist x (p c) ≤ R c → g x = V c l x := by
    let T := {t : C × X // col t.1 = j ∧ dist t.2 (p t.1) ≤ R t.1}
    let pos (t : T) := t.val.2
    let v (t : T) := V t.val.1 l t.val.2
    have ctrl (t u : T) : |v t-v u| ≤ dist (pos t) (pos u) := by
      obtain ⟨⟨c,x⟩,hc,hx⟩ := t
      obtain ⟨⟨e,y⟩,he,hy⟩ := u
      change |V c l x-V e l y| ≤ dist x y
      by_cases h : c = e
      · subst e
        simpa only [V,sub_sub_sub_cancel_right] using flip' c l x y hx hy
      · have ht := dist_triangle (p c) x (p e)
        rw [dist_comm (p c) x] at ht
        calc
          _ ≤ |V c l x| + |V e l y| := by
            simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (V c l x) (-V e l y)
          _ ≤ R c+R e := add_le_add (size c l x hx) (size e l y hy)
          _ ≤ _ := by linarith only [disjoint c e h (hc.trans he.symm),ht,
              dist_triangle x y (p e),hx,hy]
    obtain ⟨g,hg,eqg,_⟩ := envelope pos v ctrl
    exact ⟨g,hg,fun c hc x hx => eqg ⟨(c,x),hc,hx⟩⟩
  choose H hH fixH using extendCore
  let T (j : J) := {c : C // col c = j}
  have colorFn (j : J) := envelope (fun t : T j => p t.val) (fun _ => (0:ℝ))
    (fun s t => by simp)
  choose D hD zeroD lowD using colorFn
  let G : Ix I J L → X → ℝ :=
    Sum.elim (fun _ => r) (Sum.elim B (Sum.elim D (fun t => H t.1 t.2)))
  have lip (i : Ix I J L) (x y : X) : |G i x-G i y| ≤ dist x y := by
    rcases i with t | i
    · change |r x-r y| ≤ dist x y
      linarith only [slow x y,abs_nonneg (r x-r y)]
    rcases i with i | i
    · exact blip i x y
    rcases i with j | ⟨j,l⟩
    · exact hD j x y
    · exact hH j l x y
  have ordered (x y : X) (hxy : r x ≤ r y) : ∃ i, dist x y ≤ U*|G i x-G i y| := by
    by_cases hfar : U*r x ≤ dist x y
    · by_cases hg : dist x y ≤ U*|r x-r y|
      · exact ⟨Sum.inl (),hg⟩
      obtain ⟨i,hi⟩ := base x y
      refine ⟨Sum.inr (Sum.inl i),?_⟩
      change dist x y ≤ U*|B i x-B i y|
      have het : r y-r x ≤ |r x-r y| := by
        simpa only [abs_sub_comm (r y) (r x)] using le_abs_self (r y-r x)
      have budget : 2*((K+1)*(128*r x+128*r y)) ≤ dist x y := by
        rw [hU] at hfar hg
        nlinarith only [hfar,lt_of_not_ge hg,
          mul_le_mul_of_nonneg_left het (show 0 ≤ K+1 by linarith),
          dist_nonneg (x := x) (y := y)]
      have t := dist_triangle (a x) (a y) y
      rw [dist_comm (a y) y] at t
      have dom : dist x y ≤ dist (a x) (a y)+128*r x+128*r y := by
        linarith only [t,dist_triangle x (a x) y,ha x,ha y]
      have image : |B i (a x)-B i (a y)| ≤ 128*r x+|B i x-B i y|+128*r y := by
        have t₁ := dist_triangle (B i (a x)) (B i x) (B i (a y))
        rw [dist_comm (B i (a x)) (B i x)] at t₁
        have t₂ := dist_triangle (B i x) (B i y) (B i (a y))
        simp only [Real.dist_eq] at t₁ t₂
        linarith only [t₁,t₂,blip i x (a x),blip i y (a y),ha x,ha y]
      have h' : dist x y ≤ 2*K*|B i x-B i y| := by
        nlinarith only [dom,hi,budget,mul_le_mul_of_nonneg_left image (by linarith : 0 ≤ K)]
      exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have hd := lt_of_not_ge hfar
    have hp : 0 < r x := by
      by_contra hn
      rw [le_antisymm (le_of_not_gt hn) (hr x),mul_zero] at hd
      exact (not_lt_of_ge dist_nonneg) hd
    obtain ⟨c,hc⟩ := cover x hp
    have hrc : 63*r x ≤ 64*r (p c) := by
      linarith only [slow x (p c),hc,le_abs_self (r x-r (p c))]
    by_cases hnear : dist x y ≤ 8*r x
    · have hxc : dist x (p c) ≤ R c := by dsimp [R]; linarith only [hrc,hc,hp]
      have hyc : dist y (p c) ≤ R c := by
        dsimp [R]
        linarith only [dist_triangle y x (p c),dist_comm y x,hnear,hc,hrc,hp]
      obtain ⟨l,hl⟩ := flocal c x y hxc hyc
      refine ⟨Sum.inr (Sum.inr (Sum.inr (col c,l))),?_⟩
      change dist x y ≤ U*|H (col c) l x-H (col c) l y|
      rw [fixH _ _ c rfl x hxc,fixH _ _ c rfl y hyc]
      simp only [V,sub_sub_sub_cancel_right]
      exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have away (e : T (col c)) : 4*r x ≤ dist y (p e.val) := by
      by_contra hn
      have heNear := lt_of_not_ge hn
      by_cases he : c = e.val
      · rw [← he] at heNear
        have ht := dist_triangle x (p c) y
        rw [dist_comm (p c) y] at ht
        linarith only [ht,hc,hnear,heNear,hp]
      have hre : r x/2 ≤ r (p e.val) := by
        linarith only [slow y (p e.val),le_abs_self (r y-r (p e.val)),heNear,hxy,hp]
      have hm : r x/2 ≤ min (r (p c)) (r (p e.val)) :=
        le_min (by linarith only [hrc,hp]) hre
      have Hsep := (mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 2*(U+8) by linarith)).trans (sep c e.val he e.property.symm)
      nlinarith only [Hsep,dist_triangle (p c) x (p e.val),dist_comm (p c) x,
        dist_triangle x y (p e.val),hc,hd,heNear,hp]
    let t : T (col c) := ⟨c,rfl⟩
    have zero : D (col c) (p c) = 0 := zeroD _ t
    have top := hD (col c) x (p c)
    rw [zero,sub_zero] at top
    have bot := lowD (col c) y (4*r x) ⟨t⟩ (fun e => by simpa using away e)
    have gap : r x ≤ |D (col c) x-D (col c) y| := by
      linarith only [hc,top,le_abs_self (D (col c) x),bot,
        neg_abs_le (D (col c) x-D (col c) y),hp]
    exact ⟨Sum.inr (Sum.inr (Sum.inl (col c))),hd.le.trans (mul_le_mul_of_nonneg_left gap upos)⟩
  refine ⟨G,lip,fun x y => ?_⟩
  rcases le_total (r x) (r y) with h | h
  · exact ordered x y h
  · obtain ⟨i,hi⟩ := ordered y x h
    exact ⟨i,by simpa only [dist_comm y x,abs_sub_comm (G i y) (G i x)] using hi⟩

theorem step_from_net {X I J L : Type*} [PseudoMetricSpace X]
    (Z : Set X) (a : X → Z) (nearest : ∀ x (z : Z), dist x (a x : X) ≤ dist x (z : X))
    (K U : ℝ) (hK : 1 ≤ K) (hU : U = 1024*(K+1))
    (B : I → Z → ℝ) (blip : ∀ i x y, |B i x-B i y| ≤ dist x y)
    (base : ∀ x y, ∃ i, dist x y ≤ K*|B i x-B i y|)
    (nets : Nets X J (2*(U+8)))
    (charts : ∀ c : X, ∀ h : ℝ, 0 < h → (∀ z : Z, h ≤ dist c (z : X)) →
      BallChart L c h (K+1)) :
    Chart X (Ix I J L) U := by
  classical
  let h (x : X) := dist x (a x : X)
  let r (x : X) := h x / 128
  have hr (x : X) : 0 ≤ r x := div_nonneg dist_nonneg (by norm_num)
  have one (x y : X) : h x-h y ≤ dist x y := by
    dsimp [h]
    linarith only [nearest x (a y),dist_triangle x y (a y : X)]
  have slow (x y : X) : 128*|r x-r y| ≤ dist x y := by
    have H : |h x-h y| ≤ dist x y :=
      abs_le.mpr ⟨by linarith only [one y x,dist_comm y x],one x y⟩
    simp only [r,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 128)]
    linarith only [H]
  obtain ⟨C,pos,cover,col,sep⟩ := nets r hr slow
  have make (c : ↥C) := charts c.val (h c.val)
    (show 0 < h c.val by
      have H := pos c.val c.property
      dsimp only [r] at H
      linarith only [H]) (nearest c.val)
  have mk' (c : ↥C) : ∃ F : L → X → ℝ,
      (∀ l x y, dist x c.val < h c.val → dist y c.val < h c.val →
        |F l x-F l y| ≤ dist x y) ∧
      ∀ x y, dist x c.val < h c.val → dist y c.val < h c.val →
        ∃ l, dist x y ≤ (K+1)*|F l x-F l y| := make c
  choose F flip' fdet using mk'
  have core (c : ↥C) (x : X) (hx : dist x c.val ≤ 16*r c.val) : dist x c.val < h c.val := by
    have H := pos c.val c.property
    dsimp only [r] at H hx
    linarith only [H,hx]
  have extendB (i : I) := envelope (fun z : Z => (z : X)) (B i) (blip i)
  choose E eLip eFix _ using extendB
  refine whitney_with_centers K hK U hU r hr slow (fun x => (a x : X))
    (fun x => by dsimp [r,h]; linarith) E eLip ?_
    (fun c : ↥C => c.val) (fun c => col c.val) ?_ ?_ F ?_ ?_
  · intro x y
    obtain ⟨i,hi⟩ := base (a x) (a y)
    refine ⟨i,?_⟩
    change dist (a x : X) (a y : X) ≤ K*|B i (a x)-B i (a y)| at hi
    simpa only [eFix] using hi
  · intro x hx
    obtain ⟨c,hc,hd⟩ := cover x hx
    exact ⟨⟨c,hc⟩,hd⟩
  · intro c e hne hcol
    exact sep c.val c.property e.val e.property (fun he => hne (Subtype.ext he)) hcol
  · intro c l x y hx hy
    exact flip' c l x y (core c x hx) (core c y hy)
  · intro c x y hx hy
    exact fdet c x y (core c x hx) (core c y hy)

theorem pack_sub {X : Type*} [PseudoMetricSpace X] {b : ℕ} (p : Pack X b) (Z : Set X) :
    Pack Z b := by
  classical
  intro m x t ht A hball hsep
  let e : Z ↪ X := ⟨Subtype.val,Subtype.val_injective⟩
  have H := p m x.val t ht (A.map e)
  rw [← Finset.card_map (f := e)]
  apply H
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
    exact hball z hz
  · intro y hy z hz hne
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact hsep v hv w hw (fun h => hne (congrArg e h))

theorem reindex {X I : Type*} [PseudoMetricSpace X] [Fintype I] {K : ℝ}
    (h : Chart X I K) : Chart X (Fin (Fintype.card I)) K := by
  classical
  obtain ⟨g,hl,hd⟩ := h
  let e := Fintype.equivFin I
  refine ⟨fun i => g (e.symm i),fun i => hl _,?_⟩
  intro x y
  obtain ⟨i,hi⟩ := hd x y
  exact ⟨e i,by simpa only [e.symm_apply_apply] using hi⟩

def FiniteResult (b s k : ℕ) (K : ℝ) : Prop :=
  ∀ {X : Type} [PseudoMetricSpace X] [Fintype X] {n : ℕ}
    (v : X → Fin n → ℝ) (w : Fin n → ℝ), Chord v → PinClosed v w →
    Pack X b → (∀ x, (Ax w (v x)).card ≤ s) → Chart X (Fin k) K

theorem finite_rank_induction (b s : ℕ) :
    ∃ k : ℕ, ∃ K : ℝ, 1 ≤ K ∧ FiniteResult b s k K := by
  classical
  induction s with
  | zero =>
    refine ⟨Fintype.card (Fin 6 × Fin (b^12+1)),36,by norm_num,?_⟩
    intro X _ _ n v w chord _ pack rank
    apply reindex
    refine finite_vertex_chart ?_ (make_scale_nets pack)
    have endpt (x : X) (i : Fin n) : v x i = 0 ∨ v x i = w i := by
      by_contra! h
      have hi : i ∈ Ax w (v x) := mem_ax.mpr h
      have H := Finset.card_pos.mpr ⟨i,hi⟩
      have E := rank x
      omega
    intro x y z
    simp only [chord x z,chord x y,chord y z,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rcases endpt x i with hx | hx <;> rcases endpt y i with hy | hy <;>
      rcases endpt z i with hz | hz <;> rw [hx,hy,hz] <;> nlinarith only [sq_nonneg (w i)]
  | succ j ih =>
    obtain ⟨k,K,hK,prev⟩ := ih
    let U := 1024*(K+1)
    let Q := 2*(U+8)
    have hQ : 1 ≤ Q := by dsimp [Q,U]; linarith
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*Q*(Q+1)) (by norm_num : (1:ℝ) < 2)
    let M := b^m+1
    refine ⟨Fintype.card (Ix (Fin k) (Fin M) (Option (Fin k))),U,by dsimp [U]; linarith,?_⟩
    intro X _ _ n v w chord pins pack rank
    apply reindex
    let Z : Set X := {x | (Ax w (v x)).card ≤ j}
    let vZ (z : Z) := v z.val
    have pinZ : PinClosed vZ w := by
      intro x i hi t ht
      obtain ⟨z,hz⟩ := pins x.val i hi t ht
      have hdim := x.property
      change (Ax w (v x.val)).card ≤ j at hdim
      have mem : z ∈ Z := by
        change (Ax w (v z)).card ≤ j
        rw [hz]
        exact pin_drop hi ht (Nat.le_succ_of_le hdim)
      exact ⟨⟨z,mem⟩,hz⟩
    obtain ⟨g,hl,hd⟩ :=
      prev vZ w (fun x y => chord x.val y.val) pinZ (pack_sub pack Z) (fun x => x.property)
    have hasLower (x : X) : Nonempty Z := by
      by_cases hx : x ∈ Z
      · exact ⟨⟨x,hx⟩⟩
      · change ¬ (Ax w (v x)).card ≤ j at hx
        obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (Ax w (v x)).card by omega)
        obtain ⟨z,hz⟩ := pins x i hi 0 (Or.inl rfl)
        refine ⟨⟨z,?_⟩⟩
        change (Ax w (v z)).card ≤ j
        rw [hz]
        exact pin_drop hi (Or.inl rfl) (rank x)
    have near (x : X) : ∃ a : Z, ∀ z : Z, dist x (a : X) ≤ dist x (z : X) := by
      obtain ⟨z⟩ := hasLower x
      obtain ⟨p,_,hp⟩ := Finset.exists_min_image (Finset.univ : Finset Z)
        (fun a : Z => dist x (a : X)) ⟨z,Finset.mem_univ _⟩
      exact ⟨p,fun y => hp y (Finset.mem_univ _)⟩
    choose a ha using near
    refine step_from_net Z a ha K U hK rfl g hl hd (make_nets pack Q hQ m hm.le) ?_
    let B (i : Fin k) (x : X) : ℝ := if hx : x ∈ Z then g i ⟨x,hx⟩ else 0
    have eqB (x : X) (hx : x ∈ Z) (i : Fin k) : B i x = g i ⟨x,hx⟩ := by simp [B,hx]
    intro c h hh lower
    refine one_pin_local_chart v w j chord rank pins B K (by linarith) ?_ ?_ c h hh ?_
    · intro l x y hx hy
      rw [eqB x hx,eqB y hy]
      exact hl l ⟨x,hx⟩ ⟨y,hy⟩
    · intro x y hx hy
      obtain ⟨i,hi⟩ := hd ⟨x,hx⟩ ⟨y,hy⟩
      refine ⟨i,?_⟩
      rw [eqB x hx,eqB y hy]
      exact hi
    · intro z hz
      exact lower ⟨z,hz⟩

theorem compact_scalar_charts {X : Type*} [PseudoMetricSpace X] {k : ℕ} {K : ℝ}
    (tests : ∀ A : Finset X, ∃ g : Fin k → X → ℝ,
      (∀ i, ∀ x ∈ A, ∀ y ∈ A, |g i x-g i y| ≤ dist x y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∃ i, dist x y ≤ K*|g i x-g i y|) :
    Chart X (Fin k) K := by
  classical
  by_cases hn : Nonempty X
  · obtain ⟨o⟩ := hn
    let B (x : X) := Set.Icc (-dist x o) (dist x o)
    let T := (x : X) → Fin k → ↥(B x)
    have ev (x : X) (i : Fin k) : Continuous (fun t : T => (t x i).val) :=
      continuous_subtype_val.comp ((continuous_apply i).comp (continuous_apply x))
    let diff (z : X × X) (i : Fin k) (t : T) := |(t z.1 i).val-(t z.2 i).val|
    have cont (z : X × X) (i : Fin k) : Continuous (diff z i) :=
      ((ev z.1 i).sub (ev z.2 i)).abs
    let good (z : X × X) : Set T :=
      (⋂ i : Fin k, {t | diff z i t ≤ dist z.1 z.2}) ∩
      (⋃ i : Fin k, {t | dist z.1 z.2 ≤ K*diff z i t})
    have closedG (z : X × X) : IsClosed (good z) := by
      apply IsClosed.inter
      · exact isClosed_iInter (fun i => isClosed_le (cont z i) continuous_const)
      · exact isClosed_iUnion_of_finite (fun i =>
          isClosed_le continuous_const (continuous_const.mul (cont z i)))
    have finiteGood (A : Finset (X × X)) : ∃ t : T, ∀ z ∈ A, t ∈ good z := by
      let S := insert o ((A.image Prod.fst) ∪ (A.image Prod.snd))
      have ho : o ∈ S := Finset.mem_insert_self ..
      obtain ⟨g,hl,hd⟩ := tests S
      let t (x : X) (i : Fin k) : ↥(B x) :=
        if hx : x ∈ S then ⟨g i x-g i o,abs_le.mp (hl i x hx o ho)⟩
        else ⟨0,neg_nonpos.mpr dist_nonneg,dist_nonneg⟩
      refine ⟨t,?_⟩
      intro z hz
      have hx : z.1 ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      have hy : z.2 ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
      have eqd (i : Fin k) : diff z i t = |g i z.1-g i z.2| := by
        simp only [diff,t,dif_pos hx,dif_pos hy,sub_sub_sub_cancel_right]
      constructor
      · apply Set.mem_iInter.mpr
        intro i
        change diff z i t ≤ _
        rw [eqd]
        exact hl i _ hx _ hy
      · obtain ⟨i,hi⟩ := hd _ hx _ hy
        apply Set.mem_iUnion.mpr
        exact ⟨i,by change _ ≤ K*diff z i t; rwa [eqd]⟩
    have common : ∃ t : T, ∀ z, t ∈ good z := by
      by_contra! h
      let U (z : X × X) : Set T := (good z)ᶜ
      have cover : (Set.univ : Set T) ⊆ ⋃ z, U z := by
        intro t _
        obtain ⟨z,hz⟩ := h t
        exact Set.mem_iUnion.mpr ⟨z,hz⟩
      obtain ⟨A,hA⟩ := isCompact_univ.elim_finite_subcover U
        (fun z => (closedG z).isOpen_compl) cover
      obtain ⟨t,ht⟩ := finiteGood A
      obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hA (Set.mem_univ t))
      obtain ⟨ha,hbad⟩ := Set.mem_iUnion.mp hz
      exact hbad (ht z ha)
    obtain ⟨t,ht⟩ := common
    refine ⟨fun i x => (t x i).val,?_,?_⟩
    · intro i x y
      exact Set.mem_iInter.mp (ht (x,y)).1 i
    · intro x y
      exact Set.mem_iUnion.mp (ht (x,y)).2
  · exact ⟨fun _ _ => 0,fun _ x _ => (hn ⟨x⟩).elim,fun x _ => (hn ⟨x⟩).elim⟩

theorem from_finite {b s k : ℕ} {K : ℝ}
    (finiteChart : FiniteResult b s k K) {X : Type} [MetricSpace X] {n : ℕ}
    (v : X → Fin n → ℝ) (w : Fin n → ℝ) (chord : Chord v) (pins : PinClosed v w)
    (pack : Pack X b) (rank : ∀ x, (Ax w (v x)).card ≤ s) : Chart X (Fin k) K := by
  classical
  have inj : Function.Injective v := by
    intro x y he
    apply dist_eq_zero.mp
    have H := chord x y
    rw [he] at H
    simp only [sub_self,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] at H
    nlinarith only [H]
  apply compact_scalar_charts
  intro A
  let B (i : Fin n) : Finset ℝ := insert 0 (insert (w i) (A.image (fun x => v x i)))
  let Y : Set X := {x | ∀ i, v x i ∈ B i}
  let code (x : Y) (i : Fin n) : ↥(B i) := ⟨v x.val i,x.property i⟩
  have hinj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    apply inj
    funext i
    exact congrArg Subtype.val (congrFun he i)
  letI : Finite Y := Finite.of_injective code hinj
  letI : Fintype Y := Fintype.ofFinite Y
  have hA (x : X) (hx : x ∈ A) : x ∈ Y := fun i =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  let vY (x : Y) := v x.val
  have py : PinClosed vY w := by
    intro x i hi t ht
    obtain ⟨z,hz⟩ := pins x.val i hi t ht
    have mem : z ∈ Y := by
      intro l
      rw [hz]
      by_cases he : l = i
      · subst l
        rw [Function.update_self]
        rcases ht with e | e <;> simp [e,B]
      · rw [Function.update_of_ne he]
        exact x.property l
    exact ⟨⟨z,mem⟩,hz⟩
  obtain ⟨g,hl,hd⟩ := finiteChart vY w (fun x y => chord x.val y.val)
    py (pack_sub pack Y) (fun x => rank x.val)
  let G (i : Fin k) (x : X) := if hx : x ∈ Y then g i ⟨x,hx⟩ else 0
  have eqG (i : Fin k) (x : X) (hx : x ∈ Y) : G i x = g i ⟨x,hx⟩ := by simp [G,hx]
  refine ⟨G,?_,?_⟩
  · intro i x hx y hy
    rw [eqG i x (hA x hx),eqG i y (hA y hy)]
    exact hl i ⟨x,hA x hx⟩ ⟨y,hA y hy⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := hd ⟨x,hA x hx⟩ ⟨y,hA y hy⟩
    refine ⟨i,?_⟩
    rw [eqG i x (hA x hx),eqG i y (hA y hy)]
    exact hi

theorem scalar_to_chord {X : Type*} [PseudoMetricSpace X] {k : ℕ} {K : ℝ}
    (hK : 0 < K) (C : Chart X (Fin k) K) :
    ∃ f : X → EuclideanSpace ℝ (Fin k), ∀ x y,
      dist x y/K ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ Real.sqrt (k : ℝ)*dist x y := by
  classical
  obtain ⟨g,hl,hd⟩ := C
  let f (x : X) : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i => g i x)
  have he (x y : X) : dist (f x) (f y)^2 = ∑ i, (g i x-g i y)^2 := by
    rw [EuclideanSpace.dist_eq]
    simp only [f,Real.dist_eq,sq_abs]
    exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  refine ⟨f,fun x y => ⟨?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hd x y
    have H : |g i x-g i y| ≤ dist (f x) (f y) := by
      apply (sq_le_sq₀ (abs_nonneg _) dist_nonneg).mp
      rw [sq_abs,he]
      exact Finset.single_le_sum (f := fun t => (g t x-g t y)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_comm (dist (f x) (f y)) K] using
      hi.trans (mul_le_mul_of_nonneg_left H hK.le)
  · apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg)).mp
    rw [he,mul_pow,Real.sq_sqrt (Nat.cast_nonneg k)]
    calc
      _ ≤ ∑ _i : Fin k, dist x y^2 := Finset.sum_le_sum (fun i _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hl i x y) 2)
      _ = _ := by simp

theorem uniform_pin_closed (b s : ℕ) :
    ∃ k : ℕ, ∃ a D : ℝ, 0 < a ∧ 1 ≤ D ∧
      ∀ (S : Set RealL2) {n : ℕ} (v : S → Fin n → ℝ) (w : Fin n → ℝ),
        DoublingAtMost S b → Chord v → PinClosed v w → (∀ x, (Ax w (v x)).card ≤ s) →
        ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
          a*dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D*a*dist x y := by
  obtain ⟨k,K,hK,H⟩ := finite_rank_induction b s
  have hpos : 0 < K := by linarith
  let D := max 1 (K*Real.sqrt (k:ℝ))
  have hupper : Real.sqrt (k:ℝ) ≤ D*(1/K) := by
    rw [one_div,← div_eq_mul_inv]
    apply (le_div_iff₀ hpos).mpr
    rw [mul_comm]
    exact le_max_right ..
  refine ⟨k,1/K,D,by positivity,le_max_left ..,?_⟩
  intro S n v w hb chord pins rank
  have pack : Pack S b := fun m x t ht A hball hsep =>
    prism_pack_labels hb id t ht m x A hball hsep
  obtain ⟨f,hf⟩ := scalar_to_chord hpos (from_finite H v w chord pins pack rank)
  refine ⟨f,fun x y => ⟨?_,(hf x y).2.trans (mul_le_mul_of_nonneg_right hupper dist_nonneg)⟩⟩
  calc
    (1/K)*dist x y = dist x y/K := by ring
    _ ≤ _ := (hf x y).1

def InBox {n : ℕ} (w v : Fin n → ℝ) : Prop := ∀ i, 0 ≤ v i ∧ v i ≤ w i

def FillsFaces {X : Type*} {n : ℕ} (v : X → Fin n → ℝ) (w : Fin n → ℝ) : Prop :=
  (∀ x, InBox w (v x)) ∧ ∀ x y, InBox w y →
    (∀ i, v x i = 0 ∨ v x i = w i → y i = v x i) → ∃ z, v z = y

theorem fills_of_union {X : Type*} {n : ℕ} (v : X → Fin n → ℝ) (w : Fin n → ℝ)
    (C : Set (Finset (Fin n) × Finset (Fin n)))
    (spec : ∀ y, (∃ x, v x = y) ↔ InBox w y ∧
      ∃ p ∈ C, (∀ i ∈ p.1, y i = 0) ∧ (∀ i ∈ p.2, y i = w i)) :
    FillsFaces v w := by
  refine ⟨fun x => ((spec _).mp ⟨x,rfl⟩).1,?_⟩
  intro x y hy agree
  obtain ⟨_,p,hp,hz,hw⟩ := (spec _).mp ⟨x,rfl⟩
  exact (spec y).mpr ⟨hy,p,hp,
    fun i hi => (agree i (Or.inl (hz i hi))).trans (hz i hi),
    fun i hi => (agree i (Or.inr (hw i hi))).trans (hw i hi)⟩

theorem move_one {X : Type*} {n : ℕ} {v : X → Fin n → ℝ} {w : Fin n → ℝ}
    (fill : FillsFaces v w) (x : X) (i : Fin n) (hi : i ∈ Ax w (v x))
    (t : ℝ) (ht : 0 ≤ t ∧ t ≤ w i) :
    ∃ z, v z = Function.update (v x) i t := by
  classical
  apply fill.2 x
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hj] using fill.1 x j
  · intro j he
    have hji : j ≠ i := by
      intro h; subst j
      exact he.elim (mem_ax.mp hi).1 (mem_ax.mp hi).2
    exact Function.update_of_ne hji _ _

theorem endpoint_pin {X : Type*} {n : ℕ} {v : X → Fin n → ℝ} {w : Fin n → ℝ}
    (fill : FillsFaces v w) : PinClosed v w := by
  intro x i hi t ht
  apply move_one fill x i hi
  have hw := (fill.1 x i).1.trans (fill.1 x i).2
  rcases ht with h | h <;> rw [h] <;> exact ⟨by linarith,by linarith⟩

theorem rank_le_doubling {S : Set RealL2} {b n : ℕ} (hb : DoublingAtMost S b)
    (v : S → Fin n → ℝ) (w : Fin n → ℝ) (chord : Chord v)
    (fill : FillsFaces v w) (x : S) : (Ax w (v x)).card ≤ b := by
  classical
  let A := Ax w (v x)
  change A.card ≤ b
  by_cases hn : A.Nonempty
  · obtain ⟨o,ho,hmin⟩ := Finset.exists_min_image A (v x) hn
    let ε := v x o
    have hε : 0 < ε := lt_of_le_of_ne (fill.1 x o).1 (mem_ax.mp ho).1.symm
    have move (i : Fin n) : ∃ z : S, i ∈ A → v z = Function.update (v x) i (v x i-ε) := by
      by_cases hi : i ∈ A
      · obtain ⟨z,hz⟩ := move_one fill x i hi (v x i-ε)
          ⟨sub_nonneg.mpr (hmin i hi),(sub_le_self _ hε.le).trans (fill.1 x i).2⟩
        exact ⟨z,fun _ => hz⟩
      · exact ⟨x,fun h => (hi h).elim⟩
    choose p hp using move
    have near (i : Fin n) (hi : i ∈ A) : dist (p i) x ≤ ε := by
      apply (sq_le_sq₀ dist_nonneg hε.le).mp
      rw [chord (p i) x,hp i hi,Finset.sum_eq_single i]
      · simp only [Function.update_self]
        nlinarith
      · intro j _ hj
        simp [Function.update_of_ne hj]
      · simp
    have sep (i : Fin n) (hi : i ∈ A) (j : Fin n) (hj : j ∈ A) (hne : i ≠ j) :
        2*(2*ε/3) ≤ dist (p i) (p j) := by
      apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
      rw [chord (p i) (p j)]
      calc
        _ ≤ 2*ε^2 := by nlinarith only [sq_nonneg ε]
        _ = ∑ k ∈ ({i,j} : Finset (Fin n)), (v (p i) k-v (p j) k)^2 := by
          rw [hp i hi,hp j hj]
          simp [hne,hne.symm] <;> ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    have H := prism_pack_labels hb p (2*ε/3) (by positivity) 1 x A
      (fun i hi => by rw [pow_one]; linarith only [near i hi,hε]) sep
    simpa only [pow_one] using H
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp

theorem uniform_union_of_box_faces (b : ℕ) :
    ∃ k : ℕ, ∃ a D : ℝ, 0 < a ∧ 1 ≤ D ∧
      ∀ (S : Set RealL2) {n : ℕ} (v : S → Fin n → ℝ) (w : Fin n → ℝ)
        (C : Set (Finset (Fin n) × Finset (Fin n))),
        DoublingAtMost S b → Chord v →
        (∀ y, (∃ x, v x = y) ↔ InBox w y ∧
          ∃ p ∈ C, (∀ i ∈ p.1, y i = 0) ∧ (∀ i ∈ p.2, y i = w i)) →
        ∃ f : S → EuclideanSpace ℝ (Fin k), ∀ x y,
          a*dist x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ D*a*dist x y := by
  obtain ⟨k,a,D,ha,hD,H⟩ := uniform_pin_closed b b
  refine ⟨k,a,D,ha,hD,?_⟩
  intro S n v w C hb chord spec
  have fill := fills_of_union v w C spec
  exact H S v w hb chord (endpoint_pin fill) (rank_le_doubling hb v w chord fill)

end
end BoxFaces
```
