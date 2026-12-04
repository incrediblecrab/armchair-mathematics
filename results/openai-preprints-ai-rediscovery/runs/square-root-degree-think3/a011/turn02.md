```lean
namespace GateChord

private def mux {n : ℕ} (f g : Cube (Fin n) → ℝ) (x : Cube (Fin (n+1))) : ℝ :=
  if x 0 then g (fun i => x i.succ) else f (fun i => x i.succ)

private theorem mux_bool {n : ℕ} {f g : Cube (Fin n) → ℝ}
    (hf : IsBoolean f) (hg : IsBoolean g) : IsBoolean (mux f g) := by
  intro x
  cases h : x 0
  · simpa [mux,h] using hf (fun i => x i.succ)
  · simpa [mux,h] using hg (fun i => x i.succ)

private theorem mux_mean {n : ℕ} (f g : Cube (Fin n) → ℝ) :
    average (mux f g) = (average f + average g)/2 := by
  classical
  let e : Cube (Fin (n+1)) ≃ Bool × Cube (Fin n) :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun z => Fin.cons z.1 z.2
      left_inv := by
        intro x
        funext j
        refine Fin.cases ?_ (fun i => ?_) j <;> rfl
      right_inv := by intro z; cases z; rfl }
  have hc : Fintype.card (Cube (Fin (n+1))) = 2 * Fintype.card (Cube (Fin n)) := by
    simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_congr e
  have hs : (∑ x, mux f g x) = (∑ y, f y) + ∑ y, g y := by
    calc
      _ = ∑ z : Bool × Cube (Fin n), if z.1 then g z.2 else f z.2 :=
        e.sum_comp (fun z => if z.1 then g z.2 else f z.2)
      _ = _ := by simp [Fintype.sum_prod_type,add_comm]
  unfold average
  rw [hc,hs]
  simp only [Nat.cast_mul,Nat.cast_ofNat,mul_inv_rev]
  ring

private def emb (n : ℕ) : Fin n ↪ Fin (n+1) :=
  ⟨Fin.succ, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

@[simp] private theorem emb_apply {n : ℕ} (i : Fin n) : emb n i = i.succ := rfl

private theorem zero_free {n : ℕ} (s : Finset (Fin n)) :
    (0 : Fin (n+1)) ∉ s.map (emb n) := by
  intro h
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp h
  exact Fin.succ_ne_zero i ((emb_apply i).symm.trans hi)

private theorem tail_char {n : ℕ} (s : Finset (Fin n)) (x : Cube (Fin (n+1))) :
    character (s.map (emb n)) x = character s (fun i => x i.succ) := by
  simp only [character,Finset.prod_map,emb_apply]

private theorem mux_coeff {n : ℕ} (f g : Cube (Fin n) → ℝ) (s : Finset (Fin n)) :
    fourierCoeff (mux f g) (s.map (emb n)) = (fourierCoeff f s + fourierCoeff g s)/2 ∧
    fourierCoeff (mux f g) (insert 0 (s.map (emb n))) =
      (fourierCoeff f s - fourierCoeff g s)/2 := by
  classical
  let F (y : Cube (Fin n)) := f y * character s y
  let G (y : Cube (Fin n)) := g y * character s y
  have h₁ : (fun x => mux f g x * character (s.map (emb n)) x) = mux F G := by
    funext x
    rw [tail_char]
    cases h : x 0 <;> simp [mux,F,G,h]
  have h₂ : (fun x => mux f g x * character (insert 0 (s.map (emb n))) x) =
      mux F (fun y => -G y) := by
    funext x
    rw [ch_ins (zero_free s),tail_char]
    cases h : x 0 <;> simp [mux,F,G,h,sign]
  have hn : average (fun y => -G y) = -average G := by
    simp [average,Finset.sum_neg_distrib]
  simp only [coeffAvg (inferInstance : Fintype (Cube (Fin (n+1)))),
    coeffAvg (inferInstance : Fintype (Cube (Fin n))),h₁,h₂,mux_mean,hn]
  constructor
  · rfl
  · simp [F,G,sub_eq_add_neg]

private theorem all_sets {n : ℕ} (s : Finset (Fin (n+1))) :
    ∃ t : Finset (Fin n), s = t.map (emb n) ∨ s = insert 0 (t.map (emb n)) := by
  classical
  let t := Finset.univ.filter (fun i : Fin n => i.succ ∈ s)
  have ht (i : Fin n) : i.succ ∈ t.map (emb n) ↔ i.succ ∈ s := by
    constructor
    · intro hi
      obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp hi
      have he : j = i := (emb n).injective (hji.trans (emb_apply i).symm)
      subst j
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_map.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,emb_apply i⟩
  refine ⟨t,?_⟩
  by_cases h : 0 ∈ s
  · right
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [h]
    · simp [ht]
  · left
    ext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact iff_of_false h (zero_free t)
    · exact (ht i).symm

private theorem above {n : ℕ} (f : Cube (Fin n) → ℝ) (s : Finset (Fin n))
    (h : fourierDegree f < s.card) : fourierCoeff f s = 0 := by
  classical
  by_contra hn
  have hh : s.card ≤ fourierDegree f :=
    Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
  omega

private theorem mux_cap {n d e : ℕ} (f g : Cube (Fin n) → ℝ)
    (hf : fourierDegree f ≤ d) (hg : fourierDegree g ≤ d) (hde : d ≤ e)
    (hex : d+1 ≤ e ∨ f = g) : fourierDegree (mux f g) ≤ e := by
  classical
  apply Finset.sup_le
  intro s hs
  have hn := (Finset.mem_filter.mp hs).2
  obtain ⟨t,ht | ht⟩ := all_sets s
  · subst s
    simp only [Finset.card_map]
    by_contra! h
    exact hn (by rw [(mux_coeff f g t).1,above f t (by omega),above g t (by omega)]; norm_num)
  · subst s
    rw [Finset.card_insert_of_notMem (zero_free t),Finset.card_map]
    by_contra! h
    rcases hex with he | rfl
    · exact hn (by rw [(mux_coeff f g t).2,above f t (by omega),above g t (by omega)]; norm_num)
    · exact hn (by rw [(mux_coeff f f t).2]; ring)

private theorem empty_cf {n : ℕ} (f : Cube (Fin n) → ℝ) :
    fourierCoeff f ∅ = average f := by
  classical
  rw [coeffAvg (inferInstance : Fintype (Cube (Fin n)))]
  simp [character]

private theorem mux_L {n : ℕ} (f g : Cube (Fin n) → ℝ) :
    singletonSum (mux f g) =
      (singletonSum f + singletonSum g + average f - average g)/2 := by
  classical
  have h₀ : fourierCoeff (mux f g) {0} = (average f-average g)/2 := by
    simpa [empty_cf] using (mux_coeff f g ∅).2
  have ht (i : Fin n) : fourierCoeff (mux f g) {i.succ} =
      (fourierCoeff f {i}+fourierCoeff g {i})/2 := by
    simpa only [Finset.map_singleton,emb_apply] using (mux_coeff f g {i}).1
  unfold singletonSum
  rw [Fin.sum_univ_succ,h₀]
  simp_rw [ht,div_eq_mul_inv]
  rw [← Finset.sum_mul,Finset.sum_add_distrib]
  ring

private theorem join {n d : ℕ} (f g : Cube (Fin n) → ℝ)
    (hf : IsBoolean f) (hg : IsBoolean g)
    (df : fourierDegree f ≤ d) (dg : fourierDegree g ≤ d) :
    ∃ h : Cube (Fin (n+1)) → ℝ, IsBoolean h ∧ average h = (average f+average g)/2 ∧
      (singletonSum f+singletonSum g)/2 ≤ singletonSum h ∧ fourierDegree h ≤ d+1 := by
  rcases le_total (average g) (average f) with he | he
  · refine ⟨mux f g,mux_bool hf hg,mux_mean f g,?_,
      mux_cap f g df dg (by omega) (Or.inl le_rfl)⟩
    rw [mux_L]
    linarith
  · refine ⟨mux g f,mux_bool hg hf,?_,?_,
      mux_cap g f dg df (by omega) (Or.inl le_rfl)⟩
    · rw [mux_mean,add_comm (average g)]
    · rw [mux_L]
      linarith

private theorem pad {n N : ℕ} (hn : n ≤ N) (f : Cube (Fin n) → ℝ) (hf : IsBoolean f) :
    ∃ g : Cube (Fin N) → ℝ, IsBoolean g ∧ average g = average f ∧
      singletonSum g = singletonSum f ∧ fourierDegree g ≤ fourierDegree f := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn
  induction k with
  | zero => exact ⟨f,hf,rfl,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨g,hg,hm,hl,hd⟩ := ih
    refine ⟨mux g g,mux_bool hg hg,?_,?_,mux_cap g g hd hd le_rfl (Or.inr rfl)⟩
    · rw [mux_mean,hm]; ring
    · rw [mux_L,hl]; ring

private theorem arity_cap {n : ℕ} (f : Cube (Fin n) → ℝ) : fourierDegree f ≤ n := by
  classical
  apply Finset.sup_le
  intro s _
  simpa using Finset.card_le_univ s

private noncomputable def mu (m b : ℕ) : ℝ := 1 - 2*(b : ℝ)/(2 : ℝ)^m

private theorem fallback (m b : ℕ) (hb : b ≤ 2^m) :
    ∃ h : Cube (Fin m) → ℝ, IsBoolean h ∧ average h = mu m b ∧ 0 ≤ singletonSum h := by
  induction m generalizing b with
  | zero =>
    have hh : b = 0 ∨ b = 1 := by norm_num at hb; omega
    rcases hh with rfl | rfl
    · refine ⟨fun _ => 1,fun _ => Or.inr rfl,?_,?_⟩
      · norm_num [average,Cube,mu]
      · simp [singletonSum]
    · refine ⟨fun _ => -1,fun _ => Or.inl rfl,?_,?_⟩
      · norm_num [average,Cube,mu]
      · simp [singletonSum]
  | succ m ih =>
    let u := min b (2^m)
    let v := b-u
    have hu : u ≤ 2^m := min_le_right _ _
    have hv : v ≤ 2^m := by dsimp [v,u]; rw [pow_succ] at hb; omega
    have huv : u+v = b := by dsimp [v,u]; omega
    obtain ⟨f,hf,ef,lf⟩ := ih u hu
    obtain ⟨g,hg,eg,lg⟩ := ih v hv
    obtain ⟨h,hh,eh,lh,_⟩ := join f g hf hg (arity_cap f) (arity_cap g)
    refine ⟨h,hh,?_,by linarith⟩
    rw [eh,ef,eg,← huv]
    simp only [mu,Nat.cast_add,pow_succ,div_eq_mul_inv,mul_inv_rev]
    ring

theorem dyadic_chord_splice {n m : ℕ} (hmn : m ≤ n)
    (f g : Cube (Fin n) → ℝ) (hf : IsBoolean f) (hg : IsBoolean g)
    (a b : ℕ) (hb : b ≤ 2^m)
    (ef : average f = 1 - 2*(a : ℝ)/(2 : ℝ)^m)
    (eg : average g = 1 - 2*(b : ℝ)/(2 : ℝ)^m)
    (A B : ℝ) (lf : A+B*a ≤ singletonSum f) (lg : A+B*b ≤ singletonSum g)
    (k t : ℕ) (hat : a ≤ t) (htb : t ≤ b) :
    ∃ h : Cube (Fin (n+k)) → ℝ, IsBoolean h ∧
      average h = 1 - 2*(t : ℝ)/(2 : ℝ)^m ∧
      A+B*t - max (singletonSum f) (singletonSum g)*(1/2 : ℝ)^k ≤ singletonSum h ∧
      fourierDegree h ≤ max m (max (fourierDegree f) (fourierDegree g)) + k := by
  let U := max (singletonSum f) (singletonSum g)
  let D := max m (max (fourierDegree f) (fourierDegree g))
  change average f = mu m a at ef
  change average g = mu m b at eg
  change ∃ h : Cube (Fin (n+k)) → ℝ, IsBoolean h ∧ average h = mu m t ∧
    A+B*t-U*(1/2 : ℝ)^k ≤ singletonSum h ∧ fourierDegree h ≤ D+k
  induction k generalizing t with
  | zero =>
    obtain ⟨z,hz,ez,lz⟩ := fallback m t (htb.trans hb)
    obtain ⟨h,hh,eh,lh,dh⟩ := pad hmn z hz
    refine ⟨h,hh,eh.trans ez,?_,(dh.trans (arity_cap z)).trans (le_max_left _ _)⟩
    have ht : A+B*t ≤ U := by
      rcases le_total 0 B with hp | hp
      · have ht' : (t : ℝ) ≤ b := by exact_mod_cast htb
        have hx := mul_le_mul_of_nonneg_left ht' hp
        exact (show A+B*t ≤ A+B*b by linarith only [hx]).trans
          (lg.trans (le_max_right _ _))
      · have ht' : (a : ℝ) ≤ t := by exact_mod_cast hat
        have hx := mul_le_mul_of_nonpos_left ht' hp
        exact (show A+B*t ≤ A+B*a by linarith only [hx]).trans
          (lf.trans (le_max_left _ _))
    rw [pow_zero,mul_one,lh]
    linarith
  | succ k ih =>
    obtain ⟨j,r,hj,har,hrb,hjr⟩ :
        ∃ j r : ℕ, (j = a ∨ j = b) ∧ a ≤ r ∧ r ≤ b ∧ j+r = t+t := by
      by_cases h : t+t ≤ a+b
      · exact ⟨a,t+t-a,Or.inl rfl,by omega,by omega,by omega⟩
      · exact ⟨b,t+t-b,Or.inr rfl,by omega,by omega,by omega⟩
    obtain ⟨p,hp,ep,lp,dp⟩ := ih (t := r) har hrb
    obtain ⟨w,hw,ew,lw,dw⟩ : ∃ w : Cube (Fin n) → ℝ, IsBoolean w ∧
        average w = mu m j ∧ A+B*j ≤ singletonSum w ∧ fourierDegree w ≤ D := by
      rcases hj with h | h
      · subst j
        exact ⟨f,hf,ef,lf,(le_max_left _ _).trans (le_max_right _ _)⟩
      · subst j
        exact ⟨g,hg,eg,lg,(le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨q,hq,eqm,lq,dq⟩ := pad (show n ≤ n+k by omega) w hw
    obtain ⟨h,hh,eh,lh,dh⟩ := join q p hq hp (dq.trans (by omega : fourierDegree w ≤ D+k)) dp
    have he : (j : ℝ)+r = (t : ℝ)+t := by exact_mod_cast hjr
    refine ⟨h,hh,?_,?_,by omega⟩
    · rw [eh,eqm,ew,ep]
      unfold mu
      linear_combination -(1/(2 : ℝ)^m)*he
    · rw [lq] at lh
      have hB := congrArg (B * ·) he
      rw [pow_succ]
      nlinarith only [lh,lp,lw,hB]

end GateChord
```
