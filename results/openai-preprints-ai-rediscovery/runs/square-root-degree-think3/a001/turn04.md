```lean
namespace SignedSubstitution

attribute [local instance] Classical.propDecidable

private theorem av_sum {α β : Type*} [Fintype α] (s : Finset β)
    (g : β → α → ℝ) :
    average (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, average (g i) := by
  unfold average
  rw [Finset.sum_comm, Finset.mul_sum]

private theorem av_left {α : Type*} [Fintype α] (c : ℝ) (g : α → ℝ) :
    average (fun x => c * g x) = c * average g := by
  unfold average
  rw [← Finset.mul_sum]
  ring

private theorem av_right {α : Type*} [Fintype α] (g : α → ℝ) (c : ℝ) :
    average (fun x => g x * c) = average g * c := by
  unfold average
  rw [← Finset.sum_mul]
  ring

private theorem av_add {α : Type*} [Fintype α] (g h : α → ℝ) :
    average (fun x => g x + h x) = average g + average h := by
  simp only [average, Finset.sum_add_distrib, mul_add]

private theorem av_const {α : Type*} [Fintype α] [Nonempty α] (c : ℝ) :
    average (fun _ : α => c) = c := by
  have hc : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card α).ne'
  simp [average, nsmul_eq_mul, hc]

private theorem av_swap {α β : Type*} [Fintype α] [Fintype β] (g : α → β → ℝ) :
    average (fun x => average (g x)) =
      average (fun y => average (fun x => g x y)) := by
  unfold average
  simp only [← Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  ring

private theorem av_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → ℝ) : average (fun x => g (e x)) = average g := by
  unfold average
  rw [Fintype.card_congr e, e.sum_comp g]

private theorem reconstruct {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  have kernel (y : Cube ι) : (∑ s : Finset ι, character s y * character s x) =
      if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    calc
      _ = ∏ i, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        have hu : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
        simp only [hu, character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have hs (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
          norm_num [hs, Cube, Fintype.card_pi]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! hh
            exact h (funext hh)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    _ = ∑ s, average (fun y => (f y * character s y) * character s x) := by
      simp only [av_right, fourierCoeff]
    _ = average (fun y => ∑ s : Finset ι, f y * (character s y * character s x)) := by
      rw [av_sum]
      simp only [mul_assoc]
    _ = average (fun y => f y * (if y = x then (Fintype.card (Cube ι) : ℝ) else 0)) := by
      simp only [← Finset.mul_sum, kernel]
    _ = _ := by
      have hc : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by
        exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Cube ι)).ne'
      simp [average, mul_ite] <;> field_simp [hc]

private theorem av_proj {α β : Type*} [Fintype α] [Fintype β]
    (e : α ↪ β) (g : Cube α → ℝ) :
    average (fun x : Cube β => g (fun i => x (e i))) = average g := by
  classical
  have h (s : Finset α) :
      average (fun x : Cube β => character s (fun i => x (e i))) = average (character s) := by
    have h₁ := CylinderCharge.density_character (fun _ : β => 0) (s.map e)
    have h₂ := CylinderCharge.density_character (fun _ : α => 0) s
    simp [CylinderCharge.density, character] at h₁ h₂ ⊢
    exact h₁.trans h₂.symm
  calc
    _ = average (fun x : Cube β =>
          ∑ s, fourierCoeff g s * character s (fun i => x (e i))) :=
      congrArg average (funext fun x => (reconstruct g _).symm)
    _ = ∑ s, fourierCoeff g s * average (character s) := by
      simp only [av_sum, av_left, h]
    _ = average (fun z : Cube α => ∑ s, fourierCoeff g s * character s z) := by
      simp only [av_sum, av_left]
    _ = _ := congrArg average (funext (reconstruct g))

private def flip {ι : Type*} (u : Cube ι) : Cube ι ≃ Cube ι where
  toFun x i := Bool.xor (u i) (x i)
  invFun x i := Bool.xor (u i) (x i)
  left_inv x := by
    funext i
    change Bool.xor (u i) (Bool.xor (u i) (x i)) = x i
    cases u i <;> cases x i <;> rfl
  right_inv x := by
    funext i
    change Bool.xor (u i) (Bool.xor (u i) (x i)) = x i
    cases u i <;> cases x i <;> rfl

private theorem sx (u v : Bool) : sign (Bool.xor u v) = sign u * sign v := by
  cases u <;> cases v <;> norm_num [sign, Bool.xor]

private theorem coeff_flip {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (u : Cube ι) (s : Finset ι) :
    fourierCoeff (fun x => f (flip u x)) s = character s u * fourierCoeff f s := by
  let G (x : Cube ι) := f (flip u x) * character s x
  have inv (x : Cube ι) : flip u (flip u x) = x := (flip u).left_inv x
  have ch (x : Cube ι) : character s (flip u x) = character s u * character s x := by
    simp [character, flip, sx, Finset.prod_mul_distrib]
  calc
    _ = average (fun x => G (flip u x)) := (av_equiv (flip u) G).symm
    _ = average (fun x => character s u * (f x * character s x)) := by
      apply congrArg average
      funext x
      simp only [G, inv, ch]
      ring
    _ = _ := av_left _ _

private theorem coeff_one {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (i : ι) :
    fourierCoeff f {i} = average (fun x => f x * sign (x i)) := by
  simp [fourierCoeff, character]

private theorem card_bound {ι : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (s : Finset ι) (hs : fourierCoeff f s ≠ 0) : s.card ≤ fourierDegree f := by
  classical
  unfold fourierDegree
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)

private inductive Rep {ι : Type*} (d : ℕ) : (Cube ι → ℝ) → Prop where
  | near (s : Finset ι) (hs : s.card ≤ d) (f : Cube ι → ℝ)
      (hf : ∀ x y : Cube ι, (∀ i ∈ s, x i = y i) → f x = f y) : Rep d f
  | plus {f g : Cube ι → ℝ} (hf : Rep d f) (hg : Rep d g) :
      Rep d (fun x => f x + g x)

private theorem rep_const {ι : Type*} (d : ℕ) (c : ℝ) :
    Rep d (fun _ : Cube ι => c) :=
  .near ∅ (by simp) _ (by intros; rfl)

private theorem rep_mono {ι : Type*} {d b : ℕ} {f : Cube ι → ℝ}
    (hd : d ≤ b) (h : Rep d f) : Rep b f := by
  induction h with
  | near s hs f hf => exact .near s (hs.trans hd) f hf
  | plus _ _ ih₁ ih₂ => exact .plus ih₁ ih₂

private theorem rep_mul {ι : Type*} {d b : ℕ} {f g : Cube ι → ℝ}
    (h : Rep d f) (k : Rep b g) : Rep (d+b) (fun x => f x * g x) := by
  classical
  induction h with
  | near s hs f hf =>
    induction k with
    | near t ht g hg =>
      refine .near (s ∪ t) (le_trans (by apply Finset.card_union_le)
        (Nat.add_le_add hs ht)) _ ?_
      intro x y he
      rw [hf x y (fun i hi => he i (Finset.mem_union_left _ hi)),
          hg x y (fun i hi => he i (Finset.mem_union_right _ hi))]
    | plus _ _ ih₁ ih₂ => simpa only [mul_add] using Rep.plus ih₁ ih₂
  | plus _ _ ih₁ ih₂ => simpa only [add_mul] using Rep.plus ih₁ ih₂

private theorem rep_scale {ι : Type*} {d : ℕ} {f : Cube ι → ℝ} (c : ℝ)
    (h : Rep d f) : Rep d (fun x => c * f x) := by
  simpa only [zero_add] using rep_mul (rep_const 0 c) h

private theorem rep_sum {α ι : Type*} (s : Finset α) {d : ℕ} (g : α → Cube ι → ℝ)
    (h : ∀ i ∈ s, Rep d (g i)) : Rep d (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (rep_const (ι := ι) d 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .plus (h i (by simp)) (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem rep_prod {α ι : Type*} (s : Finset α) (d : α → ℕ)
    (g : α → Cube ι → ℝ) (h : ∀ i, Rep (d i) (g i)) :
    Rep (∑ i ∈ s, d i) (fun x => ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rep_const (ι := ι) 0 1)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using rep_mul (h i) ih

private theorem rep_degree {ι : Type*} [Fintype ι] {d : ℕ} {f : Cube ι → ℝ}
    (h : Rep d f) : fourierDegree f ≤ d := by
  classical
  have van (t : Finset ι) (ht : d < t.card) : fourierCoeff f t = 0 := by
    induction h with
    | near s hs f hf =>
      obtain ⟨i, hit, his⟩ : ∃ i ∈ t, i ∉ s := by
        by_contra! hh
        have sub : t ⊆ s := fun j hj => hh j hj
        exact (not_lt_of_ge ((Finset.card_le_card sub).trans hs)) ht
      let u : Cube ι := fun j => decide (j = i)
      have same : (fun x => f (flip u x)) = f := by
        funext x
        apply hf
        intro j hj
        have ne : j ≠ i := fun he => his (he ▸ hj)
        change Bool.xor (u j) (x j) = x j
        simp [u, ne]
      have val (j : ι) : sign (u j) = if j = i then -1 else 1 := by
        by_cases hj : j = i <;> simp [sign, u, hj]
      have ch : character t u = -1 := by simp [character, val, hit]
      have eq := coeff_flip f u t
      rw [same, ch] at eq
      linarith
    | @plus f g _ _ ih₁ ih₂ =>
      have eq : fourierCoeff (fun x => f x + g x) t =
          fourierCoeff f t + fourierCoeff g t := by simp only [fourierCoeff, add_mul, av_add]
      rw [eq, ih₁, ih₂, add_zero]
  unfold fourierDegree
  apply Finset.sup_le
  intro t ht
  exact le_of_not_gt (fun bad => (Finset.mem_filter.mp ht).2 (van t bad))

private theorem substitute {ι κ : Type*} [Fintype ι] (f : Cube ι → ℝ)
    (Y : Cube κ → Cube ι) (d : ι → ℕ) (D : ℕ)
    (inputs : ∀ i, Rep (d i) (fun x => sign (Y x i)))
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, d i) ≤ D) :
    Rep D (fun x => f (Y x)) := by
  classical
  rw [show (fun x => f (Y x)) =
    (fun x => ∑ s, fourierCoeff f s * character s (Y x)) from
    funext fun x => (reconstruct f (Y x)).symm]
  apply rep_sum
  intro s _
  by_cases hs : fourierCoeff f s = 0
  · simpa only [hs, zero_mul] using rep_const (ι := κ) D 0
  · exact rep_mono (cost s hs) (rep_scale _ (rep_prod s d _ inputs))

private theorem pull {α β : Type*} [Fintype α] (g : Cube α → ℝ)
    (u : Cube α) (k : α → β) :
    Rep (fourierDegree g)
      (fun x : Cube β => g (fun i => Bool.xor (u i) (x (k i)))) := by
  classical
  apply substitute g _ (fun _ => 1)
  · intro i
    refine .near {k i} (by simp) _ ?_
    intro x y hh
    rw [hh (k i) (Finset.mem_singleton_self _)]
  · intro s hs
    simpa using card_bound g s hs

set_option maxHeartbeats 4800000 in
private theorem heterogeneous_aux {ι γ : Type*} [Fintype ι] [Fintype γ]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (e : Sigma κ ≃ γ)
    (f : Cube ι → ℝ) (hf : IsBoolean f) (g : ∀ i, Cube (κ i) → ℝ)
    (hg : ∀ i, IsBoolean (g i)) (D : ℕ)
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, fourierDegree (g i)) ≤ D) :
    ∃ h : Cube γ → ℝ, IsBoolean h ∧ fourierDegree h ≤ D ∧
      (∑ i, fourierCoeff f {i} * singletonSum (g i)) ≤ singletonSum h := by
  classical
  let emb (i : ι) : κ i ↪ γ :=
    ⟨fun j => e ⟨i,j⟩, by
      intro a b he
      have he' : (⟨i,a⟩ : Sigma κ) = ⟨i,b⟩ := e.injective he
      simpa using he'⟩
  let B (x : Cube γ) (i : ι) := decide (g i (fun j => x (emb i j)) = -1)
  have bit (x : Cube γ) (i : ι) : sign (B x i) = g i (fun j => x (emb i j)) := by
    rcases hg i (fun j => x (emb i j)) with h | h <;> norm_num [B, sign, h]
  let A (y : Cube ι) (k : γ) := y (e.symm k).1
  let G (y : Cube ι) (x : Cube γ) := f (flip (B x) y)
  let W (y : Cube ι) (x : Cube γ) := G y (flip (A y) x)
  have deg (y : Cube ι) : fourierDegree (W y) ≤ D := by
    apply rep_degree
    refine substitute f (fun x => flip (B (flip (A y) x)) y)
      (fun i => fourierDegree (g i)) D ?_ cost
    intro i
    have v (x : Cube γ) : sign (flip (B (flip (A y) x)) y i) =
        sign (y i) * g i (fun j => Bool.xor (A y (emb i j)) (x (emb i j))) := by
      change sign (Bool.xor (B (flip (A y) x) i) (y i)) = _
      rw [sx, bit, mul_comm]
      rfl
    simp only [v]
    exact rep_scale _ (pull (g i) (fun j => A y (emb i j)) (emb i))
  have per (i : ι) (j : κ i) :
      average (fun y => fourierCoeff (W y) {e ⟨i,j⟩}) =
        fourierCoeff f {i} * fourierCoeff (g i) {j} := by
    let k := e (⟨i,j⟩ : Sigma κ)
    have shift (y : Cube ι) :
        fourierCoeff (W y) {k} = sign (y i) * fourierCoeff (G y) {k} := by
      simpa only [W, character, Finset.prod_singleton, A, k, Equiv.symm_apply_apply]
        using coeff_flip (G y) (A y) {k}
    have inner (x : Cube γ) : average (fun y => G y x * sign (y i)) =
        sign (B x i) * fourierCoeff f {i} := by
      simpa only [G, coeff_one, character, Finset.prod_singleton] using coeff_flip f (B x) {i}
    have projected : average (fun x : Cube γ => sign (B x i) * sign (x k)) =
        fourierCoeff (g i) {j} := by
      calc
        _ = average (fun x : Cube γ => g i (fun l => x (emb i l)) * sign (x k)) := by
          simp only [bit]
        _ = average (fun z : Cube (κ i) => g i z * sign (z j)) :=
          av_proj (emb i) (fun z => g i z * sign (z j))
        _ = _ := (coeff_one (g i) j).symm
    calc
      _ = average (fun y => average (fun x => (G y x * sign (y i)) * sign (x k))) := by
        apply congrArg average
        funext y
        change fourierCoeff (W y) {k} = _
        rw [shift, coeff_one, ← av_left]
        apply congrArg average
        funext x
        ring
      _ = average (fun x => average (fun y => G y x * sign (y i)) * sign (x k)) := by
        rw [av_swap]
        simp only [av_right]
      _ = fourierCoeff f {i} * average (fun x => sign (B x i) * sign (x k)) := by
        rw [← av_left]
        apply congrArg average
        funext x
        rw [inner]
        ring
      _ = _ := congrArg (fun v : ℝ => fourierCoeff f {i} * v) projected
  have total : average (fun y => singletonSum (W y)) =
      ∑ i, fourierCoeff f {i} * singletonSum (g i) := by
    calc
      _ = ∑ k : γ, average (fun y => fourierCoeff (W y) {k}) :=
        av_sum Finset.univ (fun k (y : Cube ι) => fourierCoeff (W y) {k})
      _ = ∑ p : Sigma κ, average (fun y => fourierCoeff (W y) {e p}) :=
        (e.sum_comp (fun k => average (fun y => fourierCoeff (W y) {k}))).symm
      _ = ∑ i, ∑ j : κ i, average (fun y => fourierCoeff (W y) {e ⟨i,j⟩}) := by
        rw [Fintype.sum_sigma]
      _ = _ := by simp only [per, singletonSum, Finset.mul_sum]
  obtain ⟨y, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Cube ι))
    (fun y => singletonSum (W y)) Finset.univ_nonempty
  refine ⟨W y, fun x => hf _, deg y, ?_⟩
  rw [← total]
  calc
    _ ≤ average (fun _ : Cube ι => singletonSum (W y)) :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun z _ => hmax z (Finset.mem_univ z)) (by positivity)
    _ = _ := av_const _

theorem heterogeneous {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (g : ∀ i, Cube (κ i) → ℝ)
    (hg : ∀ i, IsBoolean (g i)) (D : ℕ)
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, fourierDegree (g i)) ≤ D) :
    ∃ h : Cube (Fin (Fintype.card (Sigma κ))) → ℝ, IsBoolean h ∧
      fourierDegree h ≤ D ∧
      (∑ i, fourierCoeff f {i} * singletonSum (g i)) ≤ singletonSum h :=
  heterogeneous_aux (Fintype.equivFin _) f hf g hg D cost

end SignedSubstitution

theorem P_iff_sharp : P ↔ ∀ n : ℕ, ∀ f : Cube (Fin n) → ℝ, IsBoolean f →
    singletonSum f ≤ Real.sqrt (fourierDegree f) := by
  classical
  constructor
  · rintro ⟨C, hC⟩ n f hf
    by_contra! bad
    let a := singletonSum f
    let d := fourierDegree f
    let b := Real.sqrt (d : ℝ)
    change b < a at bad
    have hb₀ : 0 ≤ b := Real.sqrt_nonneg _
    have ha : 0 < a := hb₀.trans_lt bad
    have hb : 0 < b := by
      by_contra! hz
      have base : a ≤ C*b := hC n f hf
      rw [le_antisymm hz hb₀, mul_zero] at base
      exact ha.not_ge base
    have powers (k : ℕ) : ∃ (m : ℕ) (g : Cube (Fin m) → ℝ),
        IsBoolean g ∧ fourierDegree g ≤ d^(k+1) ∧ a^(k+1) ≤ singletonSum g := by
      induction k with
      | zero => exact ⟨n, f, hf, by simp [d], by simp [a]⟩
      | succ k ih =>
        obtain ⟨m, g, hg, hd, hl⟩ := ih
        have cost (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
            (∑ _i ∈ s, fourierDegree g) ≤ d^(k+1+1) := by
          calc
            _ = s.card * fourierDegree g := by simp
            _ ≤ d * d^(k+1) := Nat.mul_le_mul (SignedSubstitution.card_bound f s hs) hd
            _ = _ := (pow_succ' d (k+1)).symm
        obtain ⟨h, hh, dh, lh⟩ := SignedSubstitution.heterogeneous
          (κ := fun _ : Fin n => Fin m) f hf (fun _ => g) (fun _ => hg) _ cost
        refine ⟨_, h, hh, dh, ?_⟩
        rw [← Finset.sum_mul] at lh
        calc
          a^(k+1+1) = a * a^(k+1) := pow_succ' _ _
          _ ≤ a * singletonSum g := mul_le_mul_of_nonneg_left hl ha.le
          _ ≤ _ := lh
    have root (j : ℕ) : Real.sqrt ((d : ℝ)^j) = b^j := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg d) j), ih, pow_succ]
    have upper (k : ℕ) : a^(k+1) ≤ |C| * b^(k+1) := by
      obtain ⟨m, g, hg, hd, hl⟩ := powers k
      have hd' : (fourierDegree g : ℝ) ≤ (d : ℝ)^(k+1) := by exact_mod_cast hd
      calc
        _ ≤ singletonSum g := hl
        _ ≤ C * Real.sqrt (fourierDegree g) := hC m g hg
        _ ≤ |C| * Real.sqrt ((d : ℝ)^(k+1)) :=
          mul_le_mul (le_abs_self C) (Real.sqrt_le_sqrt hd') (Real.sqrt_nonneg _) (abs_nonneg C)
        _ = _ := by rw [root]
    have hr : 1 < a/b := (lt_div_iff₀ hb).mpr (by simpa using bad)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt |C| hr
    have hk' : |C| < (a/b)^(k+1) := hk.trans_le (by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg (div_nonneg ha.le hb.le) k) hr.le)
    rw [div_pow] at hk'
    exact (not_lt_of_ge (upper k)) ((lt_div_iff₀ (pow_pos hb _)).mp hk')
  · intro h
    exact ⟨1, fun n f hf => by simpa using h n f hf⟩

namespace SignedSubstitution

private def Ach (t z : ℝ) : Prop :=
  ∃ (m : ℕ) (g : Cube (Fin m) → ℝ), IsBoolean g ∧
    (fourierDegree g : ℝ) ≤ t^2 ∧ z ≤ singletonSum g

private theorem weaken {t x y : ℝ} (h : Ach t y) (hxy : x ≤ y) : Ach t x := by
  obtain ⟨m,g,hg,hd,hl⟩ := h
  exact ⟨m,g,hg,hd,hxy.trans hl⟩

private theorem arity {n : ℕ} (g : Cube (Fin n) → ℝ) : fourierDegree g ≤ n := by
  classical
  unfold fourierDegree
  apply Finset.sup_le
  intro s _
  simpa using Finset.card_le_univ s

private theorem zeroAch : Ach 0 0 := by
  let g : Cube (Fin 0) → ℝ := fun _ => 1
  have hd : (fourierDegree g : ℝ) ≤ 0 := by exact_mod_cast arity g
  exact ⟨0,g,fun _ => Or.inr rfl,by simpa using hd,by simp [singletonSum]⟩

private theorem unitAch {t z : ℝ} (ht : 1 ≤ t) (hz : z ≤ 1) : Ach t z := by
  let g : Cube (Fin 1) → ℝ := fun x => sign (x 0)
  have hd : (fourierDegree g : ℝ) ≤ 1 := by exact_mod_cast arity g
  have sqsign (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]
  have hl : singletonSum g = 1 := by
    simp [singletonSum, g, fourierCoeff, character, sqsign, average, Cube, Fintype.card_pi]
  refine ⟨1,g,?_,hd.trans ?_,hz.trans hl.ge⟩
  · intro x
    cases h : x 0 <;> simp [g, sign, h]
  · nlinarith only [ht, sq_nonneg (t-1)]

set_option maxHeartbeats 1600000 in
private theorem growing {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (w : ι → ℝ) (u : ℝ) (hu : 0 < u) (hu' : u < 1)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ u) (hb : ∀ i, 0 ≤ fourierCoeff f {i})
    (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, w i ^ 2) ≤ 1)
    (gain : 1 < ∑ i, fourierCoeff f {i} * w i) : ¬ P := by
  classical
  let a := ∑ i, fourierCoeff f {i} * w i
  have ha : 1 < a := gain
  have join (t c : ℝ) (H : ∀ i, Ach (t*w i) (c*(t*w i))) : Ach t ((c*t)*a) := by
    unfold Ach at H
    choose m g hg hd hl using H
    have bound (s : Finset ι) (hs : fourierCoeff f s ≠ 0) :
        (∑ i ∈ s, fourierDegree (g i)) ≤ ⌊t^2⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_sum]
      calc
        _ ≤ ∑ i ∈ s, (t*w i)^2 := Finset.sum_le_sum fun i _ => hd i
        _ = t^2 * ∑ i ∈ s, w i^2 := by simp only [mul_pow, Finset.mul_sum]
        _ ≤ t^2 := by simpa using mul_le_mul_of_nonneg_left (cost s hs) (sq_nonneg t)
    obtain ⟨h,hh,dh,lh⟩ := heterogeneous (κ := fun i => Fin (m i)) f hf g hg _ bound
    have hd' : (fourierDegree h : ℝ) ≤ (⌊t^2⌋₊ : ℝ) := by exact_mod_cast dh
    refine ⟨_, h, hh, hd'.trans (Nat.floor_le (sq_nonneg t)), ?_⟩
    calc
      _ = ∑ i, fourierCoeff f {i} * (c*(t*w i)) := by
        dsimp only [a]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ ∑ i, fourierCoeff f {i} * singletonSum (g i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hl i) (hb i)
      _ ≤ _ := lh
  let T := insert (1 : ℝ) ((Finset.univ.image w).filter (fun x => 0 < x))
  have hT : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := T.min' hT
  have hδ : 0 < δ := by
    have hm : δ ∈ T := T.min'_mem hT
    rcases Finset.mem_insert.mp hm with he | hp
    · rw [he]; norm_num
    · exact (Finset.mem_filter.mp hp).2
  have hδ₁ : δ ≤ 1 := T.min'_le _ (Finset.mem_insert_self _ _)
  have lower (i : ι) (hi : 0 < w i) : δ ≤ w i :=
    T.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem w (Finset.mem_univ i), hi⟩))
  let R : ℝ := 1/u
  have hR : 1 < R := (lt_div_iff₀ hu).mpr (by simpa using hu')
  have Rpos : 0 < R := zero_lt_one.trans hR
  have cancel : R*u = 1 := div_mul_cancel₀ _ hu.ne'
  have init (k : ℕ) : ∀ t : ℝ, 1 ≤ t → t ≤ R^k → Ach t (δ*t) := by
    induction k with
    | zero =>
      intro t ht hh
      have eq : t = 1 := le_antisymm (by simpa using hh) ht
      exact unitAch ht (by simpa [eq] using hδ₁)
    | succ k ih =>
      intro t ht hh
      by_cases small : δ*t ≤ 1
      · exact unitAch ht small
      have H (i : ι) : Ach (t*w i) (δ*(t*w i)) := by
        by_cases hi : w i = 0
        · simpa only [hi, mul_zero] using zeroAch
        have hp : 0 < w i := lt_of_le_of_ne (hw i).1 (Ne.symm hi)
        apply ih
        · calc
            1 ≤ δ*t := le_of_lt (lt_of_not_ge small)
            _ = t*δ := mul_comm _ _
            _ ≤ t*w i := mul_le_mul_of_nonneg_left (lower i hp) (zero_le_one.trans ht)
        · calc
            t*w i ≤ R^(k+1)*u := mul_le_mul hh (hw i).2 hp.le (pow_nonneg Rpos.le _)
            _ = R^k := by rw [pow_succ, mul_assoc, cancel, mul_one]
      exact weaken (join t δ H)
        (le_mul_of_one_le_right (mul_nonneg hδ.le (zero_le_one.trans ht)) ha.le)
  have seed (t : ℝ) (ht : 1 ≤ t) : Ach t (δ*t) := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt t hR
    exact init k t ht hk.le
  have more (k : ℕ) : ∀ t : ℝ, 1 ≤ t*δ^k → Ach t ((δ*a^k)*t) := by
    induction k with
    | zero => simpa only [pow_zero, mul_one] using seed
    | succ k ih =>
      intro t ht
      have hp : 0 ≤ t := by
        by_contra! hn
        linarith only [ht, mul_nonpos_of_nonpos_of_nonneg hn.le (pow_nonneg hδ.le (k+1))]
      have H (i : ι) : Ach (t*w i) ((δ*a^k)*(t*w i)) := by
        by_cases hi : w i = 0
        · simpa only [hi, mul_zero] using zeroAch
        apply ih
        calc
          1 ≤ t*δ^(k+1) := ht
          _ = (t*δ)*δ^k := by rw [pow_succ]; ring
          _ ≤ (t*w i)*δ^k := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (lower i (lt_of_le_of_ne (hw i).1 (Ne.symm hi))) hp)
            (pow_nonneg hδ.le k)
      rw [show (δ*a^(k+1))*t = ((δ*a^k)*t)*a by rw [pow_succ]; ring]
      exact join t (δ*a^k) H
  intro hP
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/δ) ha
  have hk' : 1 < δ*a^k := by simpa only [mul_comm δ] using (div_lt_iff₀ hδ).mp hk
  let t := (δ^k)⁻¹
  have ht : 0 < t := inv_pos.mpr (pow_pos hδ k)
  obtain ⟨m,g,hg,hd,hl⟩ := more k t (by simp [t, hδ.ne'])
  have upper := (P_iff_sharp.mp hP m g hg).trans
    ((Real.sqrt_le_sqrt hd).trans_eq (Real.sqrt_sq ht.le))
  exact (not_lt_of_ge (hl.trans upper)) (by simpa using mul_lt_mul_of_pos_right hk' ht)

theorem notP_of_weighted {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (hf : IsBoolean f)
    (r : ι → ℝ) (cost : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i^2) ≤ 1)
    (gain : 1 < ∑ i, fourierCoeff f {i} * r i) : ¬ P := by
  classical
  let b (i : ι) := fourierCoeff f {i}
  let v (i : ι) := min |r i| 1
  have hv (i : ι) : 0 ≤ v i := le_min (abs_nonneg _) zero_le_one
  have clip (i : ι) (hi : b i ≠ 0) : v i = |r i| := by
    have hsq : r i^2 ≤ 1 := by simpa using cost {i} hi
    apply min_eq_left
    apply abs_le.mpr
    constructor <;> nlinarith only [hsq, sq_nonneg (r i-1), sq_nonneg (r i+1)]
  let B := ∑ i, |b i| * v i
  have hB : 1 < B := by
    apply gain.trans_le
    apply Finset.sum_le_sum
    intro i _
    change b i * r i ≤ |b i| * v i
    by_cases hi : b i = 0
    · simp [hi]
    · rw [clip i hi, ← abs_mul]
      exact le_abs_self _
  have Bpos : 0 < B := zero_lt_one.trans hB
  have gap : 1/B < 1 := (div_lt_iff₀ Bpos).mpr (by simpa using hB)
  obtain ⟨u,hlo,hhi⟩ := exists_between gap
  have hu : 0 < u := (div_pos zero_lt_one Bpos).trans hlo
  let z : Cube ι := fun i => decide (b i < 0)
  let F : Cube ι → ℝ := fun x => f (flip z x)
  have single (i : ι) : fourierCoeff F {i} = |b i| := by
    change fourierCoeff (fun x => f (flip z x)) {i} = _
    rw [coeff_flip]
    change character {i} z * b i = _
    by_cases h : b i < 0
    · simp [character, z, sign, h, abs_of_neg h]
    · simp [character, z, sign, h, abs_of_nonneg (le_of_not_gt h)]
  apply growing F (fun x => hf _) (fun i => u*v i) u hu hhi
  · intro i
    exact ⟨mul_nonneg hu.le (hv i), by
      simpa using mul_le_mul_of_nonneg_left (min_le_right |r i| (1 : ℝ)) hu.le⟩
  · intro i
    rw [single]
    exact abs_nonneg _
  · intro s hs
    have hs' : fourierCoeff f s ≠ 0 := by
      intro hz
      apply hs
      change fourierCoeff (fun x => f (flip z x)) s = 0
      rw [coeff_flip, hz, mul_zero]
    refine le_trans (Finset.sum_le_sum ?_) (cost s hs')
    intro i _
    have bound : u*v i ≤ |r i| := calc
      _ ≤ 1*v i := mul_le_mul_of_nonneg_right hhi.le (hv i)
      _ ≤ _ := by simpa only [one_mul, v] using (min_le_left |r i| (1 : ℝ))
    calc
      (u*v i)^2 ≤ |r i|^2 := pow_le_pow_left₀ (mul_nonneg hu.le (hv i)) bound 2
      _ = _ := sq_abs _
  · calc
      1 < u*B := (div_lt_iff₀ Bpos).mp hlo
      _ = _ := by
        simp only [B, Finset.mul_sum, single]
        apply Finset.sum_congr rfl
        intro i _
        ring

end SignedSubstitution

theorem P_iff_weighted_test : P ↔
    ∀ (n : ℕ) (f : Cube (Fin n) → ℝ), IsBoolean f → ∀ r : Fin n → ℝ,
      (∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1) →
      (∑ i, fourierCoeff f {i} * r i) ≤ 1 := by
  classical
  constructor
  · intro h n f hf r hc
    exact le_of_not_gt fun hg => SignedSubstitution.notP_of_weighted f hf r hc hg h
  · intro h
    apply P_iff_sharp.mpr
    intro n f hf
    by_contra! bad
    obtain ⟨t, hlt, hgt⟩ := exists_between bad
    have ht : 0 < t := (Real.sqrt_nonneg _).trans_lt hlt
    have hd : (fourierDegree f : ℝ) ≤ t^2 := calc
      _ = (Real.sqrt (fourierDegree f))^2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
    have hc (s : Finset (Fin n)) (hs : fourierCoeff f s ≠ 0) :
        (∑ _i ∈ s, (1/t)^2) ≤ 1 := by
      have hh : (s.card : ℝ) ≤ (fourierDegree f : ℝ) := by
        exact_mod_cast SignedSubstitution.card_bound f s hs
      rw [Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, ← mul_div_assoc, mul_one]
      exact (div_le_iff₀ (pow_pos ht 2)).mpr (by simpa only [one_mul] using hh.trans hd)
    have hh := h n f hf (fun _ => 1/t) hc
    rw [← Finset.sum_mul, ← mul_div_assoc, mul_one] at hh
    change singletonSum f / t ≤ 1 at hh
    exact hgt.not_ge (by simpa only [one_mul] using (div_le_iff₀ ht).mp hh)
```
