```lean
namespace AffineExchange

abbrev Vertex (F : Type*) := (F × F) ⊕ (F × F × Bool)
variable {F : Type*} [Field F] [Fintype F]

def onLine (u l : F × F) : Prop := u.2 = l.1*u.1 + l.2

def through (u : F × F) (s : F) : F × F := (s, u.2-s*u.1)

theorem through_inj (u : F × F) : Function.Injective (through u) :=
  fun _ _ he => congrArg Prod.fst he

theorem on_through (u : F × F) (s : F) : onLine u (through u s) := by
  change u.2 = s*u.1 + (u.2-s*u.1)
  ring

theorem through_of_on {u l : F × F} (h : onLine u l) : through u l.1 = l := by
  apply Prod.ext
  · rfl
  · change u.2-l.1*u.1 = l.2
    change u.2 = l.1*u.1+l.2 at h
    linear_combination h

theorem unique_common_line {u v l k : F × F} (hne : v ≠ u)
    (hu : onLine u l) (hv : onLine v l) (hu' : onLine u k) (hv' : onLine v k) :
    l = k := by
  unfold onLine at *
  have hx : u.1 ≠ v.1 := by
    intro he
    exact hne (Prod.ext he.symm (by rw [hv, hu, he]))
  have he : (l.1-k.1)*(u.1-v.1) = 0 := by
    linear_combination -hu + hv + hu' - hv'
  have hs := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hx))
  exact Prod.ext hs (by rw [hs] at hu; linear_combination hu' - hu)

noncomputable def flag (u l : F × F) : ℝ := by
  classical
  exact if onLine u l then 1 else 0

noncomputable def incident (u : F × F) (L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (onLine u)

theorem mem_incident {u l : F × F} {L : Finset (F × F)} :
    l ∈ incident u L ↔ l ∈ L ∧ onLine u l := by
  classical
  simp only [incident, Finset.mem_filter]

theorem row_sum (u : F × F) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l = ((incident u L).card : ℝ) := by
  classical
  simpa only [flag, incident] using
    (Finset.sum_boole (R := ℝ) (onLine u) L)

theorem row_sum_univ (u : F × F) :
    ∑ l : F × F, flag u l = (Fintype.card F : ℝ) := by
  classical
  rw [row_sum]
  have he : incident u Finset.univ = Finset.univ.image (through u) := by
    ext l
    constructor
    · intro h
      exact Finset.mem_image.mpr
        ⟨l.1, Finset.mem_univ _, through_of_on (mem_incident.mp h).2⟩
    · intro h
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp h
      exact mem_incident.mpr ⟨Finset.mem_univ _, on_through u s⟩
  rw [he, Finset.card_image_of_injective _ (through_inj u), Finset.card_univ]

theorem pair_sum_le {u v : F × F} (hne : v ≠ u) (L : Finset (F × F)) :
    ∑ l ∈ L, flag u l * flag v l ≤ 1 := by
  classical
  let K := L.filter (fun l => onLine u l ∧ onLine v l)
  have he : ∑ l ∈ L, flag u l * flag v l = (K.card : ℝ) := by
    calc
      _ = ∑ l ∈ L, (if onLine u l ∧ onLine v l then (1:ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro l _
        by_cases a : onLine u l <;> by_cases b : onLine v l <;> simp [flag,a,b]
      _ = _ := Finset.sum_boole _ _
  rw [he]
  have hcard : K.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro l hl k hk
    have hl' := (Finset.mem_filter.mp hl).2
    have hk' := (Finset.mem_filter.mp hk).2
    exact unique_common_line hne hl'.1 hl'.2 hk'.1 hk'.2
  exact_mod_cast hcard

def marked (sign : F → Bool) (l : F × F) : Vertex F :=
  .inr (l.1, l.2, sign l.1)

noncomputable def linesOn (W : Finset (Vertex F)) (sign : F → Bool) : Finset (F × F) := by
  classical
  exact Finset.univ.filter (fun l => marked sign l ∈ W)

noncomputable def hitLines (T L : Finset (F × F)) : Finset (F × F) := by
  classical
  exact L.filter (fun l => ∃ u ∈ T, u.2 = l.1*u.1+l.2)

noncomputable def guarded (W : Finset (Vertex F)) (u : F × F) : Finset F := by
  classical
  exact Finset.univ.filter (fun s => ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W)

theorem guarded_row_le {W : Finset (Vertex F)} {T : Finset (F × F)} {u : F × F}
    (hu : u ∈ T) (sign : F → Bool) :
    ((guarded W u).card : ℝ) ≤
      ∑ l ∈ hitLines T (linesOn W sign), flag u l := by
  classical
  rw [row_sum]
  have hsub : (guarded W u).image (through u) ⊆
      incident u (hitLines T (linesOn W sign)) := by
    intro l hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    have hsg : ∀ a : Bool, Sum.inr (s, u.2-s*u.1, a) ∈ W :=
      (Finset.mem_filter.mp hs).2
    have ha := on_through u s
    apply mem_incident.mpr
    refine ⟨Finset.mem_filter.mpr ⟨?_, u, hu, ha⟩, ha⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsg (sign s)⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (through_inj u)] at hc
  exact_mod_cast hc

theorem flag_diag (u l : F × F) : flag u l * flag u l = flag u l := by
  classical
  by_cases h : onLine u l <;> simp [flag, h]

theorem columns_sq (T L : Finset (F × F)) :
    ∑ y ∈ L, (∑ x ∈ T, flag x y)^2 ≤
      (T.card : ℝ) * (T.card - 1 : ℝ) + ∑ y ∈ L, ∑ x ∈ T, flag x y := by
  classical
  calc
    _ = ∑ x ∈ T, ∑ z ∈ T, ∑ y ∈ L, flag x y * flag z y := by
      simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := L) (t := T)]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_comm]
      simp only [mul_comm]
    _ ≤ ∑ x ∈ T, ((T.card - 1 : ℝ) + ∑ y ∈ L, flag x y) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [← Finset.sum_erase_add T _ hx]
      simp only [flag_diag]
      apply add_le_add ?_ le_rfl
      calc
        _ ≤ ∑ _z ∈ T.erase x, (1 : ℝ) := Finset.sum_le_sum (fun z hz =>
          pair_sum_le (Finset.mem_erase.mp hz).1 L)
        _ = _ := by
          have ht : 1 ≤ T.card := Finset.card_pos.mpr ⟨x, hx⟩
          simp [Finset.card_erase_of_mem hx, Nat.cast_sub ht]
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := L)]
      simp [nsmul_eq_mul]; ring

theorem guard_expansion {W : Finset (Vertex F)} {b : ℝ} (hb : 264 ≤ b)
    (hguard : ∀ u : F × F, b/8 ≤ ((guarded W u).card : ℝ))
    {T : Finset (F × F)} (ht : T.Nonempty) (hsmall : (T.card : ℝ) < 4*b)
    (sign : F → Bool) :
    T.card < (hitLines T (linesOn W sign)).card := by
  classical
  let L := hitLines T (linesOn W sign)
  let d := b/8
  let c : F × F → ℝ := fun y => ∑ x ∈ T, flag x y
  change T.card < L.card
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hs : (T.card - 1 : ℝ) < d^2-d := by
    dsimp [d]
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hb)]
  have hm : (T.card : ℝ)*d ≤ ∑ y ∈ L, c y := by
    calc
      _ = ∑ _x ∈ T, d := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ T, ∑ y ∈ L, flag x y := Finset.sum_le_sum
        (fun x hx => (hguard x).trans (guarded_row_le (W := W) hx sign))
      _ = _ := Finset.sum_comm
  have hu : ∑ y ∈ L, (c y)^2 ≤
      (T.card : ℝ)*(T.card-1 : ℝ) + ∑ y ∈ L, c y := columns_sq T L
  have hv : 0 ≤ ∑ y ∈ L, (c y-d)^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : ∑ y ∈ L, (c y-d)^2 =
      (∑ y ∈ L, (c y)^2) - 2*d*(∑ y ∈ L, c y) + (L.card : ℝ)*d^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [he] at hv
  by_contra! hbad
  have hcard : (L.card : ℝ) ≤ T.card := by exact_mod_cast hbad
  have htpos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have h₁ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 2*d-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hcard (sq_nonneg d)
  have h₃ := mul_lt_mul_of_pos_left hs htpos
  nlinarith

theorem unconditional_miss (T Z : Finset (F × F)) (ht : T.Nonempty)
    (havoid : ∀ u ∈ T, ∀ l ∈ Z, ¬ onLine u l) :
    (Z.card : ℝ)*T.card ≤ (Fintype.card F : ℝ)^2*((Fintype.card F : ℝ)-1) := by
  classical
  let L : Finset (F × F) := Finset.univ
  let b : ℝ := Fintype.card F
  let t : ℝ := T.card
  let c : F × F → ℝ := fun y => ∑ x ∈ T, flag x y
  have hsize : (L.card : ℝ) = b^2 := by simp [L, b, pow_two]
  have htpos : 0 < t := by
    change 0 < (T.card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ht
  have hm : ∑ y ∈ L, c y = t*b := by
    change (∑ y : F × F, ∑ x ∈ T, flag x y) = (T.card : ℝ)*(Fintype.card F : ℝ)
    rw [Finset.sum_comm]
    simp [row_sum_univ, nsmul_eq_mul]
  have hu : ∑ y ∈ L, (c y)^2 ≤ t*(t-1)+t*b := by
    rw [← hm]
    exact columns_sq T L
  have he : ∑ y ∈ L, (b*c y-t)^2 =
      b^2*(∑ y ∈ L, (c y)^2) - 2*b*t*(∑ y ∈ L, c y) + (L.card : ℝ)*t^2 := by
    simp only [sub_sq, mul_pow, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc]
    ring
  have hlow : (Z.card : ℝ)*t^2 ≤ ∑ y ∈ L, (b*c y-t)^2 := by
    calc
      _ = ∑ _y ∈ Z, t^2 := by simp [nsmul_eq_mul]
      _ = ∑ y ∈ Z, (b*c y-t)^2 := by
        apply Finset.sum_congr rfl
        intro y hy
        have hzero : c y = 0 := Finset.sum_eq_zero
          (fun x hx => by simp [flag, havoid x hx y hy])
        rw [hzero]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z)
        (fun _ _ _ => sq_nonneg _)
  rw [he, hm, hsize] at hlow
  change (Z.card : ℝ)*t ≤ b^2*(b-1)
  by_contra! hbad
  have h₁ := mul_lt_mul_of_pos_right hbad htpos
  have h₂ := mul_le_mul_of_nonneg_left hu (sq_nonneg b)
  nlinarith

end AffineExchange
```
