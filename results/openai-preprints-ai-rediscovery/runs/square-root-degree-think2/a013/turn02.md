```lean
namespace FreeTerminal

noncomputable section

private def flipAll (ι : Type*) : Cube ι ≃ Cube ι where
  toFun x i := !(x i)
  invFun x i := !(x i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem flip_sign {ι : Type*} (x : Cube ι) (i : ι) :
    sign (flipAll ι x i) = -sign (x i) := by
  cases h : x i <;> norm_num [flipAll, sign, h]

private theorem even_coeff_zero {ι : Type*} [Fintype ι]
    (v : Cube ι → ℝ) (hv : ∀ x, v (flipAll ι x) = -v x)
    (s : Finset ι) (he : Even s.card) : fourierCoeff v s = 0 := by
  classical
  have hc (x : Cube ι) : character s (flipAll ι x) = character s x := by
    have h (i : ι) : sign (flipAll ι x i) = (-1 : ℝ) * sign (x i) := by
      rw [flip_sign]; ring
    obtain ⟨k, hk⟩ := he
    have hp : (-1 : ℝ) ^ s.card = 1 := by
      rw [hk, pow_add, ← mul_pow]
      norm_num
    simp only [character, h, Finset.prod_mul_distrib, Finset.prod_const, hp, one_mul]
  let G (x : Cube ι) := v x * character s x
  have hG (x : Cube ι) : G (flipAll ι x) = -G x := by
    simp [G, hv, hc]
  have hs := (flipAll ι).sum_comp G
  simp_rw [hG, Finset.sum_neg_distrib] at hs
  have hz : (∑ x, G x) = 0 := by linarith only [hs]
  rw [coeffAvg (inferInstance : Fintype (Cube ι)), average]
  change _ * (∑ x, G x) = 0
  rw [hz, mul_zero]

private def eL (ι κ : Type*) : ι ↪ ι ⊕ κ :=
  ⟨Sum.inl, fun _ _ h => by simpa using h⟩

private def eR (ι κ : Type*) : κ ↪ ι ⊕ κ :=
  ⟨Sum.inr, fun _ _ h => by simpa using h⟩

private theorem eL_apply (ι κ : Type*) (i : ι) :
    eL ι κ i = Sum.inl i := rfl

private theorem eR_apply (ι κ : Type*) (j : κ) :
    eR ι κ j = Sum.inr j := rfl

private def join {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) : Finset (ι ⊕ κ) :=
  s.map (eL ι κ) ∪ t.map (eR ι κ)

private theorem separate {ι κ : Type*} (s : Finset ι) (t : Finset κ) :
    Disjoint (s.map (eL ι κ)) (t.map (eR ι κ)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ht
  cases hj

private theorem join_card {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) : (join s t).card = s.card + t.card := by
  simp [join, Finset.card_union_of_disjoint (separate s t)]

private theorem join_all {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset (ι ⊕ κ)) : ∃ s t, S = join s t := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp [join]⟩
  | @insert a S ha ih =>
    obtain ⟨s, t, rfl⟩ := ih
    cases a with
    | inl i =>
      refine ⟨insert i s, t, ?_⟩
      ext z
      simp only [join, Finset.map_insert, eL_apply, Finset.mem_union,
        Finset.mem_insert] <;> tauto
    | inr j =>
      refine ⟨s, insert j t, ?_⟩
      ext z
      simp only [join, Finset.map_insert, eR_apply, Finset.mem_union,
        Finset.mem_insert] <;> tauto

private def split (ι κ : Type*) : Cube (ι ⊕ κ) ≃ Cube ι × Cube κ where
  toFun x := (fun i => x (.inl i), fun j => x (.inr j))
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext z; cases z <;> rfl
  right_inv p := by cases p; rfl

private def block {ι κ : Type*} (a : Cube ι → ℝ) (b : Cube κ → ℝ)
    (x : Cube (ι ⊕ κ)) : ℝ :=
  a (fun i => x (.inl i)) * b (fun j => x (.inr j))

private theorem avg_block {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : Cube ι → ℝ) (b : Cube κ → ℝ) :
    average (block a b) = average a * average b := by
  let e := split ι κ
  have hs : (∑ x, block a b x) = ∑ p : Cube ι × Cube κ, a p.1 * b p.2 :=
    e.sum_comp (fun p => a p.1 * b p.2)
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod] at hc
  unfold average
  rw [hs, hc, Nat.cast_mul, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  simp [mul_comm, mul_assoc, mul_left_comm]

private theorem coeff_block {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (a : Cube ι → ℝ) (b : Cube κ → ℝ) (s : Finset ι) (t : Finset κ) :
    fourierCoeff (block a b) (join s t) = fourierCoeff a s * fourierCoeff b t := by
  have hc (x : Cube (ι ⊕ κ)) : character (join s t) x =
      character s (fun i => x (.inl i)) * character t (fun j => x (.inr j)) := by
    unfold character join
    rw [Finset.prod_union (separate s t)]
    simp only [Finset.prod_map, eL_apply, eR_apply]
  rw [coeffAvg (inferInstance : Fintype (Cube (ι ⊕ κ))),
    coeffAvg (inferInstance : Fintype (Cube ι)),
    coeffAvg (inferInstance : Fintype (Cube κ)), ← avg_block]
  apply congrArg average
  funext x
  rw [hc]
  unfold block
  ring

private theorem coeff_add' {ι : Type*} [Fintype ι] (a b : Cube ι → ℝ) (s : Finset ι) :
    fourierCoeff (fun x => a x + b x) s = fourierCoeff a s + fourierCoeff b s := by
  classical
  simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average,
    add_mul, Finset.sum_add_distrib, mul_add]

private theorem empty_coeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Cube ι → ℝ) : fourierCoeff a ∅ = average a := by
  rw [coeffAvg (inferInstance : Fintype (Cube ι))]
  simp [character]

private theorem supported_card {ι : Type*} [Fintype ι] (a : Cube ι → ℝ)
    (s : Finset ι) (hs : fourierCoeff a s ≠ 0) : s.card ≤ fourierDegree a := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)

def score {n : ℕ} (x : Cube (Fin n)) : ℝ := ∑ i, sign (x i)

theorem seed_from_ternary_router {n m d : ℕ} (i₀ : Fin n)
    (g : Cube (Fin m) → ℝ) (hg : IsBoolean g) (hg₀ : average g = 0)
    (h : Cube (Fin n) → ℝ)
    (ht : ∀ x, h x = -1 ∨ h x = 0 ∨ h x = 1)
    (he : ∀ x, h (fun i => !(x i)) = h x)
    (hd : Odd d) (hn : n ≤ d + 1) (hcost : fourierDegree h + fourierDegree g ≤ d) :
    ∃ F : Cube (Fin n ⊕ Fin m) → ℝ, IsBoolean F ∧ average F = 0 ∧
      fourierDegree F ≤ d ∧ singletonSum F =
        average (fun x => if h x = 0 then |score x| else 0) +
          average h * singletonSum g := by
  classical
  let vote (x : Cube (Fin n)) : ℝ :=
    if score x = 0 then sign (x i₀) else if 0 < score x then 1 else -1
  let v (x : Cube (Fin n)) : ℝ := if h x = 0 then vote x else 0
  have hscore (x : Cube (Fin n)) : score (flipAll _ x) = -score x := by
    simp [score, flip_sign, Finset.sum_neg_distrib]
  have hvote (x : Cube (Fin n)) : vote (flipAll _ x) = -vote x := by
    rcases lt_trichotomy (score x) 0 with hx | hx | hx
    · simp [vote, hscore, hx.ne, not_lt.mpr hx.le, hx]
    · simp [vote, hscore, hx, flip_sign]
    · simp [vote, hscore, hx.ne', not_lt.mpr hx.le, hx]
  have hv (x : Cube (Fin n)) : v (flipAll _ x) = -v x := by
    have he' : h (flipAll _ x) = h x := he x
    by_cases hz : h x = 0 <;> simp [v, he', hz, hvote]
  have hvbool (x : Cube (Fin n)) : vote x = -1 ∨ vote x = 1 := by
    by_cases hz : score x = 0
    · cases hb : x i₀ <;> norm_num [vote, hz, sign, hb]
    · by_cases hp : 0 < score x <;> simp [vote, hz, hp]
  let F (x : Cube (Fin n ⊕ Fin m)) :=
    block v (fun _ : Cube (Fin m) => (1 : ℝ)) x + block h g x
  have law (s : Finset (Fin n)) (t : Finset (Fin m)) :
      fourierCoeff F (join s t) =
        fourierCoeff v s * (if (∅ : Finset (Fin m)) = t then 1 else 0) +
          fourierCoeff h s * fourierCoeff g t := by
    have ho : (fun _ : Cube (Fin m) => (1 : ℝ)) = character ∅ := by
      funext x; simp [character]
    dsimp only [F]
    rw [coeff_add', coeff_block, coeff_block, ho, pack_coeff_ch]
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro x
    let a : Cube (Fin n) := fun i => x (.inl i)
    let b : Cube (Fin m) := fun j => x (.inr j)
    change v a * 1 + h a * g b = -1 ∨ v a * 1 + h a * g b = 1
    rcases ht a with hh | hh | hh
    · rcases hg b with hb | hb <;> norm_num [v, hh, hb]
    · simpa [v, hh] using hvbool a
    · rcases hg b with hb | hb <;> norm_num [v, hh, hb]
  · have hh := law ∅ ∅
    have hz : fourierCoeff v ∅ = 0 := even_coeff_zero v hv ∅ (by simp)
    rw [hz, empty_coeff g, hg₀] at hh
    simpa [join, empty_coeff] using hh
  · apply Finset.sup_le
    intro S hS
    have hne := (Finset.mem_filter.mp hS).2
    obtain ⟨s, t, rfl⟩ := join_all S
    rw [join_card]
    by_contra! hbig
    have hprod : fourierCoeff h s * fourierCoeff g t = 0 := by
      by_contra hnon
      have ha := supported_card h s (left_ne_zero_of_mul hnon)
      have hb := supported_card g t (right_ne_zero_of_mul hnon)
      omega
    apply hne
    rw [law, hprod, add_zero]
    by_cases ht₀ : (∅ : Finset (Fin m)) = t
    · subst t
      have hsc : s.card ≤ n := by simpa using s.card_le_univ
      have hds : d < s.card := by simpa using hbig
      obtain ⟨k, hk⟩ := hd
      have hev : Even s.card := ⟨k+1, by omega⟩
      simp [even_coeff_zero v hv s hev]
    · simp [ht₀]
  · have hleft (i : Fin n) : fourierCoeff F {Sum.inl i} = fourierCoeff v {i} := by
      simpa [join, eL_apply, empty_coeff, hg₀] using law {i} ∅
    have hright (j : Fin m) :
        fourierCoeff F {Sum.inr j} = average h * fourierCoeff g {j} := by
      simpa [join, eR_apply, empty_coeff] using law ∅ {j}
    have point (x : Cube (Fin n)) : v x * score x =
        if h x = 0 then |score x| else 0 := by
      by_cases hh : h x = 0
      · rcases lt_trichotomy (score x) 0 with hx | hx | hx
        · simp [v, vote, hh, hx.ne, not_lt.mpr hx.le, abs_of_neg hx]
        · simp [v, vote, hh, hx]
        · simp [v, vote, hh, hx.ne', hx, abs_of_pos hx]
      · simp [v, hh]
    have hterm : singletonSum v =
        average (fun x => if h x = 0 then |score x| else 0) := by
      unfold singletonSum
      simp only [coeffAvg (inferInstance : Fintype (Cube (Fin n))), average,
        character, Finset.prod_singleton]
      rw [← Finset.mul_sum, Finset.sum_comm]
      apply congrArg (fun q : ℝ => (Fintype.card (Cube (Fin n)) : ℝ)⁻¹ * q)
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      exact point x
    change (∑ i : Fin n ⊕ Fin m, fourierCoeff F {i}) = _
    rw [Fintype.sum_sum_type]
    simp_rw [hleft, hright]
    rw [← Finset.mul_sum]
    change singletonSum v + average h * singletonSum g = _
    rw [hterm]

end
end FreeTerminal
```
