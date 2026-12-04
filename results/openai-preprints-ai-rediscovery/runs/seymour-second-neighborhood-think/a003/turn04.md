```lean
namespace ThreeLayerGrowth

open scoped Pointwise
open Problem.CollisionCover

variable {G : Type} [AddCommGroup G] [DecidableEq G]

private theorem spill {I : Type} (A T : I → I → Finset G)
    (cd : ∀ s t : Finset G, s.Nonempty → t.Nonempty → (∃ z, z ∉ s + t) →
      s.card + t.card ≤ (s + t).card + 1)
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) :
    (A i j).card + (A i k).card < (T i j).card + (T i k).card := by
  by_contra! hn
  have dj := Finset.card_le_card (direct i j)
  have dk := Finset.card_le_card (direct i k)
  have ej : A i j = T i j := Finset.eq_of_subset_of_card_le (direct i j) (by omega)
  have ek : A i k = T i k := Finset.eq_of_subset_of_card_le (direct i k) (by omega)
  obtain ⟨c, hc⟩ := full hjk
  obtain ⟨d, hd⟩ := full hjk.symm
  obtain ⟨e, he⟩ := full hij.symm
  have ne : c + d ≠ 0 := ori hc hd
  have outside : -e ∉ A i j := fun hh => ori hh he (neg_add_cancel e)
  let D : Finset G := {0, c + d}
  have sub : A i j + D ⊆ A i j := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    have h : b = 0 ∨ b = c + d := by simpa [D] using hb
    rcases h with rfl | rfl
    · simpa using ha
    · have h₁ : a + c ∈ A i k := ek.symm ▸ step ha hc
      rw [ej, ← add_assoc]
      exact step h₁ hd
  have cnt : D.card = 2 := by simp [D, Ne.symm ne]
  have lower := cd (A i j) D (full hij) ⟨0, by simp [D]⟩
    ⟨-e, fun h => outside (sub h)⟩
  have upper := Finset.card_le_card sub
  omega

set_option maxHeartbeats 0 in
theorem three_layer_quadratic (A T : Fin 3 → Fin 3 → Finset G)
    (cd : ∀ s t : Finset G, s.Nonempty → t.Nonempty → (∃ z, z ∉ s + t) →
      s.card + t.card ≤ (s + t).card + 1)
    (diag : ∀ i, A i i = ∅)
    (direct : ∀ i j, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (x : Fin 3 → ℤ) (hx : ∀ i, 0 ≤ x i) :
    (∑ i, x i * ∑ j, gap A T i j * x j) ≤ 0 := by
  have back : ∀ {i k j : Fin 3} {a b : G},
      a ∈ A k i → b ∈ A j k → a + b ∈ T j i := by
    intro i k j a b ha hb
    simpa only [add_comm a b] using step hb ha
  have pair (i j : Fin 3) (hne : i ≠ j) :
      (A i j).card + (A j i).card ≤ (T i i).card + 1 := by
    have sub : A i j + A j i ⊆ T i i := by
      intro z hz
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
      exact step ha hb
    have miss : (0 : G) ∉ A i j + A j i := by
      intro hz
      obtain ⟨a, ha, b, hb, he⟩ := Finset.mem_add.mp hz
      exact ori ha hb he
    exact (cd _ _ (full hne) (full hne.symm) ⟨0, miss⟩).trans
      (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  let w (i j : Fin 3) : ℤ := max 0 (gap A T i j + gap A T j i)
  have budget (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      w i j + w i k ≤ 2 * ((T i i).card : ℤ) := by
    have p := pair i j hij
    have q := pair i k hik
    have a := Finset.card_pos.mpr (full hij)
    have b := Finset.card_pos.mpr (full hij.symm)
    have o := spill A T cd direct @step @full @ori i j k hij hjk
    have n := spill (fun u v => A v u) (fun u v => T v u) cd
      (fun u v => direct v u) @back (fun h => full h.symm)
      (fun ha hb => ori ha hb) i j k hij hjk
    change (A j i).card + (A k i).card < (T j i).card + (T k i).card at n
    have d₁ := Finset.card_le_card (direct i j)
    have d₂ := Finset.card_le_card (direct j i)
    have d₃ := Finset.card_le_card (direct i k)
    have d₄ := Finset.card_le_card (direct k i)
    simp only [w, gap, max_def]
    split_ifs <;> omega
  have weighted (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      (w i j + w i k) * (x i)^2 ≤ (-2 * gap A T i i) * (x i)^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hb := budget i j k hij hik hjk
    have e : gap A T i i = -((T i i).card : ℤ) := by simp [gap, diag]
    rw [e]
    linarith
  have cross (i j : Fin 3) :
      2 * ((gap A T i j + gap A T j i) * x i * x j) ≤
        w i j * ((x i)^2 + (x j)^2) := by
    have h₁ : gap A T i j + gap A T j i ≤ w i j := le_max_right _ _
    have h₂ : 0 ≤ w i j := le_max_left _ _
    nlinarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg (hx i) (hx j)),
      mul_nonneg h₂ (sq_nonneg (x i - x j))]
  have symm (i j : Fin 3) : w i j = w j i := by simp only [w, add_comm]
  have s₀ := weighted 0 1 2 (by decide) (by decide) (by decide)
  have s₁ := weighted 1 0 2 (by decide) (by decide) (by decide)
  have s₂ := weighted 2 0 1 (by decide) (by decide) (by decide)
  rw [symm 1 0] at s₁
  rw [symm 2 0, symm 2 1] at s₂
  simp only [Fin.sum_univ_three]
  nlinarith only [s₀, s₁, s₂, cross 0 1, cross 0 2, cross 1 2]

/-- Summing over the source translations makes each target clone contribute
only through its layer, even when clone counts vary within a layer. -/
theorem lift_layer_test {I : Type} [Fintype I] [Fintype G]
    (A : I → I → Finset G) (diag : ∀ i, A i i = ∅)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (test : ∀ T : I → I → Finset G, (∀ i j, A i j ⊆ T i j) →
      (∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j) →
      ∀ x : I → ℤ, (∀ i, 0 < x i) → ∃ i, (∑ j, gap A T i j * x j) ≤ 0)
    {W : Type} [Fintype W] (p : W → I × G) (hp : Function.Surjective p) :
    let R := fun u v : W => (p v).2 - (p u).2 ∈ A (p u).1 (p v).1
    ∃ v, (firstNeighbors R v).card ≤ (secondNeighbors R v).card := by
  classical
  let R (u v : I × G) : Prop := v.2 - u.2 ∈ A u.1 v.1
  let T (i j : I) := Finset.univ.filter fun z : G =>
    z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z
  have memT {i j : I} {z : G} : z ∈ T i j ↔
      z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z := by
    simp [T]
  have direct (i j : I) : A i j ⊆ T i j := fun _ ha => memT.mpr (Or.inl ha)
  have step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j :=
    fun {_ k _ a b} ha hb => memT.mpr (Or.inr ⟨k,a,b,ha,hb,rfl⟩)
  have hR : IsOriented R := by
    refine ⟨fun v => ?_, fun {u v} huv hvu => ?_⟩
    · simp [R, diag]
    · exact ori (i := u.1) (j := v.1) huv hvu (by abel)
  have both (i : I) (g : G) (v : I × G) :
      v.2 - g ∈ T i v.1 ↔
      v ∈ firstNeighbors R (i,g) ∨ v ∈ secondNeighbors R (i,g) := by
    rw [memT]
    simp only [firstNeighbors, secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (ha | ⟨k,a,b,ha,hb,he⟩)
      · exact Or.inl ha
      · by_cases hv : R (i,g) v
        · exact Or.inl hv
        · have h₁ : R (i,g) (k,g+a) := by
            change (g+a)-g ∈ A i k
            rwa [show g+a-g=a by abel]
          have h₂ : R (k,g+a) v := by
            change v.2-(g+a) ∈ A k v.1
            rw [show v.2-(g+a) = (v.2-g)-a by abel, ← he, show a+b-a=b by abel]
            exact hb
          exact Or.inr ⟨fun eq => hR.asymmetric h₁ (eq ▸ h₂), hv, (k,g+a), h₁, h₂⟩
    · rintro (ha | ⟨_,_,u,ha,hb⟩)
      · exact Or.inl ha
      · exact Or.inr ⟨u.1,u.2-g,v.2-u.2,ha,hb,by abel⟩
  have cnt (s : Finset G) (z : G) :
      (∑ g : G, if z-g ∈ s then (1 : ℤ) else 0) = s.card := by
    let e : G ≃ G := ⟨fun g => z-g, fun g => z-g,
      fun g => by dsimp; abel, fun g => by dsimp; abel⟩
    calc
      _ = ∑ d : G, if d ∈ s then (1 : ℤ) else 0 :=
        e.sum_comp (fun d => if d ∈ s then (1 : ℤ) else 0)
      _ = _ := by
        have hf : Finset.univ.filter (fun d => d ∈ s) = s := by ext; simp
        simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have total (i : I) (v : I × G) :
      (∑ g : G, Problem.signedNeighbor R (i,g) v) = gap A T i v.1 := by
    have term (g : G) : Problem.signedNeighbor R (i,g) v =
        2 * (if v.2-g ∈ A i v.1 then (1 : ℤ) else 0) -
        (if v.2-g ∈ T i v.1 then 1 else 0) := by
      have hf : v ∈ firstNeighbors R (i,g) ↔ v.2-g ∈ A i v.1 := by simp [firstNeighbors,R]
      by_cases h : v ∈ firstNeighbors R (i,g)
      · have hr : R (i,g) v := hf.mp h
        have ns : v ∉ secondNeighbors R (i,g) := by simp [secondNeighbors,hr]
        simp [Problem.signedNeighbor,h,hf.mp h,ns,(both i g v).mpr (Or.inl h)]
      · have ha : v.2-g ∉ A i v.1 := fun hh => h (hf.mpr hh)
        by_cases s : v ∈ secondNeighbors R (i,g)
        · simp [Problem.signedNeighbor,h,ha,s,(both i g v).mpr (Or.inr s)]
        · have ht : v.2-g ∉ T i v.1 := fun hh => ((both i g v).mp hh).elim h s
          simp [Problem.signedNeighbor,h,ha,s,ht]
    simp_rw [term]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, cnt, gap]
  change ∃ v, (firstNeighbors (fun u z : W => R (p u) (p z)) v).card ≤
    (secondNeighbors (fun u z : W => R (p u) (p z)) v).card
  by_contra! hbad
  have positive (i : I) (g : G) : 0 < ∑ b : W, Problem.signedNeighbor R (i,g) (p b) := by
    obtain ⟨u,hu⟩ := hp (i,g)
    have e (b : W) : Problem.signedNeighbor (fun a z : W => R (p a) (p z)) u b =
        Problem.signedNeighbor R (i,g) (p b) := by
      rw [← hu]
      simp only [Problem.signedNeighbor, Problem.secondNeighbors_pullback hR hp u b,
        firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      <;> by_cases hf : R (p u) (p b) <;> by_cases hs : p b ∈ secondNeighbors R (p u)
        <;> simp [hf, hs]
    simp_rw [← e]
    rw [Problem.signedNeighbor_row]
    exact sub_pos.mpr (by exact_mod_cast hbad u)
  let x (j : I) : ℤ := ∑ b : W, if (p b).1 = j then 1 else 0
  have hx (j : I) : 0 < x j := by
    obtain ⟨b,hb⟩ := hp (j,0)
    dsimp only [x]
    exact Finset.sum_pos' (fun c _ => by split <;> decide)
      ⟨b, Finset.mem_univ _, by simp [hb]⟩
  obtain ⟨i, hle⟩ := test T direct @step x hx
  have agg : (∑ k, gap A T i k * x k) = ∑ b : W, gap A T i (p b).1 := by
    simp only [x, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => by simp [mul_ite])
  rw [agg] at hle
  have hpos : 0 < ∑ g : G, ∑ b : W, Problem.signedNeighbor R (i,g) (p b) :=
    Finset.sum_pos' (fun g _ => (positive i g).le) ⟨0, Finset.mem_univ _, positive i 0⟩
  rw [Finset.sum_comm] at hpos
  simp_rw [total] at hpos
  exact (not_lt_of_ge hle) hpos

theorem three_layer_blowups [Fintype G] (A : Fin 3 → Fin 3 → Finset G)
    (cd : ∀ s t : Finset G, s.Nonempty → t.Nonempty → (∃ z, z ∉ s + t) →
      s.card + t.card ≤ (s + t).card + 1)
    (diag : ∀ i, A i i = ∅)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {W : Type} [Fintype W] (p : W → Fin 3 × G) (hp : Function.Surjective p) :
    let R := fun u v : W => (p v).2 - (p u).2 ∈ A (p u).1 (p v).1
    ∃ v, (firstNeighbors R v).card ≤ (secondNeighbors R v).card := by
  apply lift_layer_test A diag @ori ?_ p hp
  intro T direct step x hx
  by_contra! h
  have hq := three_layer_quadratic A T cd diag direct @step @full @ori x (fun i => (hx i).le)
  exact (not_lt_of_ge hq) (Finset.sum_pos'
    (fun i _ => mul_nonneg (hx i).le (h i).le)
    ⟨(0 : Fin 3), Finset.mem_univ _, mul_pos (hx 0) (h 0)⟩)

theorem prime_growth {p : ℕ} [Fact p.Prime] (s t : Finset (ZMod p))
    (hs : s.Nonempty) (ht : t.Nonempty) (miss : ∃ z, z ∉ s + t) :
    s.card + t.card ≤ (s + t).card + 1 := by
  obtain ⟨z, hz⟩ := miss
  have ne : s + t ≠ Finset.univ := fun he => hz (by simp [he])
  have hlt : (s + t).card < p := by
    simpa only [Finset.card_univ, ZMod.card] using
      Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ _) ne)
  suffices h : min p (s.card + t.card - 1) ≤ (s + t).card by
    by_contra! hn
    exact (not_lt_of_ge h) (lt_min hlt (by omega))
  first
  | exact ZMod.cauchy_davenport hs ht
  | simpa only [min_comm, ZMod.card] using ZMod.cauchy_davenport hs ht
  | solve_by_elim [ZMod.cauchy_davenport]
  | exact?
  | rw [min_comm]; exact?

end ThreeLayerGrowth
```
