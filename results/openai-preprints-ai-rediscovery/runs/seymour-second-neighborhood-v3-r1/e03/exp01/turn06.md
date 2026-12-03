```lean
namespace InversePruning

variable {V : Type} [Fintype V]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (v : V) : ℚ :=
  (firstNeighbors r v).sum w - (secondNeighbors r v).sum w

def Obstruct (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ v, 0 < w v) ∧ ∀ v, 0 < gap r w v

noncomputable def edges (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMin (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → (edges s).card < (edges r).card → ¬ Obstruct s

theorem gap_comb (r : V → V → Prop) (p q : ℚ) (x y : V → ℚ) (v : V) :
    gap r (fun i => p * x i + q * y i) v = p * gap r x v + q * gap r y v := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem memF {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by classical simp [firstNeighbors]

private theorem memS {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical simp [secondNeighbors]

theorem unchanged_tail {r s : V → V → Prop} {i : V}
    (hsub : ∀ a b, s a b → r a b) (hrow : ∀ b, r i b → s i b)
    {z : V → ℚ} (hz : ∀ b, 0 ≤ z b) : gap r z i ≤ gap s z i := by
  have hf : firstNeighbors s i = firstNeighbors r i := by
    ext b
    rw [memF, memF]
    exact ⟨hsub i b, hrow b⟩
  have hs : secondNeighbors s i ⊆ secondNeighbors r i := by
    intro b hb
    obtain ⟨hne, hn, c, hic, hcb⟩ := memS.mp hb
    exact memS.mpr ⟨hne, fun h => hn (hrow b h), c, hsub i c hic, hsub c b hcb⟩
  unfold gap
  rw [hf]
  exact sub_le_sub_left (Finset.sum_le_sum_of_subset_of_nonneg hs (fun b _ _ => hz b)) _

theorem pair_dual (f g : V → ℚ)
    (h : ∀ (j k : V) (a b : ℚ), 0 ≤ a → 0 ≤ b →
      0 < a * f j + b * f k → a * g j + b * g k ≤ 0) :
    ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧ ∀ k, p * f k + q * g k ≤ 0 := by
  classical
  by_cases hex : ∃ j, 0 < f j
  · let S := Finset.univ.filter fun j => 0 < f j
    have mem (j : V) : j ∈ S ↔ 0 < f j := by simp [S]
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S (fun k => -g k / f k)
      ⟨j₀, (mem j₀).mpr hj₀⟩
    have hfj := (mem j).mp hj
    have hgj : g j ≤ 0 := by
      simpa using h j j 1 0 zero_le_one le_rfl (by simpa using hfj)
    let p := -g j / f j
    have hp : 0 ≤ p := div_nonneg (neg_nonneg.mpr hgj) hfj.le
    have he : g j = -p * f j := by
      have hh : p * f j = -g j := (eq_div_iff hfj.ne').mp rfl
      linarith
    refine ⟨p, 1, hp, zero_le_one, by linarith, fun k => ?_⟩
    rw [one_mul]
    by_cases hfk : 0 < f k
    · have hle : p ≤ -g k / f k := hmin k ((mem k).mpr hfk)
      linarith [(le_div_iff₀ hfk).mp hle]
    · by_contra! hd
      let d := p * f k + g k
      let a := -f k * (p + 1) + d
      let b := f j * (p + 1)
      have hd' : 0 < d := hd
      have hp' : 0 ≤ p + 1 := by linarith
      have ha : 0 ≤ a := add_nonneg (mul_nonneg (neg_nonneg.mpr (le_of_not_gt hfk)) hp') hd'.le
      have hb : 0 ≤ b := mul_nonneg hfj.le hp'
      have ef : a * f j + b * f k = f j * d := by dsimp only [a, b]; ring
      have eg : a * g j + b * g k = f j * d := by rw [he]; dsimp only [a, b, d]; ring
      have hbad := h j k a b ha hb (ef ▸ mul_pos hfj hd')
      rw [eg] at hbad
      exact (not_lt_of_ge hbad) (mul_pos hfj hd')
  · push_neg at hex
    exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, fun k => by simpa using hex k⟩

theorem two_tail_dual {r s : V → V → Prop} (ho : Obstruct r) (hm : ArcMin r)
    (hs : IsOriented s) (hlt : (edges s).card < (edges r).card)
    (hsub : ∀ a b, s a b → r a b) (v w : V)
    (hrow : ∀ i, i ≠ v → i ≠ w → ∀ b, r i b → s i b)
    (B : Matrix V V ℚ) (hB : ∀ i j, 0 ≤ B i j)
    (hcol : ∀ i j, 0 ≤ gap r (fun a => B a j) i) :
    ∃ p q : ℚ, 0 ≤ p ∧ 0 ≤ q ∧ 0 < p + q ∧
      ∀ j, p * gap s (fun a => B a j) v + q * gap s (fun a => B a j) w ≤ 0 := by
  apply pair_dual
  intro j k a b ha hb hv
  by_contra! hw
  obtain ⟨x, hx, hgx⟩ := ho
  let z := fun i => a * B i j + b * B i k
  have hz (i : V) : 0 ≤ z i := add_nonneg (mul_nonneg ha (hB i j)) (mul_nonneg hb (hB i k))
  have hzv : 0 < gap s z v := by dsimp only [z]; rwa [gap_comb]
  have hzw : 0 < gap s z w := by dsimp only [z]; rwa [gap_comb]
  let t (i : V) := -gap s x i / gap s z i
  let m := max 0 (max (t v) (t w))
  let q := m + 1
  have hm₀ : 0 ≤ m := le_max_left _ _
  have hq : 0 ≤ q := by dsimp only [q]; linarith
  have hm₁ : m < q := by dsimp only [q]; linarith
  have rescue (i : V) (hi : 0 < gap s z i) (ht : t i ≤ m) :
      0 < gap s x i + q * gap s z i := by
    have hdiv : -gap s x i / gap s z i < q := ht.trans_lt hm₁
    linarith [(div_lt_iff₀ hi).mp hdiv]
  apply hm s hs hlt
  refine ⟨fun i => 1 * x i + q * z i, fun i => ?_, fun i => ?_⟩
  · simpa only [one_mul] using add_pos_of_pos_of_nonneg (hx i) (mul_nonneg hq (hz i))
  · rw [gap_comb, one_mul]
    by_cases hiv : i = v
    · subst i
      exact rescue v hzv ((le_max_left _ _).trans (le_max_right _ _))
    by_cases hiw : i = w
    · subst i
      exact rescue w hzw ((le_max_right _ _).trans (le_max_right _ _))
    have hx' := (hgx i).trans_le (unchanged_tail hsub (hrow i hiv hiw) (fun d => (hx d).le))
    have hz' : 0 ≤ gap r z i := by
      dsimp only [z]
      rw [gap_comb]
      exact add_nonneg (mul_nonneg ha (hcol i j)) (mul_nonneg hb (hcol i k))
    exact add_pos_of_pos_of_nonneg hx'
      (mul_nonneg hq (hz'.trans (unchanged_tail hsub (hrow i hiv hiw) hz)))

end InversePruning
```
