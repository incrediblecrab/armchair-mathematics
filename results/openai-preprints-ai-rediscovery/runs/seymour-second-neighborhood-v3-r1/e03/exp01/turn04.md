```lean
namespace InversePruning

variable {V : Type} [Fintype V]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (v : V) : ℚ :=
  (firstNeighbors r v).sum w - (secondNeighbors r v).sum w

def Obstruct (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ v, 0 < w v) ∧ ∀ v, 0 < gap r w v

def OrderMin (_r : V → V → Prop) : Prop :=
  ∀ (W : Type) [Fintype W] [Nonempty W] (s : W → W → Prop), IsOriented s →
    Fintype.card W < Fintype.card V → ¬ Obstruct s

noncomputable def edges (r : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun p => r p.1 p.2

def ArcMin (r : V → V → Prop) : Prop :=
  ∀ s : V → V → Prop, IsOriented s → (edges s).card < (edges r).card → ¬ Obstruct s

private theorem memF {r : V → V → Prop} {a b : V} :
    b ∈ firstNeighbors r a ↔ r a b := by classical simp [firstNeighbors]

private theorem memS {r : V → V → Prop} {a b : V} :
    b ∈ secondNeighbors r a ↔ b ≠ a ∧ ¬ r a b ∧ ∃ c, r a c ∧ r c b := by
  classical simp [secondNeighbors]

private theorem memE {r : V → V → Prop} {p : V × V} :
    p ∈ edges r ↔ r p.1 p.2 := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

private def HasOrder (n : ℕ) : Prop :=
  ∃ (W : Type) (f : Fintype W) (_ : Nonempty W) (s : W → W → Prop),
    @Fintype.card W f = n ∧ IsOriented s ∧ @Obstruct W f s

theorem minimal_of_notP (hn : ¬ P) :
    ∃ (W : Type) (f : Fintype W) (_ : Nonempty W) (s : W → W → Prop),
      IsOriented s ∧ @Obstruct W f s ∧ @OrderMin W f s ∧ @ArcMin W f s := by
  classical
  have hex : ∃ n, HasOrder n := by
    by_contra! h
    apply hn
    intro W f ne s hs
    by_contra! hg
    apply h (Fintype.card W)
    refine ⟨W, f, ne, s, rfl, hs, fun _ => 1, fun _ => zero_lt_one, fun v => ?_⟩
    have hh : ((secondNeighbors s v).card : ℚ) < ((firstNeighbors s v).card : ℚ) := by
      exact_mod_cast hg v
    simpa [gap] using sub_pos.mpr hh
  obtain ⟨W, f, ne, s, hcard, hs, hos⟩ := Nat.find_spec hex
  letI : Fintype W := f
  letI : Nonempty W := ne
  let Q : ℕ → Prop := fun m => ∃ t : W → W → Prop,
    (edges t).card = m ∧ IsOriented t ∧ Obstruct t
  have hex' : ∃ m, Q m := ⟨_, s, rfl, hs, hos⟩
  obtain ⟨r, hm, hr, hor⟩ := Nat.find_spec hex'
  refine ⟨W, f, ne, r, hr, hor, ?_, ?_⟩
  · intro T ft nt t ht hlt hot
    exact Nat.find_min hex (hlt.trans_eq hcard) ⟨T, ft, nt, t, rfl, ht, hot⟩
  · intro t ht hlt hot
    exact Nat.find_min hex' (hlt.trans_eq hm) ⟨t, rfl, ht, hot⟩

theorem gap_comb (r : V → V → Prop) (p q : ℚ) (x y : V → ℚ) (v : V) :
    gap r (fun i => p * x i + q * y i) v = p * gap r x v + q * gap r y v := by
  simp only [gap, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem support_forced {r : V → V → Prop} (hr : IsOriented r) (hm : OrderMin r)
    {w : V → ℚ} (hw : ∀ i, 0 ≤ w i) (hg : ∀ i, 0 < gap r w i) (i : V) : 0 < w i := by
  classical
  by_contra hn
  let T := {a : V // 0 < w a}
  have hex : ∃ a : V, 0 < w a := by
    by_contra! hz
    have he : w = 0 := funext fun a => le_antisymm (hz a) (hw a)
    have hh := hg i
    simp [gap, he] at hh
  obtain ⟨a₀, ha₀⟩ := hex
  letI : Nonempty T := ⟨⟨a₀, ha₀⟩⟩
  let E : T ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hns : ¬ Function.Surjective E := by
    intro hh
    obtain ⟨a, ha⟩ := hh i
    exact hn (ha ▸ a.property)
  have hcard : Fintype.card T < Fintype.card V :=
    Fintype.card_lt_of_injective_not_surjective E E.injective hns
  let s : T → T → Prop := fun a b => r a.val b.val
  have hs : IsOriented s :=
    ⟨fun a => hr.loopless a.val, fun {_ _} hab => hr.asymmetric hab⟩
  apply hm T s hs hcard
  refine ⟨fun a => w a.val, fun a => a.property, fun a => ?_⟩
  have hf : (firstNeighbors s a).map E ⊆ firstNeighbors r a.val := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    exact memF.mpr ((memF (r := s) (a := a) (b := c)).mp hc)
  have hf' : ((firstNeighbors s a).map E).sum w = (firstNeighbors r a.val).sum w := by
    apply Finset.sum_subset hf
    intro b hb hab
    by_contra hne
    have hp : 0 < w b := lt_of_le_of_ne (hw b) (Ne.symm hne)
    have hab' : r a.val b := memF.mp hb
    exact hab (Finset.mem_map.mpr ⟨⟨b, hp⟩, memF.mpr hab', rfl⟩)
  have ht : (secondNeighbors s a).map E ⊆ secondNeighbors r a.val := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨hne, hnac, k, hak, hkc⟩ := memS.mp hc
    exact memS.mpr ⟨fun he => hne (Subtype.ext he), hnac, k.val, hak, hkc⟩
  have ht' := Finset.sum_le_sum_of_subset_of_nonneg ht (fun b _ _ => hw b)
  simp only [Finset.sum_map] at hf' ht'
  change 0 < (firstNeighbors s a).sum (fun b => w (E b)) -
    (secondNeighbors s a).sum (fun b => w (E b))
  rw [hf']
  exact (hg a.val).trans_le (sub_le_sub_left ht' _)

theorem cone_reflects {r : V → V → Prop} (hr : IsOriented r)
    (ho : Obstruct r) (hm : OrderMin r) {z : V → ℚ} (hz : ∀ i, 0 ≤ gap r z i) :
    ∀ i, 0 ≤ z i := by
  classical
  intro i
  by_contra! hi
  obtain ⟨w, hw, hgw⟩ := ho
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun j => z j / w j)
    ⟨i, Finset.mem_univ _⟩
  have hneg : z k < 0 := by
    have h := (hk i (Finset.mem_univ _)).trans_lt (div_neg_of_neg_of_pos hi (hw i))
    simpa using (div_lt_iff₀ (hw k)).mp h
  let y := fun j => w k * z j + (-z k) * w j
  have hy (j : V) : 0 ≤ y j := by
    have h := (div_le_div_iff₀ (hw k) (hw j)).mp (hk j (Finset.mem_univ _))
    dsimp only [y]
    linarith only [h]
  have hgy (j : V) : 0 < gap r y j := by
    dsimp only [y]
    rw [gap_comb]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (hw k).le (hz j)) (mul_pos (neg_pos.mpr hneg) (hgw j))
  have hkpos := support_forced hr hm hy hgy k
  dsimp only [y] at hkpos
  linarith only [hkpos]

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => (if j ∈ firstNeighbors r i then 1 else 0) -
    (if j ∈ secondNeighbors r i then 1 else 0)

theorem mat_gap (r : V → V → Prop) (z : V → ℚ) (v : V) :
    (mat r).mulVec z v = gap r z v := by
  classical
  have hf (s : Finset V) : Finset.univ.filter (fun j => j ∈ s) = s := by ext; simp
  simp only [Matrix.mulVec, dotProduct, mat, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ← Finset.sum_filter, hf, gap]

theorem positive_inverse [DecidableEq V] {r : V → V → Prop}
    (hr : IsOriented r) (ho : Obstruct r) (hm : OrderMin r) :
    ∃ B : Matrix V V ℚ, (∀ i j, 0 ≤ B i j) ∧ mat r * B = 1 ∧ B * mat r = 1 := by
  classical
  let L : (V → ℚ) →ₗ[ℚ] (V → ℚ) := (mat r).mulVecLin
  have hnon (x : V → ℚ) (hx : ∀ i, 0 ≤ L x i) := cone_reflects hr ho hm
    (z := x) (fun i => (mat_gap r x i) ▸ hx i)
  have hker (x : V → ℚ) (he : L x = 0) : x = 0 := by
    have he' : L (-x) = 0 := by rw [map_neg, he, neg_zero]
    have h₁ := hnon x (by simp [he])
    have h₂ := hnon (-x) (by simp [he'])
    funext i
    exact le_antisymm (neg_nonneg.mp (h₂ i)) (h₁ i)
  have hi : Function.Injective L := by
    intro x y he
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, he, sub_self]))
  have hsurj : Function.Surjective L := by
    first
    | exact (LinearMap.injective_iff_surjective L).mp hi
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) rfl).mp hi
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl) (f := L)).mp hi
    | exact?
  let e (j i : V) : ℚ := if i = j then 1 else 0
  choose b hb using fun j => hsurj (e j)
  let B : Matrix V V ℚ := fun i j => b j i
  have hMB : mat r * B = 1 := by
    ext i j
    calc
      (mat r * B) i j = L (b j) i := rfl
      _ = e j i := congrFun (hb j) i
      _ = (1 : Matrix V V ℚ) i j := by by_cases h : i = j <;> simp [e, Matrix.one_apply, h]
  refine ⟨B, ?_, hMB, ?_⟩
  · intro i j
    apply hnon (b j) _ i
    intro a
    rw [hb]
    dsimp only [e]
    split <;> norm_num
  · exact mul_eq_one_comm.mp hMB

def rev (r : V → V → Prop) (i j : V) : Prop := r j i

theorem rev_arcMin {r : V → V → Prop} (hm : ArcMin r) : ArcMin (rev r) := by
  have hc : (edges (rev r)).card = (edges r).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp
      exact memE.mpr ((memE (r := rev r) (p := p)).mp hp)
    · exact fun _ _ _ _ he => congrArg Prod.swap he
    · intro p hp
      exact ⟨p.swap, memE.mpr ((memE (r := r) (p := p)).mp hp), rfl⟩
  intro s hs hlt
  exact hm s hs (hlt.trans_eq hc)

end InversePruning
```
