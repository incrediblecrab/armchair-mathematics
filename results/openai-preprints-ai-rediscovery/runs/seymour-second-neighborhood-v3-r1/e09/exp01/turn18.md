```lean
namespace FiberProjection

variable {I G H : Type} [AddCommGroup G] [AddCommGroup H]

noncomputable def fiber [Fintype G] (π : G →+ H) (a : H) : Finset G := by
  classical
  exact Finset.univ.filter (fun z => π z = a)

noncomputable def piece (π : G →+ H) (S : Finset G) (a : H) : Finset G := by
  classical
  exact S.filter (fun z => π z = a)

private theorem mem_piece (π : G →+ H) (S : Finset G) (a : H) (z : G) :
    z ∈ piece π S a ↔ z ∈ S ∧ π z = a := by
  classical
  simp [piece]

theorem fill_sum [Fintype G] (π : G →+ H) (S T : Finset G)
    (a b : H) (z : G) (hz : π z = a + b)
    (hcard : (fiber π a).card < (piece π S a).card + (piece π T b).card) :
    ∃ x ∈ S, ∃ y ∈ T, x + y = z := by
  classical
  let e : G ≃ G := ⟨fun y => z-y, fun y => z-y,
    fun y => by dsimp; abel, fun y => by dsimp; abel⟩
  let U := piece π S a
  let W := (piece π T b).map e.toEmbedding
  have hu : U ⊆ fiber π a := by
    intro x hx
    simpa [fiber] using ((mem_piece π S a x).mp hx).2
  have hw : W ⊆ fiber π a := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx
    have hh := ((mem_piece π T b y).mp hy).2
    have he : π (z-y) = a := by rw [map_sub,hz,hh,add_sub_cancel_right]
    simpa [fiber,e] using he
  by_contra hno
  have hd : Disjoint U W := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx'
    apply hno
    refine ⟨_, ((mem_piece π S a _).mp hx).1, y, ((mem_piece π T b _).mp hy).1, ?_⟩
    exact sub_add_cancel z y
  have hs : U ∪ W ⊆ fiber π a := by
    intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h => hu h) (fun h => hw h)
  have hc := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd] at hc
  have hh : W.card = (piece π T b).card := by simp [W]
  rw [hh] at hc
  exact (not_lt_of_ge hc) hcard

noncomputable def project [Fintype H] (π : G →+ H) (A : I → I → Finset G)
    (t : I → I → ℕ) (i j : I) : Finset H := by
  classical
  exact Finset.univ.filter (fun a => t i j ≤ (piece π (A i j) a).card)

def threshold (n : ℕ) (s : I → ℕ) (i j : I) : ℕ :=
  max (s i) (n + 1 - s j)

theorem threshold_path (n : ℕ) (s : I → ℕ) (i k j : I) :
    n < threshold n s i k + threshold n s k j := by
  have h₁ : n+1-s k ≤ threshold n s i k := le_max_right _ _
  have h₂ : s k ≤ threshold n s k j := le_max_left _ _
  omega

theorem thresholds_iff [Fintype I] (n : ℕ) (hn : 1 ≤ n) (b : I → I → ℕ) :
    (∃ s : I → ℕ, (∀ i, 1 ≤ s i ∧ s i ≤ n) ∧
      ∀ i j, threshold n s i j ≤ b i j) ↔
    (∀ i j, 1 ≤ b i j) ∧ (∀ i k j, n < b i k + b k j) := by
  classical
  constructor
  · rintro ⟨s,hs,hb⟩
    refine ⟨fun i j => (hs i).1.trans ((le_max_left _ _).trans (hb i j)), ?_⟩
    exact fun i k j => (threshold_path n s i k j).trans_le (add_le_add (hb i k) (hb k j))
  · rintro ⟨hp,ht⟩
    have hm (i : I) := Finset.exists_min_image (Finset.univ : Finset I) (b i)
      (show (Finset.univ : Finset I).Nonempty from ⟨i,Finset.mem_univ _⟩)
    choose p _ hmin using hm
    let s (i : I) := min n (b i (p i))
    refine ⟨s, fun i => ⟨le_min hn (hp i (p i)), min_le_left _ _⟩, fun i j => ?_⟩
    apply max_le
    · exact (min_le_right n (b i (p i))).trans (hmin i j (Finset.mem_univ _))
    · have hp' := hp i j
      have ht' := ht i j (p j)
      change n+1-min n (b j (p j)) ≤ b i j
      omega

def Valid (A : I → I → Finset G) : Prop :=
  ∀ {i j : I} {x y : G}, x ∈ A i j → y ∈ A j i → x + y ≠ 0

noncomputable def two [Fintype G] (A : I → I → Finset G) (i j : I) : Finset G := by
  classical
  exact Finset.univ.filter (fun z => ∃ (k : I) (x y : G),
    x ∈ A i k ∧ y ∈ A k j ∧ x+y=z)

private theorem mem_two [Fintype G] (A : I → I → Finset G) (i j : I) (z : G) :
    z ∈ two A i j ↔ ∃ (k : I) (x y : G), x ∈ A i k ∧ y ∈ A k j ∧ x+y=z := by
  classical
  simp only [two, Finset.mem_filter, Finset.mem_univ, true_and]

noncomputable def pre [Fintype G] (π : G →+ H) (L : Finset H) : Finset G := by
  classical
  exact Finset.univ.filter (fun z => π z ∈ L)

section
variable [Fintype G] [Fintype H]
variable (π : G →+ H) (A : I → I → Finset G) (t : I → I → ℕ) (n : ℕ)
variable (hn : ∀ a, (fiber π a).card ≤ n)
variable (ht : ∀ i k j, n < t i k + t k j)

include hn ht in
theorem lift_pair {i k j : I} {a b : H} (ha : a ∈ project π A t i k)
    (hb : b ∈ project π A t k j) (z : G) (hz : π z = a+b) :
    ∃ x ∈ A i k, ∃ y ∈ A k j, x+y=z := by
  classical
  have h₁ : t i k ≤ (piece π (A i k) a).card := by simpa [project] using ha
  have h₂ : t k j ≤ (piece π (A k j) b).card := by simpa [project] using hb
  exact fill_sum π _ _ a b z hz ((hn a).trans_lt ((ht i k j).trans_le (add_le_add h₁ h₂)))

include hn ht in
theorem project_valid (h : Valid A) : Valid (project π A t) := by
  intro i j a b ha hb he
  obtain ⟨x,hx,y,hy,hs⟩ := lift_pair π A t n hn ht ha hb (0 : G) (by rw [map_zero,he])
  exact h hx hy hs

include hn ht in
theorem lift_two (i j : I) : pre π (two (project π A t) i j) ⊆ two A i j := by
  classical
  intro z hz
  have hm : π z ∈ two (project π A t) i j := by simpa [pre] using hz
  obtain ⟨k,a,b,ha,hb,hs⟩ := (mem_two _ _ _ _).mp hm
  obtain ⟨x,hx,y,hy,hxy⟩ := lift_pair π A t n hn ht ha hb z hs.symm
  exact (mem_two _ _ _ _).mpr ⟨k,x,y,hx,hy,hxy⟩

end

noncomputable def coeff [Fintype G] [DecidableEq G] (A : I → I → Finset G) (i j : I) : ℤ :=
  2*((A i j).card : ℤ) - ((A i j ∪ two A i j).card : ℤ)

theorem local_to_global [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (π : G →+ H) (A : I → I → Finset G) (h : Valid A) (t : I → I → ℕ)
    (n : ℕ) (hn : ∀ a, (fiber π a).card ≤ n)
    (ht : ∀ i k j, n < t i k + t k j)
    (K : I → I → Finset G) (hK : ∀ i j, K i j ⊆ A i j ∪ two A i j)
    (c : I → ℤ)
    (test : ∀ i j (L : Finset H), (i=j → 0 ∉ L) →
      2*((A i j).card : ℤ) - ((K i j ∪ pre π L).card : ℤ) ≤
      c i * (2*((project π A t i j).card : ℤ) - ((project π A t i j ∪ L).card : ℤ))) :
    ∀ i j, coeff A i j ≤ c i * coeff (project π A t) i j := by
  intro i j
  let B := project π A t
  have ho : Valid B := project_valid π A t n hn ht h
  have hdiag : i=j → 0 ∉ two B i j := by
    rintro rfl hz
    obtain ⟨k,x,y,hx,hy,he⟩ := (mem_two _ _ _ _).mp hz
    exact ho hx hy he
  have sub : K i j ∪ pre π (two B i j) ⊆ A i j ∪ two A i j := by
    intro z hz
    rcases Finset.mem_union.mp hz with hk | hp
    · exact hK i j hk
    · exact Finset.mem_union_right _ (lift_two π A t n hn ht i j hp)
  have hc : ((K i j ∪ pre π (two B i j)).card : ℤ) ≤ ((A i j ∪ two A i j).card : ℤ) := by
    exact_mod_cast Finset.card_le_card sub
  have hh := test i j (two B i j) hdiag
  exact (sub_le_sub_left hc _).trans hh

theorem transfer_strict [Fintype I] [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (A : I → I → Finset G) (B : I → I → Finset H) (c : I → ℤ) (hc : ∀ i, 0 < c i)
    (h : ∀ i j, coeff A i j ≤ c i * coeff B i j) (x : I → ℤ) (hx : ∀ j, 0 ≤ x j)
    (hg : ∀ i, 0 < ∑ j, coeff A i j * x j) :
    ∀ i, 0 < ∑ j, coeff B i j * x j := by
  intro i
  have hh : 0 < c i * (∑ j, coeff B i j * x j) := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc]
    exact (hg i).trans_le (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (h i j) (hx j))
  exact (mul_pos_iff_of_pos_left (hc i)).mp hh

end FiberProjection
```
