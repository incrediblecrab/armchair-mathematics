```lean
namespace LayerCompletion

open _root_.Problem.Problem

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G] [DecidableEq G]

def steps (a b : Finset G) : Finset G :=
  a.biUnion fun x => b.image (fun y => x + y)

def reach (A : I → I → Finset G) (i j : I) : Finset G :=
  A i j ∪ Finset.univ.biUnion (fun k => steps (A i k) (A k j))

def Q (A : I → I → Finset G) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (reach A i j).card

def arc (A : I → I → Finset G) (v w : I × G) : Prop :=
  w.2 - v.2 ∈ A v.1 w.1

theorem mem_reach (A : I → I → Finset G) (i j : I) (z : G) :
    z ∈ reach A i j ↔ z ∈ A i j ∨
      ∃ k x, x ∈ A i k ∧ ∃ y ∈ A k j, x + y = z := by
  simp only [reach, steps, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]

theorem oriented (A : I → I → Finset G)
    (sep : ∀ i j x, x ∈ A i j → -x ∉ A j i) : IsOriented (arc A) := by
  constructor
  · rintro ⟨i,g⟩ h
    have hz : (0 : G) ∈ A i i := by simpa [arc] using h
    exact sep i i 0 hz (by simpa using hz)
  · rintro ⟨i,g⟩ ⟨j,h⟩ hf hb
    exact sep i j (h-g) hf (by simpa only [neg_sub] using (show g-h ∈ A j i from hb))

theorem reached_iff (A : I → I → Finset G) (i j : I) (g h : G) :
    InsertionRefit.reached (arc A) (i,g) (j,h) ↔ h-g ∈ reach A i j := by
  rw [mem_reach]
  constructor
  · rintro (ha | ⟨⟨k,t⟩, h₁, h₂⟩)
    · exact Or.inl ha
    · exact Or.inr ⟨k,t-g,h₁,h-t,h₂,by abel⟩
  · rintro (ha | ⟨k,x,hx,y,hy,he⟩)
    · exact Or.inl ha
    · refine Or.inr ⟨(k,g+x), ?_, ?_⟩
      · change g+x-g ∈ A i k
        rwa [show g+x-g=x by abel]
      · change h-(g+x) ∈ A k j
        rwa [show h-(g+x) = (h-g)-x by abel, ← he, show x+y-x=y by abel]

theorem column_sum (A : I → I → Finset G) (hr : IsOriented (arc A))
    (i j : I) (h : G) :
    (∑ g : G, signedNeighbor (arc A) (i,g) (j,h)) = Q A i j := by
  classical
  have count (s : Finset G) :
      (∑ g : G, if h-g ∈ s then (1 : ℤ) else 0) = s.card := by
    let e : G ≃ G := ⟨fun g => h-g, fun g => h-g, fun g => by dsimp; abel,
      fun g => by dsimp; abel⟩
    calc
      _ = ∑ z : G, if z ∈ s then (1 : ℤ) else 0 :=
        e.sum_comp (fun z : G => if z ∈ s then (1 : ℤ) else 0)
      _ = _ := by
        have hf : Finset.univ.filter (fun z => z ∈ s) = s := by ext; simp
        simp only [← Finset.sum_filter, hf, Finset.sum_const, nsmul_eq_mul, mul_one]
  have term (g : G) : signedNeighbor (arc A) (i,g) (j,h) =
      2 * (if h-g ∈ A i j then (1 : ℤ) else 0) -
        (if h-g ∈ reach A i j then 1 else 0) := by
    have hf : (j,h) ∈ firstNeighbors (arc A) (i,g) ↔ h-g ∈ A i j := by
      simp [firstNeighbors, arc]
    have hs : (j,h) ∈ secondNeighbors (arc A) (i,g) ↔
        h-g ∉ A i j ∧ h-g ∈ reach A i j := by
      rw [← reached_iff]
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hn, hp⟩
        exact ⟨hn, Or.inr hp⟩
      · rintro ⟨hn, ha | ⟨u, h₁, h₂⟩⟩
        · exact (hn ha).elim
        · exact ⟨fun he => hr.asymmetric h₁ (he ▸ h₂), hn, u, h₁, h₂⟩
    by_cases ha : h-g ∈ A i j
    · have hp := (mem_reach A i j (h-g)).mpr (Or.inl ha)
      simp [signedNeighbor, hf, hs, ha, hp]
    · by_cases hp : h-g ∈ reach A i j <;> simp [signedNeighbor, hf, hs, ha, hp]
  simp_rw [term]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, count, Q]

theorem good_blowups (A : I → I → Finset G) (hr : IsOriented (arc A))
    (d : I → ℤ) (hd : ∀ i, 0 ≤ d i) (hp : ∃ i, 0 < d i)
    (hQ : ∀ j, (∑ i, d i * Q A i j) ≤ 0)
    {W : Type} [Fintype W] (p : W → I × G) (hs : Function.Surjective p) :
    ∃ a : W, (firstNeighbors (fun u v => arc A (p u) (p v)) a).card ≤
      (secondNeighbors (fun u v => arc A (p u) (p v)) a).card := by
  refine good_of_blowup_dual hr hs (fun v => d v.1) (fun v => hd v.1) ?_ ?_
  · obtain ⟨i,hi⟩ := hp
    exact ⟨(i,0),hi⟩
  · rintro ⟨j,h⟩
    simpa only [Fintype.sum_prod_type, ← Finset.mul_sum, column_sum A hr] using hQ j

theorem sponsor [DecidableEq I] (M T : I → I → ℤ) (u s : I) (m : ℤ)
    (h : ∀ i j, M i j + (if i = u then m * M s j else 0) ≤ T i j)
    (d : I → ℤ) (hd : ∀ i, 0 ≤ d i) (ht : ∀ j, (∑ i, d i * T i j) ≤ 0)
    (j : I) :
    (∑ i, (d i + (if i = s then d u * m else 0)) * M i j) ≤ 0 := by
  calc
    _ = ∑ i, d i * (M i j + (if i = u then m * M s j else 0)) := by
      simp [add_mul, mul_add, ite_mul, mul_ite, Finset.sum_add_distrib, mul_assoc]
    _ ≤ ∑ i, d i * T i j :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i j) (hd i)
    _ ≤ 0 := ht j

theorem fixed_entry {A B : I → I → Finset G} (sub : ∀ i j, A i j ⊆ B i j)
    {i j : I} (eq : A i j = B i j) : Q B i j ≤ Q A i j := by
  have hs : reach A i j ⊆ reach B i j := by
    intro z hz
    rcases (mem_reach A i j z).mp hz with ha | ⟨k,x,hx,y,hy,he⟩
    · exact (mem_reach B i j z).mpr (Or.inl (sub i j ha))
    · exact (mem_reach B i j z).mpr (Or.inr ⟨k,x,sub i k hx,y,sub k j hy,he⟩)
  have hc := Finset.card_le_card hs
  unfold Q
  rw [eq]
  omega

theorem via_card (A : I → I → Finset G) (i k j : I) (x : G) (hx : x ∈ A i k) :
    (A k j).card ≤ (reach A i j).card := by
  let e : G ↪ G := ⟨fun y => x+y, fun _ _ h => add_left_cancel h⟩
  have hs : (A k j).map e ⊆ reach A i j := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_reach A i j _).mpr (Or.inr ⟨k,x,hx,y,hy,rfl⟩)
  simpa only [Finset.card_map] using Finset.card_le_card hs

theorem direct_bound (A : I → I → Finset G) (i j : I) :
    Q A i j ≤ ((A i j).card : ℤ) := by
  have hs : A i j ⊆ reach A i j := fun z hz => (mem_reach A i j z).mpr (Or.inl hz)
  have hc := Finset.card_le_card hs
  unfold Q
  omega

def mask (n : ℕ) : Finset (Fin 6) :=
  Finset.univ.filter fun x => n.testBit x.val = true

def box (a b c d : Finset (Fin 6)) : Fin 4 → Fin 4 → Finset (Fin 6) :=
  ![![mask 36, ∅, mask 57, mask 2],
    ![Finset.univ, mask 4, a, c],
    ![mask 48, b, mask 36, Finset.univ],
    ![mask 31, d, ∅, mask 32]]

def vacant := box ∅ ∅ ∅ ∅
def src := box ∅ (mask 16) ∅ (mask 3)
def dst := box (mask 59) (mask 16) ∅ (mask 3)
def cert : Fin 4 → ℤ := ![18,1,6,6]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem box_dual (a b c d : Finset (Fin 6)) (j : Fin 4) :
    (∑ i, cert i * Q (box a b c d) i j) ≤ 0 := by
  let A := box a b c d
  change (∑ i, cert i * Q A i j) ≤ 0
  have sub (i k : Fin 4) : vacant i k ⊆ A i k := by
    fin_cases i <;> fin_cases k <;> first | exact fun _ h => h | exact Finset.empty_subset _
  have outer (i k : Fin 4) (hi : i ≠ 1) (hk : k ≠ 1) :
      Q A i k ≤ Q vacant i k := by
    apply fixed_entry sub
    fin_cases i <;> fin_cases k <;> first | rfl | exact (hi rfl).elim | exact (hk rfl).elim
  have base (k : Fin 4) (hk : k ≠ 1) :
      3 * Q vacant 0 k + Q vacant 2 k + Q vacant 3 k ≤ -1 := by
    fin_cases k <;> first | exact (hk rfl).elim | decide
  have expand (f : Fin 4 → ℤ) :
      (∑ i, cert i * f i) = 18*f 0 + f 1 + 6*f 2 + 6*f 3 := by
    simp [Fin.sum_univ_succ, cert, add_assoc]
  rw [expand]
  by_cases hj : j = 1
  · subst j
    have hb : b.card ≤ (reach A 0 1).card :=
      via_card A 0 2 1 0 (by change (0 : Fin 6) ∈ mask 57; decide)
    have hd : d.card ≤ (reach A 0 1).card :=
      via_card A 0 3 1 1 (by change (1 : Fin 6) ∈ mask 2; decide)
    have h₀ : Q A 0 1 = -((reach A 0 1).card : ℤ) := by
      change 2 * ((∅ : Finset (Fin 6)).card : ℤ) - _ = _
      simp
    have h₁ := fixed_entry sub (i := 1) (j := 1) (by rfl)
    have h₁' : Q vacant 1 1 ≤ 0 := by decide
    have h₂ : Q A 2 1 ≤ (b.card : ℤ) := direct_bound A 2 1
    have h₃ : Q A 3 1 ≤ (d.card : ℤ) := direct_bound A 3 1
    omega
  · have h₀ := outer 0 j (by decide) hj
    have h₂ := outer 2 j (by decide) hj
    have h₃ := outer 3 j (by decide) hj
    have h := base j hj
    have hc : (A 1 j).card ≤ 6 := Finset.card_le_univ _
    have h₁ := direct_bound A 1 j
    omega

theorem box_good (a b c d : Finset (Fin 6)) (hr : IsOriented (arc (box a b c d)))
    {W : Type} [Fintype W] (p : W → Fin 4 × Fin 6) (hs : Function.Surjective p) :
    ∃ v : W, (firstNeighbors (fun u t => arc (box a b c d) (p u) (p t)) v).card ≤
      (secondNeighbors (fun u t => arc (box a b c d) (p u) (p t)) v).card :=
  good_blowups _ hr cert (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    (box_dual a b c d) p hs

theorem src_good {W : Type} [Fintype W] (p : W → Fin 4 × Fin 6)
    (hs : Function.Surjective p) :
    ∃ v : W, (firstNeighbors (fun u t => arc src (p u) (p t)) v).card ≤
      (secondNeighbors (fun u t => arc src (p u) (p t)) v).card := by
  have ho : IsOriented (arc src) := oriented src (by decide)
  have transfer : ∀ i j, Q src i j + (if i = 1 then 5 * Q src 0 j else 0) ≤ Q dst i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  exact good_blowups src ho (fun i => cert i + (if i = 0 then cert 1 * 5 else 0))
    (by intro i; fin_cases i <;> decide) ⟨0, by decide⟩
    (sponsor (Q src) (Q dst) 1 0 5 transfer cert (by intro i; fin_cases i <;> decide)
      (box_dual (mask 59) (mask 16) ∅ (mask 3))) p hs

end LayerCompletion
```
