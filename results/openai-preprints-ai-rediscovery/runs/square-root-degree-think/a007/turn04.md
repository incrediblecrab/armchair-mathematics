```lean
namespace DisjointPairCut

abbrev H := Fin 3
abbrev X := Cube (Fin 4)
abbrev Y := Cube (Fin 5)
abbrev Slice := Cube H → Bool

def spin (b : Bool) : ℤ := if b then -1 else 1

def cubic (v : Slice) : ℤ :=
  ∑ t : Cube H, spin (v t) * ∏ j, spin (t j)

def link (v : Slice) (j : H) : ℤ :=
  (∑ t : Cube H, spin (v t) * ∏ i ∈ Finset.univ.erase j, spin (t i)) / 4

def score (w : ℤ) (v : Slice) : ℤ :=
  3 * (∑ t : Cube H, spin (v t) * ∑ j, spin (t j)) +
  2 * w * ∑ t : Cube H, spin (v t)

def off (a b w : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then max 3 (2 * abs w)
  else if a*b = 0 then max (3-w*(a+b)) (w*(a+b))
  else if a+b = 0 then 3 else 0

def onVal (a b w : ℤ) : ℤ :=
  if a = 0 ∧ b = 0 then 3 + abs w
  else if a*b = 0 then 3 else abs w

private def cutOK (v : Slice) (k : Fin 19) : Bool :=
  let w := (k.val : ℤ) - 9
  if cubic v = 0 ∧ -1 ≤ link v 0 ∧ link v 0 ≤ 1 ∧
      -1 ≤ link v 1 ∧ link v 1 ≤ 1 then
    decide (score w v ≤ 8 * (if link v 2 = 0 then off (link v 0) (link v 1) w
                             else onVal (link v 0) (link v 1) w))
  else true

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem all_cuts : ∀ (v : Slice) (k : Fin 19), cutOK v k = true := by
  decide +kernel

private theorem heavy_cut (v : Slice) (hc : cubic v = 0)
    (p : -1 ≤ link v 0) (q : link v 0 ≤ 1)
    (r : -1 ≤ link v 1) (s : link v 1 ≤ 1) (k : Fin 19) :
    let w := (k.val : ℤ)-9
    score w v ≤ 8 * (if link v 2 = 0 then off (link v 0) (link v 1) w
                     else onVal (link v 0) (link v 1) w) := by
  simpa [cutOK, hc, p, q, r, s] using all_cuts v k

def firstPair (x : X) : ℤ := (spin (x 0) + spin (x 1)) / 2
def secondPair (x : X) : ℤ := (spin (x 2) + spin (x 3)) / 2

def weight (a x : X) (y : Y) : ℤ :=
  (∑ i, spin (a i) * spin (x i)) + ∑ i, spin (y i)

private theorem pair_range : ∀ x : X,
    -1 ≤ firstPair x ∧ firstPair x ≤ 1 ∧
    -1 ≤ secondPair x ∧ secondPair x ≤ 1 := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem weight_range : ∀ (a x : X) (y : Y),
    -9 ≤ weight a x y ∧ weight a x y ≤ 9 := by decide +kernel

private theorem half_cut (g : Y → ℤ) (c : ℤ) (b : Fin 5 → ℤ)
    (hg : ∀ y, g y = c + ∑ i, if y i then b i else 0) :
    (∀ y, g y = 0) ∨ (∑ y : Y, if g y = 0 then (1 : ℤ) else 0) ≤ 16 := by
  classical
  by_cases hb : ∃ j, b j ≠ 0
  · obtain ⟨j, hj⟩ := hb
    let flip (y : Y) : Y := fun i => if i = j then !(y i) else y i
    have invol (y : Y) : flip (flip y) = y := by
      funext i
      by_cases hi : i = j <;> simp [flip, hi]
    let e : Y ≃ Y := ⟨flip, flip, invol, invol⟩
    have different (y : Y) : g (e y) ≠ g y := by
      have diff : g (e y) - g y =
          (if !(y j) then b j else 0) - (if y j then b j else 0) := by
        rw [hg (e y), hg y]
        simp only [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single j]
        · simp [e, flip]
        · intro i _ hi
          simp [e, flip, hi]
        · simp
      intro he
      rw [he, sub_self] at diff
      cases h : y j <;> simp [h] at diff <;> omega
    let z (y : Y) : ℤ := if g y = 0 then 1 else 0
    have one (y : Y) : z y + z (e y) ≤ 1 := by
      have hd := different y
      dsimp only [z]
      split_ifs <;> omega
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => one y)
    rw [Finset.sum_add_distrib, e.sum_comp z] at hsum
    have size : (∑ _y : Y, (1 : ℤ)) = 32 := by decide +kernel
    rw [size] at hsum
    right
    change (∑ y, z y) ≤ 16
    omega
  · have hb' (i : Fin 5) : b i = 0 := by
      by_contra hn
      exact hb ⟨i, hn⟩
    have eq (y : Y) : g y = c := by simp [hg y, hb']
    by_cases hc : c = 0
    · exact Or.inl (fun y => (eq y).trans hc)
    · right
      simp [eq, hc]

def low (a x : X) (y : Y) : ℤ :=
  off (firstPair x) (secondPair x) (weight a x y)

def highVal (a x : X) (y : Y) : ℤ :=
  onVal (firstPair x) (secondPair x) (weight a x y)

def price (x : X) : ℤ :=
  if firstPair x = 0 ∧ secondPair x = 0 then 0
  else if firstPair x * secondPair x = 0 then 1
  else if firstPair x + secondPair x = 0 then 2 else 0

def rowCap (a x : X) : ℤ :=
  max (∑ y, low a x y)
    (min (∑ y, max (low a x y) (highVal a x y))
      ((∑ y, max (low a x y - price x) (highVal a x y)) + price x * 16))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem total_cap : ∀ a : X, (∑ x, rowCap a x) ≤ 2400 := by
  decide +kernel

theorem two_disjoint_pairs (a : X) (f : X → Y → Slice)
    (hH : ∀ x y, cubic (f x y) = 0)
    (h₀ : ∀ x y, link (f x y) 0 = firstPair x)
    (h₁ : ∀ x y, link (f x y) 1 = secondPair x)
    (h₂ : ∀ x, ∃ (c : ℤ) (b : Fin 5 → ℤ), ∀ y,
      link (f x y) 2 = c + ∑ i, if y i then b i else 0) :
    (∑ x, ∑ y, score (weight a x y) (f x y)) ≤ 19200 := by
  classical
  have rowBound (x : X) : (∑ y, score (weight a x y) (f x y)) ≤
      8 * rowCap a x := by
    let g (y : Y) := link (f x y) 2
    let z (y : Y) : ℤ := if g y = 0 then 1 else 0
    let R (y : Y) := if g y = 0 then low a x y else highVal a x y
    have point (y : Y) : score (weight a x y) (f x y) ≤ 8 * R y := by
      obtain ⟨hw₀,hw₁⟩ := weight_range a x y
      let k : Fin 19 := ⟨(weight a x y + 9).toNat, by omega⟩
      have hk : (k.val : ℤ)-9 = weight a x y := by dsimp [k]; omega
      obtain ⟨p,q,r,s⟩ := pair_range x
      have h := heavy_cut (f x y) (hH x y)
        (by rwa [h₀]) (by rwa [h₀]) (by rwa [h₁]) (by rwa [h₁]) k
      simpa only [hk, h₀, h₁, R, g, low, highVal] using h
    have sumPoint := Finset.sum_le_sum (s := Finset.univ) (fun y _ => point y)
    rw [← Finset.mul_sum] at sumPoint
    apply sumPoint.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    obtain ⟨c,b,form⟩ := h₂ x
    rcases half_cut g c b form with empty | few
    · have eq (y : Y) : R y = low a x y := if_pos (empty y)
      simp only [eq]
      exact le_max_left _ _
    · change (∑ y, z y) ≤ 16 at few
      apply le_trans _ (le_max_right _ _)
      apply le_min
      · apply Finset.sum_le_sum
        intro y _
        dsimp only [R]
        split_ifs
        · exact le_max_left _ _
        · exact le_max_right _ _
      · have per (y : Y) : R y ≤ max (low a x y - price x) (highVal a x y) +
            price x * z y := by
          by_cases h : g y = 0
          · simp only [R, z, if_pos h, mul_one]
            linarith only [le_max_left (low a x y - price x) (highVal a x y)]
          · simp only [R, z, if_neg h, mul_zero, add_zero]
            exact le_max_right _ _
        have charge := Finset.sum_le_sum (s := Finset.univ) (fun y _ => per y)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at charge
        have hp : 0 ≤ price x := by unfold price; split_ifs <;> decide
        exact charge.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left few hp))
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => rowBound x)
  rw [← Finset.mul_sum] at total
  have h := total_cap a
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem poles : ∀ v : Slice, cubic v = 0 →
    (∀ j, -2 ≤ link v j ∧ link v j ≤ 2) ∧
    ∀ j k, j ≠ k → (link v j = -2 ∨ link v j = 2) → link v k = 0 := by
  decide +kernel

def SignedPair {κ : Type*} [DecidableEq κ]
    (v : Finset κ → Slice) (j : H) (s : Finset κ) : Prop :=
  ∃ a b : κ, a ≠ b ∧ s = {a,b} ∧ ∃ p q : ℤ,
    (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1) ∧ ∀ u,
      2 * link (v u) j =
        (if a ∈ u then p else -p) + (if b ∈ u then q else -q)

/-- If more than four light bits occur anywhere in the three affine links,
two of the links must be signed averages of disjoint pairs of light bits. -/
set_option maxHeartbeats 2500000 in
theorem four_or_disjoint {κ : Type*} [Fintype κ] [DecidableEq κ]
    (v : Finset κ → Slice) (c : H → ℤ) (w : H → κ → ℤ)
    (hc : ∀ u, cubic (v u) = 0)
    (ha : ∀ u j, link (v u) j = c j + ∑ i ∈ u, w j i) :
    (∃ s : Finset κ, s.card ≤ 4 ∧ ∀ j i, w j i ≠ 0 → i ∈ s) ∨
    ∃ (j k : H) (s t : Finset κ), j ≠ k ∧ Disjoint s t ∧
      SignedPair v j s ∧ SignedPair v k t := by
  classical
  let T (j : H) := Finset.univ.filter (fun i => w j i ≠ 0)
  let pos (j : H) := Finset.univ.filter (fun i => 0 < w j i)
  let neg (j : H) := Finset.univ.filter (fun i => w j i < 0)
  have memT (j : H) (i : κ) : i ∈ T j ↔ w j i ≠ 0 := by simp [T]
  have width (j : H) : ((T j).card : ℤ) ≤ link (v (pos j)) j - link (v (neg j)) j := by
    have count : ((T j).card : ℤ) =
        ∑ i : κ, (if w j i ≠ 0 then (1 : ℤ) else 0) := by
      calc
        _ = ∑ _i ∈ T j, (1 : ℤ) := by simp
        _ = _ := by simp only [T, Finset.sum_filter]
    have h : (∑ i : κ, (if w j i ≠ 0 then (1 : ℤ) else 0)) ≤
        ∑ i : κ, ((if 0 < w j i then w j i else 0) -
          (if w j i < 0 then w j i else 0)) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> omega
    rw [Finset.sum_sub_distrib] at h
    rw [count, ha (pos j) j, ha (neg j) j]
    simp only [pos, neg, Finset.sum_filter]
    linarith only [h]
  have trim (u : Finset κ) (j : H) : link (v (u ∩ T j)) j = link (v u) j := by
    rw [ha (u ∩ T j) j, ha u j]
    congr 1
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hmiss
    by_contra hn
    exact hmiss (Finset.mem_inter.mpr ⟨hi, (memT j i).mpr hn⟩)
  by_cases pole : ∃ (u : Finset κ) (j : H), link (v u) j = -2 ∨ link (v u) j = 2
  · obtain ⟨u,j,h⟩ := pole
    have four : (T j).card ≤ 4 := by
      have := width j
      have := (poles _ (hc (pos j))).1 j
      have := (poles _ (hc (neg j))).1 j
      omega
    refine Or.inl ⟨T j, four, ?_⟩
    intro k i hki
    by_contra hout
    let d := u ∩ T j
    have hi : i ∉ d := fun hmem => hout (Finset.mem_inter.mp hmem).2
    have z : w j i = 0 := by
      by_contra hn
      exact hout ((memT j i).mpr hn)
    have step (l : H) : link (v (insert i d)) l = link (v d) l + w l i := by
      rw [ha (insert i d) l, ha d l, Finset.sum_insert hi]
      ring
    have hjk : j ≠ k := by
      rintro rfl
      exact hout ((memT _ i).mpr hki)
    have sat : link (v d) j = -2 ∨ link (v d) j = 2 := by
      simpa only [d, trim] using h
    have sat' : link (v (insert i d)) j = -2 ∨ link (v (insert i d)) j = 2 := by
      simpa only [step j, z, add_zero] using sat
    have := (poles _ (hc d)).2 j k hjk sat
    have := (poles _ (hc (insert i d))).2 j k hjk sat'
    have := step k
    omega
  have narrow (u : Finset κ) (j : H) : -1 ≤ link (v u) j ∧ link (v u) j ≤ 1 := by
    have := (poles _ (hc u)).1 j
    have a : link (v u) j ≠ -2 := fun h => pole ⟨u,j,Or.inl h⟩
    have b : link (v u) j ≠ 2 := fun h => pole ⟨u,j,Or.inr h⟩
    omega
  have small (j : H) : (T j).card ≤ 2 := by
    have := width j
    have := narrow (pos j) j
    have := narrow (neg j) j
    omega
  have pairOf (j : H) (two : (T j).card = 2) : SignedPair v j (T j) := by
    obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.mp two
    have aa : w j a ≠ 0 := (memT j a).mp (by rw [hs]; simp)
    have bb : w j b ≠ 0 := (memT j b).mp (by rw [hs]; simp)
    have form (u : Finset κ) : link (v u) j =
        c j + (if a ∈ u then w j a else 0) + (if b ∈ u then w j b else 0) := by
      have sets : u ∩ T j = (T j).filter (fun i => i ∈ u) := by
        ext i
        simp [and_comm]
      rw [← trim u j, ha (u ∩ T j) j, sets, Finset.sum_filter, hs]
      simp [hab, add_assoc]
    have h0 := narrow ∅ j
    have h1 := narrow {a} j
    have h2 := narrow {b} j
    have h3 := narrow {a,b} j
    simp [form, hab, Ne.symm hab] at h0 h1 h2 h3
    have ap : w j a = 1 ∨ w j a = -1 := by omega
    have bp : w j b = 1 ∨ w j b = -1 := by omega
    have center : 2*c j + w j a + w j b = 0 := by omega
    refine ⟨a,b,hab,hs,w j a,w j b,ap,bp,?_⟩
    intro u
    rw [form]
    split_ifs <;> omega
  let B := T 1 \ T 0
  let D := T 2 \ (T 0 ∪ T 1)
  let U := T 0 ∪ B ∪ D
  have subB : B ⊆ T 1 := Finset.sdiff_subset
  have subD : D ⊆ T 2 := Finset.sdiff_subset
  by_cases few : U.card ≤ 4
  · refine Or.inl ⟨U, few, ?_⟩
    intro j i hi
    have ht := (memT j i).mpr hi
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
    dsimp only [U, B, D]
    simp only [Finset.mem_union, Finset.mem_sdiff]
    rcases cases' with rfl | rfl | rfl <;> tauto
  right
  have both :
      ((T 0).card = 2 ∧ B.card = 2) ∨
      ((T 0).card = 2 ∧ D.card = 2) ∨ (B.card = 2 ∧ D.card = 2) := by
    change ¬ (T 0 ∪ B ∪ D).card ≤ 4 at few
    have := Finset.card_union_le (T 0) B
    have := Finset.card_union_le (T 0 ∪ B) D
    have := (Finset.card_le_card subB).trans (small 1)
    have := (Finset.card_le_card subD).trans (small 2)
    have := small 0
    omega
  have win (j k : H) (s t : Finset κ) (hne : j ≠ k)
      (sj : s ⊆ T j) (tk : t ⊆ T k) (s2 : s.card = 2) (t2 : t.card = 2)
      (dis : Disjoint s t) :
      ∃ (j k : H) (s t : Finset κ), j ≠ k ∧ Disjoint s t ∧
        SignedPair v j s ∧ SignedPair v k t := by
    have es : s = T j := Finset.eq_of_subset_of_card_le sj (by rw [s2]; exact small j)
    have et : t = T k := Finset.eq_of_subset_of_card_le tk (by rw [t2]; exact small k)
    subst s
    subst t
    exact ⟨j,k,T j,T k,hne,dis,pairOf j s2,pairOf k t2⟩
  rcases both with ⟨a,b⟩ | ⟨a,d⟩ | ⟨b,d⟩
  · exact win 0 1 (T 0) B (by decide) (by intro _ h; exact h) subB a b
      (Finset.disjoint_left.mpr fun i hi hb => (Finset.mem_sdiff.mp hb).2 hi)
  · exact win 0 2 (T 0) D (by decide) (by intro _ h; exact h) subD a d
      (Finset.disjoint_left.mpr fun i hi hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ hi))
  · exact win 1 2 B D (by decide) subB subD b d
      (Finset.disjoint_left.mpr fun i hb hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_right _ (subB hb)))

end DisjointPairCut
```
