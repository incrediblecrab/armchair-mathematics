```lean
namespace ColumnBudget

def halo {I : Type} [DecidableEq I] (D : I → Finset I) (i : I) : Finset I :=
  D i ∪ (D i).biUnion D

private theorem pack {V : Type} [DecidableEq V] {K X Y Z : Finset V}
    (hx : X ⊆ K) (hy : Y ⊆ K) (hz : Z ⊆ K) (hd : Disjoint X Y) :
    Z.card + X.card + Y.card ≤ K.card + (Z ∩ X).card + (Z ∩ Y).card := by
  have hu : Z ∪ (X ∪ Y) ⊆ K := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact hz h
    rcases Finset.mem_union.mp h with h | h
    · exact hx h
    · exact hy h
  have he : Z ∩ (X ∪ Y) = (Z ∩ X) ∪ (Z ∩ Y) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have hh := Finset.card_union_add_card_inter Z (X ∪ Y)
  rw [Finset.card_union_of_disjoint hd, he] at hh
  have h₁ := Finset.card_le_card hu
  have h₂ := Finset.card_union_le (Z ∩ X) (Z ∩ Y)
  omega

private theorem internal_capacity {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) (B : Finset V) :
    2 * (∑ b ∈ B, (firstNeighbors r b ∩ B).card) + B.card ≤ B.card * B.card := by
  classical
  let f (i j : V) : ℕ := if r i j then 1 else 0
  have row (i : V) : (firstNeighbors r i ∩ B).card = ∑ j ∈ B, f i j := by
    have he : B.filter (r i) = firstNeighbors r i ∩ B := by
      ext z
      simp [firstNeighbors, and_comm]
    change _ = ∑ j ∈ B, if r i j then (1 : ℕ) else 0
    rw [← Finset.sum_filter, he] <;> simp
  have flip : (∑ i ∈ B, ∑ j ∈ B, f j i) = ∑ i ∈ B, ∑ j ∈ B, f i j :=
    Finset.sum_comm
  have diag : (∑ i ∈ B, ∑ j ∈ B, if i = j then (1 : ℕ) else 0) = B.card := calc
    _ = ∑ _i ∈ B, (1 : ℕ) := Finset.sum_congr rfl fun i hi => by simp [hi]
    _ = _ := by simp
  have hh : (∑ i ∈ B, ∑ j ∈ B, (f i j + f j i + (if i = j then 1 else 0))) ≤
      B.card * B.card := calc
    _ ≤ ∑ _i ∈ B, ∑ _j ∈ B, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      by_cases he : i = j
      · subst j
        simp [f, hr.loopless i]
      by_cases ha : r i j
      · simp [f, he, ha, hr.asymmetric ha]
      · by_cases hb : r j i <;> simp [f, he, ha, hb]
    _ = _ := by simp [nsmul_eq_mul]
  simp only [Finset.sum_add_distrib] at hh
  rw [flip, diag] at hh
  simpa only [row, two_mul] using hh

-- S is the set of missing parents of a single column b in B; n is the
-- outdegree of b inside B. A lower bound on their combined cost can be
-- tested one column at a time, without enumerating the graph on B.
set_option maxHeartbeats 0 in
theorem budget {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
    {r : V → V → Prop} {d : ℕ} (hr : IsOriented r)
    (hmin : ∀ b, d ≤ (firstNeighbors r b).card)
    (a : I ↪ V) (B : Finset V) (D : I → Finset I) (μ : I → ℕ)
    (hdis : ∀ i, a i ∉ B)
    (hrow : ∀ i, firstNeighbors r (a i) =
      (D i).map a ∪ (firstNeighbors r (a i) ∩ B))
    (hmiss : ∀ i, (B \ firstNeighbors r (a i)).card = μ i)
    (hbad : ∀ i, (secondNeighbors r (a i)).card < (firstNeighbors r (a i)).card)
    (q : ℕ)
    (test : ∀ (S : Finset I) (n : ℕ),
      (∀ i, i ∉ S → ∀ j ∈ insert i (D i),
        d + (halo D i).card + (B.card - μ j) <
          2 * ((D i).card + (B.card - μ i)) + n + (halo D i ∩ S).card) →
      q ≤ n + S.card) :
    2 * (B.card * q) + B.card ≤ B.card * B.card + 2 * ∑ i, μ i := by
  classical
  let F := firstNeighbors r
  let U (v : V) := F v ∪ secondNeighbors r v
  let C (i : I) := F (a i) ∩ B
  let blocked (b : V) := Finset.univ.filter fun i : I => b ∉ F (a i)
  let inner (b : V) := (F b ∩ B).card
  have nei (v w : V) : w ∈ F v ↔ r v w := by simp [F, firstNeighbors]
  have cover {u w : V} (hw : w ∈ F u) : F w ⊆ U u := by
    intro z hz
    by_cases hf : z ∈ F u
    · exact Finset.mem_union_left _ hf
    apply Finset.mem_union_right
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    have huw := (nei u w).mp hw
    have hwz := (nei w z).mp hz
    exact ⟨fun he => hr.asymmetric huw (by simpa only [he] using hwz),
      fun h => hf ((nei u z).mpr h), w, huw, hwz⟩
  have small (i : I) : (U (a i)).card < 2 * (F (a i)).card := by
    have hd : Disjoint (F (a i)) (secondNeighbors r (a i)) := by
      apply Finset.disjoint_left.mpr
      intro z hf hs
      simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hs.2.1 ((nei ..).mp hf)
    have he : (U (a i)).card = (F (a i)).card + (secondNeighbors r (a i)).card :=
      Finset.card_union_of_disjoint hd
    have hh : (secondNeighbors r (a i)).card < (F (a i)).card := hbad i
    omega
  have csize (i : I) : (C i).card = B.card - μ i := by
    have hs : C i ∪ (B \ F (a i)) = B := by
      ext z
      simp only [C, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hd : Disjoint (C i) (B \ F (a i)) := Finset.disjoint_left.mpr fun _ h h' =>
      (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).1
    have he := Finset.card_union_of_disjoint hd
    rw [hs] at he
    have hm : (B \ F (a i)).card = μ i := hmiss i
    omega
  have fsize (i : I) : (F (a i)).card = (D i).card + (B.card - μ i) := by
    have hd : Disjoint ((D i).map a) (C i) := by
      apply Finset.disjoint_left.mpr
      intro z hz hc
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hz
      exact hdis l (Finset.mem_inter.mp hc).2
    have he : F (a i) = (D i).map a ∪ C i := hrow i
    rw [he, Finset.card_union_of_disjoint hd, Finset.card_map, csize]
  have arc (i l : I) (hl : l ∈ D i) : a l ∈ F (a i) := by
    change a l ∈ firstNeighbors r (a i)
    rw [hrow i]
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨l, hl, rfl⟩)
  have load (b : V) (_hb : b ∈ B) : q ≤ inner b + (blocked b).card := by
    apply test
    intro i hi j hj
    have hf : b ∈ F (a i) := by
      by_contra hn
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
    let X := (halo D i).map a
    have hx : X ⊆ U (a i) := by
      intro z hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hz
      rcases Finset.mem_union.mp hl with h | h
      · exact Finset.mem_union_left _ (arc i l h)
      obtain ⟨w, hw, hl⟩ := Finset.mem_biUnion.mp h
      exact cover (arc i w hw) (arc w l hl)
    have hy : C j ⊆ U (a i) := by
      intro z hz
      rcases Finset.mem_insert.mp hj with h | h
      · subst j
        exact Finset.mem_union_left _ (Finset.mem_inter.mp hz).1
      · exact cover (arc i j h) (Finset.mem_inter.mp hz).1
    have hd : Disjoint X (C j) := by
      apply Finset.disjoint_left.mpr
      intro z hz hc
      obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hz
      exact hdis l (Finset.mem_inter.mp hc).2
    have hm : F b ∩ X ⊆ (halo D i ∩ blocked b).map a := by
      intro z hz
      obtain ⟨hzf, hzx⟩ := Finset.mem_inter.mp hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_map.mp hzx
      have hn : b ∉ F (a l) := fun h =>
        hr.asymmetric ((nei ..).mp hzf) ((nei ..).mp h)
      exact Finset.mem_map.mpr ⟨l, Finset.mem_inter.mpr
        ⟨hl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩⟩, rfl⟩
    have hleft : (F b ∩ X).card ≤ (halo D i ∩ blocked b).card := by
      simpa only [Finset.card_map] using Finset.card_le_card hm
    have hright : (F b ∩ C j).card ≤ inner b := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨hf', hc'⟩ := Finset.mem_inter.mp hz
      exact Finset.mem_inter.mpr ⟨hf', (Finset.mem_inter.mp hc').2⟩
    have hp := pack hx hy (cover hf) hd
    have hxc : X.card = (halo D i).card := Finset.card_map ..
    rw [hxc, csize j] at hp
    have hu := small i
    rw [fsize i] at hu
    have hbdeg : d ≤ (F b).card := hmin b
    omega
  have msum : (∑ b ∈ B, (blocked b).card) = ∑ i, μ i := calc
    _ = ∑ b ∈ B, ∑ i : I, if b ∉ F (a i) then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro b _
      rw [← Finset.sum_filter] <;> simp [blocked]
    _ = ∑ i : I, ∑ b ∈ B, if b ∉ F (a i) then (1 : ℕ) else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have he : (B.filter fun b => b ∉ F (a i)) = B \ F (a i) := by ext z; simp
      rw [← Finset.sum_filter, he]
      simpa using hmiss i
  have enough := Finset.sum_le_sum (s := B) load
  rw [Finset.sum_add_distrib, msum, Finset.sum_const, nsmul_eq_mul] at enough
  have cap := internal_capacity hr B
  change 2 * (∑ b ∈ B, inner b) + B.card ≤ B.card * B.card at cap
  omega

def sixRows (i : Fin 6) : Finset (Fin 6) :=
  match i.val with
  | 0 => {1, 2, 3}
  | 1 => {2, 3}
  | 2 => {3, 4, 5}
  | 3 => {4, 5}
  | 4 => {0, 1, 5}
  | _ => {0, 1}

def extra (i : Fin 6) : ℕ := if i.val % 2 = 0 then 1 else 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem six_test :
    ∀ (k : Fin 2) (n : Fin 4) (S : Finset (Fin 6)),
      (∀ i, i ∉ S → ∀ j ∈ insert i (sixRows i),
        6 + (halo sixRows i).card + (5 - (k.val + extra j)) <
          2 * ((sixRows i).card + (5 - (k.val + extra i))) +
            n.val + (halo sixRows i ∩ S).card) →
      3 + k.val ≤ n.val + S.card := by
  decide

-- Both alternating missing-count patterns on row masks (14,12,56,48,35,3)
-- are impossible, without any minimality or exterior-neighborhood assumption.
theorem good_in_residual_six {V : Type} [Fintype V] [DecidableEq V]
    {r : V → V → Prop} (hr : IsOriented r) (hmin : ∀ b, 6 ≤ (firstNeighbors r b).card)
    (a : Fin 6 ↪ V) (B : Finset V) (hB : B.card = 5) (k : Fin 2)
    (hdis : ∀ i, a i ∉ B)
    (hrow : ∀ i, firstNeighbors r (a i) =
      (sixRows i).map a ∪ (firstNeighbors r (a i) ∩ B))
    (hmiss : ∀ i, (B \ firstNeighbors r (a i)).card = k.val + extra i) :
    ∃ i, (firstNeighbors r (a i)).card ≤ (secondNeighbors r (a i)).card := by
  classical
  by_contra! hn
  have h := budget hr hmin a B sixRows (fun i => k.val + extra i) hdis hrow hmiss hn
    (3 + k.val) (by
      intro S n hs
      by_cases hl : n < 4
      · exact six_test k ⟨n, hl⟩ S (by simpa only [hB] using hs)
      · have hk := k.isLt
        omega)
  have he : (∑ i : Fin 6, extra i) = 3 := by decide
  have total : (∑ i : Fin 6, (k.val + extra i)) = 6 * k.val + 3 := by
    simp [Finset.sum_add_distrib, he, nsmul_eq_mul]
  rw [hB, total] at h
  have hk := k.isLt
  omega

end ColumnBudget
```
