```lean
namespace ClusterQuotient

variable {X : Type*} [MetricSpace X] [DecidableEq X]

def Isolated (K : ℝ) (S A : Finset X) : Prop :=
  A ⊆ S ∧ ∃ d : ℝ,
    (∀ x ∈ A, ∀ y ∈ A, dist x y ≤ d) ∧
    ∀ x ∈ A, ∀ y ∈ S, y ∉ A → K * d ≤ dist x y

def Child (S A : Finset X) : Prop :=
  Isolated 4 S A ∧ A ≠ S ∧
    ∀ B, Isolated 4 S B → B ≠ S → A ⊆ B → B ⊆ A

structure Partition (S : Finset X) where
  cell : X → Finset X
  rep : X → X
  maximal : ∀ x ∈ S, Child S (cell x)
  own : ∀ x ∈ S, x ∈ cell x
  marked : ∀ x ∈ S, rep x ∈ cell x
  same : ∀ x ∈ S, ∀ y ∈ cell x, rep y = rep x

def Partition.Q {S : Finset X} (p : Partition S) : Finset X := S.image p.rep

theorem Partition.rep_mem_Q {S : Finset X} (p : Partition S) {x : X}
    (hx : x ∈ S) : p.rep x ∈ p.Q := Finset.mem_image_of_mem _ hx

theorem Partition.Q_subset {S : Finset X} (p : Partition S) : p.Q ⊆ S := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact (p.maximal x hx).1.1 (p.marked x hx)

theorem Partition.fixed {S : Finset X} (p : Partition S) {i : X}
    (hi : i ∈ p.Q) : p.rep i = i := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
  exact p.same x hx _ (p.marked x hx)

theorem Partition.spread {S : Finset X} (p : Partition S) {x j : X}
    (hx : x ∈ S) (hj : j ∈ p.Q) (hne : p.rep x ≠ j) :
    ∀ u ∈ p.cell x, ∀ v ∈ p.cell x, 4 * dist u v ≤ dist (p.rep x) j := by
  obtain ⟨_, d, hd, hg⟩ := (p.maximal x hx).1
  have out : j ∉ p.cell x := fun h =>
    hne ((p.same x hx j h).symm.trans (p.fixed hj))
  intro u hu v hv
  linarith [hd u hu v hv, hg _ (p.marked x hx) j (p.Q_subset hj) out]

theorem Partition.leg {S : Finset X} (p : Partition S) {x j : X}
    (hx : x ∈ S) (hj : j ∈ p.Q) (hne : p.rep x ≠ j) :
    4 * dist x (p.rep x) ≤ dist (p.rep x) j :=
  p.spread hx hj hne x (p.own x hx) _ (p.marked x hx)

theorem Partition.no_isolated_quotient {S : Finset X} (p : Partition S)
    {T : Finset X} (hT : Isolated 12 p.Q T) (hne : T ≠ p.Q)
    {i j : X} (hi : i ∈ T) (hj : j ∈ T) : i = j := by
  classical
  by_contra hij
  obtain ⟨ht, d, hd, hg⟩ := hT
  let U := S.filter (fun x => p.rep x ∈ T)
  have memU (x : X) : x ∈ U ↔ x ∈ S ∧ p.rep x ∈ T := Finset.mem_filter
  have short (x : X) (hx : x ∈ U) : 4 * dist x (p.rep x) ≤ d := by
    obtain ⟨hs, htx⟩ := (memU x).mp hx
    by_cases he : p.rep x = i
    · exact (p.leg hs (ht hj) (by rwa [he])).trans (hd _ htx _ hj)
    · exact (p.leg hs (ht hi) he).trans (hd _ htx _ hi)
  have iso : Isolated 4 S U := by
    refine ⟨Finset.filter_subset _ _, 3*d/2, ?_, ?_⟩
    · intro x hx y hy
      have hh := hd _ ((memU x).mp hx).2 _ ((memU y).mp hy).2
      have a := dist_triangle x (p.rep x) y
      have b := dist_triangle (p.rep x) (p.rep y) y
      rw [dist_comm (p.rep y) y] at b
      linarith [short x hx, short y hy]
    · intro x hx y hys hy
      obtain ⟨hxs, hxt⟩ := (memU x).mp hx
      have hyt : p.rep y ∉ T := fun h => hy ((memU y).mpr ⟨hys, h⟩)
      have hxy : p.rep x ≠ p.rep y := fun e => hyt (e ▸ hxt)
      have a := p.leg hxs (p.rep_mem_Q hys) hxy
      have b := p.leg hys (p.rep_mem_Q hxs) hxy.symm
      rw [dist_comm (p.rep y) (p.rep x)] at b
      have c := dist_triangle (p.rep x) x (p.rep y)
      rw [dist_comm (p.rep x) x] at c
      linarith [dist_triangle x y (p.rep y), hg _ hxt _ (p.rep_mem_Q hys) hyt]
  have proper : U ≠ S := by
    intro he
    apply hne
    apply le_antisymm ht
    intro z hz
    have hzU : z ∈ U := he ▸ p.Q_subset hz
    simpa only [p.fixed hz] using ((memU z).mp hzU).2
  have his := p.Q_subset (ht hi)
  have hjs := p.Q_subset (ht hj)
  have contained : p.cell i ⊆ U := by
    intro x hx
    apply (memU x).mpr
    exact ⟨(p.maximal i his).1.1 hx, by rwa [p.same i his x hx, p.fixed (ht hi)]⟩
  have hju : j ∈ U := (memU j).mpr ⟨hjs, by rwa [p.fixed (ht hj)]⟩
  have hjc := (p.maximal i his).2.2 U iso proper contained hju
  have eq := p.same i his j hjc
  rw [p.fixed (ht hj), p.fixed (ht hi)] at eq
  exact hij eq.symm

theorem subset_doubling {S A : Set RealL2} {b : ℕ} (hAS : A ⊆ S)
    (h : DoublingAtMost S b) : DoublingAtMost A (b*b) := by
  classical
  let inc (x : A) : S := ⟨x.val, hAS x.property⟩
  intro x r hr
  obtain ⟨C, hC, hcov⟩ := h (inc x) r hr
  choose E hE he using fun c : S => h c (r/2) (half_pos hr)
  let pool := C.biUnion E
  let U := pool.filter (fun c => ∃ a : A, dist (inc a) c < r/4)
  have ex (c : S) (hc : c ∈ U) : ∃ a : A, dist (inc a) c < r/4 :=
    (Finset.mem_filter.mp hc).2
  choose m hm using ex
  let mark (z : {c // c ∈ U}) := m z.val z.property
  refine ⟨U.attach.image mark, ?_, ?_⟩
  · calc
      (U.attach.image mark).card ≤ U.attach.card := Finset.card_image_le
      _ = U.card := by simp
      _ ≤ pool.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ ∑ c ∈ C, (E c).card := by apply Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ C, b := Finset.sum_le_sum (fun c _ => hE c)
      _ = C.card*b := by simp
      _ ≤ b*b := Nat.mul_le_mul_right _ hC
  · intro y hy
    obtain ⟨c, hc, hyc⟩ := hcov (inc y) hy
    obtain ⟨z, hz, hyz⟩ := he c (inc y) hyc
    have hyz' : dist (inc y) z < r/4 := by linarith
    have hzu : z ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨c, hc, hz⟩, ⟨y, hyz'⟩⟩
    let w : {c // c ∈ U} := ⟨z, hzu⟩
    refine ⟨mark w, Finset.mem_image_of_mem mark (Finset.mem_attach _ _), ?_⟩
    change dist (inc y) (inc (m z hzu)) < r/2
    have t := dist_triangle (inc y) z (inc (m z hzu))
    rw [dist_comm z (inc (m z hzu))] at t
    linarith [hm z hzu]

end ClusterQuotient
```
