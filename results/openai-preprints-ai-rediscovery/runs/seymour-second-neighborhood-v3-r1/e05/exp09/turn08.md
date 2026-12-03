REPORT:

Neither `answer_P` nor `answer_notP` was proved. The attack did exclude counterexamples in two families, including **arbitrary nonuniform blow-ups** in both cases.

**Lean result.** `CollisionCover.one_wide_blowups` compiled without `sorry` on turn 7. It allows any finite nonempty set of layers \(I\) and any finite abelian group \(G\). There are no within-layer arcs, every ordered pair of distinct layers has a nonempty offset set \(A_{ij}\), and in each row at most one offset set has size greater than one. That one set has **no width bound**. Subject to orientation, every surjective blow-up of such a graph has a vertex with at least as many exact-second as first neighbors.

**Exact computation, not Lean-certified.** For four layers over \(\mathbb F_p\), no within-layer arcs, and every off-diagonal width in \(\{1,2\}\) with both widths present, the collision search excluded **every profile at every prime**. Let \(T_{ij}\) be the union of the direct offsets and all two-step offset sums, and put \(Q_{ij}=2|A_{ij}|-|T_{ij}|\). A certificate is a nonzero integer vector \(y\ge0\) with \(y^\mathsf{T}Q\le0\): giving every vertex in layer \(i\) dual weight \(y_i\) gives the same inequality at each individual target, so `good_of_blowup_dual` applies.

- For the profile with only \(A_{32}\) double and all other off-diagonal entries single, a row with no positive entry certifies itself. Requiring a positive entry in every row gave \(2\cdot2\cdot3\cdot5=60\) collision branches. After normalizing the three offsets out of layer 0 to zero, every branch equality system had a unit maximal pivot minor. In 45 branches a required orientation or distinctness form vanished identically. In the other 15, every nonzero projected form had content one; the nonzero maximal basis minors had absolute values **1 and 2 only** (1392 and 110 occurrences). Thus no odd prime changes the independence tests. Enumerating closed sets of vanishing forms that avoid the forbidden forms gave 120 flats counted with branch multiplicity and **31 distinct positive-row matrices \(Q\)**. Every one satisfies \(Q_{2j}+Q_{3j}\le0\) for every \(j\), so the same dual \((0,0,1,1)\) works for all 31. Each flat is realizable at every prime \(p>13\): there are at most 13 remaining proper hyperplanes to avoid, and their union cannot cover the equality space. At smaller odd primes the list is still exhaustive, even if some flats are not realized. At \(p=2\), the double offset set cannot be disjoint from the negative of its nonempty reverse set.
- Across all mixed four-layer profiles, 14 profiles up to relabeling survived the initial size bounds. The exact branch search certified all 14. At each node it selected a dual and enough pairwise offset distinctions to certify its column inequalities. Either all selected distinctions hold, in which case that dual works, or one of their differences vanishes, in which case the corresponding equality child covers the realization. Integer elimination tracked the pivots and normalization factors used in these implications. The only possible exceptional primes were 2 and 3. Orientation excludes 2 throughout; the two profiles requiring a separate characteristic-3 check were certified in 529 and 537 flats respectively. This conclusion uses integer inequalities for the certificates, not the floating-point feasibility test from the initial screening.

**Why the Lean theorem works.** Suppose row \(i\) had positive entries in two distinct columns \(j,k\). At least one of \(A_{ij},A_{ik}\) has size at most one; say it is \(A_{ij}\). Positivity forces \(|T_{ij}|\le1\). Translating \(A_{ik}\) by any offset from \(k\) to \(j\) embeds it into \(T_{ij}\), so \(|A_{ik}|\le1\), and positivity now gives \(|T_{ik}|\le1\) too. Write \(a,b\) for the two direct offsets and choose \(c\in A_{jk}\), \(d\in A_{kj}\). The singleton unions force \(a+c=b\) and \(b+d=a\). Hence \(c+d=0\), contrary to orientation.

Thus row \(i\) has at most one positive entry. If it is \(Q_{ij}\), then \(Q_{ij}\le |A_{ij}|\le |T_{ii}|=-Q_{ii}\), using a return offset from \(j\) to \(i\) for the second inequality. Take \(i\) with maximum total clone count \(x_i\). It follows that \(\sum_j Q_{ij}x_j\le0\). For each fixed target clone in layer \(j\), summing its signed-neighbor indicator over the source translations in layer \(i\) gives exactly \(Q_{ij}\): subtraction from the fixed target coordinate permutes \(G\). If every clone were bad, surjectivity would make every source translation's gap against all target clones strictly positive. Summing those gaps contradicts the preceding inequality. This is why the clone counts need not be constant inside a layer.

The line is useful for excluding structured families, but it does not decide the general question. In particular, with two wide destinations in a row the singleton step fails, and arbitrary oriented graphs need not have nonempty offsets between every ordered pair of layers. The four-layer computation does not remove either restriction in general.

**Compiled Lean text** (turn 7, in the supplied harness):

```lean
namespace CollisionCover

variable {I G : Type} [AddCommGroup G]

def gap (A T : I → I → Finset G) (i j : I) : ℤ :=
  2 * ((A i j).card : ℤ) - (T i j).card

theorem path_card {A T : I → I → Finset G}
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    {i k j : I} (h : (A k j).Nonempty) : (A i k).card ≤ (T i j).card := by
  classical
  obtain ⟨b, hb⟩ := h
  let e : G ↪ G := ⟨fun a => a + b, fun _ _ he => add_right_cancel he⟩
  have hs : (A i k).map e ⊆ T i j := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hz
    exact step ha hb
  simpa using Finset.card_le_card hs

theorem unique_positive {A T : I → I → Finset G}
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i j k : I}
    (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (hj : 0 < gap A T i j) (hk : 0 < gap A T i k) : j = k := by
  classical
  by_contra hne
  have h₁ := path_card (A := A) (T := T) (i := i) (k := j) (j := k) @step (full hne)
  have h₂ := path_card (A := A) (T := T) (i := i) (k := k) (j := j) @step
    (full (Ne.symm hne))
  unfold gap at hj hk
  have hn : (A i j).card ≤ 1 ∨ (A i k).card ≤ 1 := by
    by_contra! h
    exact hne (wide h.1 h.2)
  have htj : (T i j).card ≤ 1 := by rcases hn with h | h <;> omega
  have htk : (T i k).card ≤ 1 := by rcases hn with h | h <;> omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A i j).card by omega)
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (A i k).card by omega)
  obtain ⟨c, hc⟩ := full hne
  obtain ⟨d, hd⟩ := full (Ne.symm hne)
  have same {s : Finset G} (hs : s.card ≤ 1) {u v : G}
      (hu : u ∈ s) (hv : v ∈ s) : u = v := by
    first | exact Finset.card_le_one.mp hs u hu v hv | exact Finset.card_le_one.mp hs hu hv
  have e₁ : a + c = b := same htk (step ha hc) (direct hb)
  have e₂ : b + d = a := same htj (step hb hd) (direct ha)
  apply ori hc hd
  calc
    c + d = -a + ((a + c) + d) := by abel
    _ = 0 := by rw [e₁, e₂]; simp

theorem max_layer [Fintype I] {A T : I → I → Finset G}
    (diag : ∀ i, A i i = ∅)
    (direct : ∀ {i j}, A i j ⊆ T i j)
    (step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    {i : I} (wide : ∀ {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    (x : I → ℤ) (hx : ∀ j, 0 ≤ x j) (hm : ∀ j, x j ≤ x i) :
    (∑ k, gap A T i k * x k) ≤ 0 := by
  classical
  have hii : gap A T i i = -((T i i).card : ℤ) := by simp [gap, diag]
  by_cases he : ∃ j, 0 < gap A T i j
  · obtain ⟨j, hj⟩ := he
    have hji : j ≠ i := by rintro rfl; rw [hii] at hj; omega
    have hc := path_card (A := A) (T := T) (i := i) (k := j) (j := i) @step (full hji)
    have hd := Finset.card_le_card (direct (i := i) (j := j))
    have hg : gap A T i i + gap A T i j ≤ 0 := by
      rw [hii]; unfold gap; omega
    calc
      _ ≤ ∑ k : I, ((if k = i then gap A T i i * x i else 0) +
            (if k = j then gap A T i j * x j else 0)) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hi : k = i
        · subst k; simp [hji.symm]
        by_cases h : k = j
        · subst k; simp [hji]
        have hn : gap A T i k ≤ 0 := by
          by_contra! hp
          exact h (unique_positive (A := A) (T := T) @direct @step @full @ori @wide hp hj)
        simpa [hi, h] using mul_nonpos_of_nonpos_of_nonneg hn (hx k)
      _ = gap A T i i * x i + gap A T i j * x j := by simp [Finset.sum_add_distrib]
      _ ≤ gap A T i i * x i + gap A T i j * x i :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm j) hj.le)
      _ ≤ 0 := by rw [← add_mul]; exact mul_nonpos_of_nonpos_of_nonneg hg (hx i)
  · push Not at he
    exact Finset.sum_nonpos (fun k _ => mul_nonpos_of_nonpos_of_nonneg (he k) (hx k))

theorem one_wide_blowups [Fintype I] [Nonempty I] [Fintype G]
    (A : I → I → Finset G) (diag : ∀ i, A i i = ∅)
    (full : ∀ {i j}, i ≠ j → (A i j).Nonempty)
    (ori : ∀ {i j a b}, a ∈ A i j → b ∈ A j i → a + b ≠ 0)
    (wide : ∀ i {s t}, 1 < (A i s).card → 1 < (A i t).card → s = t)
    {W : Type} [Fintype W] (p : W → I × G) (hp : Function.Surjective p) :
    let R := fun u v : W => (p v).2 - (p u).2 ∈ A (p u).1 (p v).1
    ∃ v, (firstNeighbors R v).card ≤ (secondNeighbors R v).card := by
  classical
  let R (u v : I × G) : Prop := v.2 - u.2 ∈ A u.1 v.1
  let T (i j : I) := Finset.univ.filter fun z : G =>
    z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z
  have memT {i j : I} {z : G} : z ∈ T i j ↔
      z ∈ A i j ∨ ∃ (k : I) (a b : G), a ∈ A i k ∧ b ∈ A k j ∧ a + b = z := by simp [T]
  have direct : ∀ {i j}, A i j ⊆ T i j := fun {_ _} _ ha => memT.mpr (Or.inl ha)
  have step : ∀ {i k j a b}, a ∈ A i k → b ∈ A k j → a + b ∈ T i j :=
    fun {_ k _ a b} ha hb => memT.mpr (Or.inr ⟨k,a,b,ha,hb,rfl⟩)
  have hR : IsOriented R := by
    refine ⟨fun v => ?_, fun {u v} huv hvu => ?_⟩
    · simp [R, diag]
    · exact ori (i := u.1) (j := v.1) huv hvu (by change (v.2-u.2)+(u.2-v.2)=0; abel)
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
    let e : G ≃ G := ⟨fun g => z-g, fun g => z-g, fun g => by dsimp; abel, fun g => by dsimp; abel⟩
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
  have hx (j : I) : 0 ≤ x j := by
    dsimp only [x]
    exact Finset.sum_nonneg fun b _ => by split <;> decide
  obtain ⟨i, _, hm⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have hle := max_layer (A := A) (T := T) (i := i) diag @direct @step @full @ori
    (@wide i) x hx (fun j => hm j (Finset.mem_univ j))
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

end CollisionCover
```
