REPORT:

**Neither `answer_P` nor `answer_notP` is proved.** The deletion-circulation argument does select a bypass of the *same* redundant arc. It gives a stronger restriction on the partner: one can select a positive-flow arc \(i\to k\) inside \(I=\{v:v\to d\}\) such that
\[
K_i=\varnothing,\qquad |K_k|\le 1,\qquad w(K_k)<2w_d.
\]
The bound of one private vertex is sharp under the positive-surplus hypothesis. An exact example forces a dirty partner, a joint-only exterior loss, and a drop in the clean tail’s coefficient, all for the **unique** eligible pair.

**Why the selection works.** Let \(N\) be the signed matrix after isolating \(d\), \(M\) the original matrix, and \(T=\{i:d\in S_i\}\). Suppose \(f\ge0\) is supported on surviving arcs, with equal incoming and outgoing margins \(y\) and \(y^\top N\le0\). Then \(y_d=0\). For \(i\ne d\), the exact row identity is
\[
(Mw)_i=(Nw)_i+M_{id}w_d-w(K_i).
\]
Indeed, away from column \(d\), first neighbors are unchanged, and the old seconds missing after deletion are exactly those for which every intermediate was \(d\). In particular \(K_i\ne\varnothing\) implies \(i\in I\).

Every flow arc entering \(I\) from outside \(I\) starts in \(T\): its tail is not \(d\), is not a first predecessor of \(d\), and reaches \(d\) through its head. Since \(I\cap T=\varnothing\), the margin equalities give
\[
y(I)-y(T)=f(I,I)-f(T,V\setminus I).
\]
Multiplying the row identity by \(y_i\) and summing therefore gives, for \(w\ge0\),
\[
y^\top Mw\le w_d f(I,I)-\sum_i y_i w(K_i).
\]
The left side is strictly positive if \(Mw>0\) and \(y\ne0\); the selection only needs \(y^\top Mw>0\).

For the partner bound, write \(u=w_d=\min_j w_j\), \(p_i=w(K_i)\), \(a_i=\min(u,p_i)\), and \(b_i=p_i-a_i\). Equal margins give the **single** cost allocation
\[
\sum_{ij}f_{ij}(a_i+b_j)=\sum_i y_i p_i.
\]
Thus positive surplus forces some internal arc of positive flow with \(a_i+b_k<u\); otherwise the allocated cost on internal arcs alone pays \(u f(I,I)\). Now \(p_i<u\), so \(K_i=\varnothing\), since any member costs at least \(u\). Also \(p_k=b_k+a_k<2u\), so \(K_k\) has at most one member. This uses the residual private cost at the head without charging the same cost twice.

**Exact diagnostic.** Take \(d=11\). The following are all arcs of the deletion, listed as `head:flow` with integer flow units. Restore \(0,1,2\to d\) and \(d\to4\), and use \(w=\mathbf1\).

```text
 0   1:91  3:6
 1   2:92
 2   0:92
 3   4:6
 4   6:10
 5   0:5   1:1
 6   7:1   8:20
 7   4:1   8:11   9:15
 8   4:1   5:6    9:2   10:22
 9   4:1   6:1   10:15
10   4:1   6:10   7:26
```

Both margins on vertices \(0,\ldots,10\) are
\[
(97,92,92,6,10,6,21,27,31,17,37).
\]
The deletion dual columns on these vertices are
\[
(-25,-20,-11,-1,0,-17,0,0,-16,0,0).
\]
Here \(I=\{0,1,2\}\), \(T=\{5\}\), \(K_0=\varnothing\), and \(K_1=K_2=\{4\}\). The original surplus is exactly \(-90+(281-6)-184=1\). Every deletion arc has positive flow, yet the only clean internal tail and bypass are \(i=0,k=1\). Upon deleting \(0\to d,1\to d\), vertex \(5\) loses \(d\) as a second neighbor only jointly, \(0\) loses its sole bypass through \(1\), and \(1\) retains its bypass through \(2\). Thus the paired difference is exactly
\[
D\beta=\beta_d(e_0+2e_1-e_5)-\beta_4e_1.
\]
This is **not** an obstruction: vertices \(3\) and \(d\) both have first set \(\{4\}\) and second set \(\{6\}\). In particular, the original signed matrix has identical rows and no inverse. The example rules out obtaining a better pair from positive circulation surplus alone, not from all the hypotheses of a minimal obstruction.

The exhaustive unit-flow Hamilton-cycle test on deletion orders \(3,4,5,6\) found respectively \(3,8,465,7509\) labeled positive-surplus extensions with nonempty outgoing set at \(d\). Each admitted an all-clean eligible pair. Nevertheless, \(15\) cases at order \(5\) and \(12\) at order \(6\) forced a joint exterior loss for every eligible pair. The integer certificate above, rather than a negative search result, establishes that a dirty partner can be forced.

**What remains.** The line is useful as a conditional reduction, not yet as a proof of \(P\). Vertex minimality does not supply the required equal-margin circulation. Even given one, the surviving dirty case still needs the inverse identities. Specifically, when \(K_k=\{h\}\), write \(C=c_i e_i+c_k e_k-\mathbf1_L\). For a genuine \(B=M^{-1}\ge0\), normalize \(\beta_d=1\) and set \(s=\beta_h\). Then \(z=B(C-s e_k)\), and mixed feasibility is exactly \(s\ge0,\ z\ge e_d+s e_h\): the latter vector itself realizes \(\beta\). For a fixed dirty share \(t\), the mixed constraint becomes
\[
((1-t)c_i+t c_k)(z_d-1)\ \ge\ t(z_h-s).
\]
It is affine in \(s\), so it suffices to check the endpoints of the feasible interval for the **same** share satisfying the forward constraints. I did not force incompatible shares or find a genuine inverse passing the obstruction test.

**Compiled Lean text.** The following are the successful turn-4 and turn-7 declarations, in their sandbox namespace context. Both submissions exited `0`; neither uses `sorry`.

```lean
namespace DeletionCirculation

open _root_.Problem.Problem

def cut {V : Type} (r : V → V → Prop) (d a b : V) : Prop :=
  a ≠ d ∧ b ≠ d ∧ r a b

noncomputable def privateSet {V : Type} [Fintype V] (r : V → V → Prop) (d i : V) :
    Finset V := by
  classical
  exact (secondNeighbors r i).filter (fun j => j ≠ d ∧ j ∉ secondNeighbors (cut r d) i)

variable {V : Type} [Fintype V] {r : V → V → Prop} {d i j : V}

theorem mem_first : j ∈ firstNeighbors r i ↔ r i j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_second : j ∈ secondNeighbors r i ↔
    j ≠ i ∧ ¬ r i j ∧ ∃ a, r i a ∧ r a j := by
  classical
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

theorem mem_private : j ∈ privateSet r d i ↔
    j ∈ secondNeighbors r i ∧ j ≠ d ∧ j ∉ secondNeighbors (cut r d) i := by
  classical
  exact Finset.mem_filter

theorem private_iff (hi : i ≠ d) :
    j ∈ privateSet r d i ↔ j ∈ secondNeighbors r i ∧ j ≠ d ∧
      ∀ a, r i a → r a j → a = d := by
  rw [mem_private]
  constructor
  · rintro ⟨hs, hj, hn⟩
    obtain ⟨hji, hij, _⟩ := mem_second.mp hs
    refine ⟨hs, hj, fun a hia haj => ?_⟩
    by_contra ha
    exact hn (mem_second.mpr
      ⟨hji, fun h => hij h.2.2, a, ⟨hi, ha, hia⟩, ha, hj, haj⟩)
  · rintro ⟨hs, hj, hall⟩
    refine ⟨hs, hj, fun hc => ?_⟩
    obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hc
    exact hia.2.1 (hall a hia.2.2 haj.2.2)

theorem private_arcs (hi : i ≠ d) (hp : j ∈ privateSet r d i) :
    r i d ∧ r d j := by
  obtain ⟨hs, _, hall⟩ := (private_iff hi).mp hp
  obtain ⟨_, _, a, hia, haj⟩ := mem_second.mp hs
  obtain rfl := hall a hia haj
  exact ⟨hia, haj⟩

theorem cut_second_sub (h : j ∈ secondNeighbors (cut r d) i) :
    j ∈ secondNeighbors r i := by
  obtain ⟨hji, hn, a, hia, haj⟩ := mem_second.mp h
  exact mem_second.mpr ⟨hji, fun hij => hn ⟨hia.1, haj.2.1, hij⟩,
    a, hia.2.2, haj.2.2⟩

noncomputable def ind (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem signed_eq (r : V → V → Prop) (i j : V) :
    (signedNeighbor r i j : ℚ) = ind (r i j) - ind (j ∈ secondNeighbors r i) := by
  classical
  by_cases hf : r i j <;> by_cases hs : j ∈ secondNeighbors r i <;>
    simp [signedNeighbor, mem_first, ind, hf, hs]

theorem entry (hi : i ≠ d) (j : V) :
    (signedNeighbor r i j : ℚ) = (signedNeighbor (cut r d) i j : ℚ) +
      ind (j = d) * (signedNeighbor r i d : ℚ) - ind (j ∈ privateSet r d i) := by
  classical
  by_cases hj : j = d
  · subst j
    have hc : (signedNeighbor (cut r d) i d : ℚ) = 0 := by
      simp [signed_eq, ind, mem_second, cut]
    simp [hc, ind, mem_private]
  · have hf : cut r d i j ↔ r i j := by simp [cut, hi, hj]
    by_cases ht : j ∈ secondNeighbors (cut r d) i
    · have hs := cut_second_sub ht
      simp [signed_eq, ind, hf, hj, mem_private, hs, ht]
    · by_cases hs : j ∈ secondNeighbors r i <;>
        simp [signed_eq, ind, hf, hj, mem_private, hs, ht]

noncomputable def gap (r : V → V → Prop) (w : V → ℚ) (i : V) : ℚ :=
  ∑ j, (signedNeighbor r i j : ℚ) * w j

theorem row_identity (hi : i ≠ d) (w : V → ℚ) :
    gap r w i = gap (cut r d) w i + signedNeighbor r i d * w d -
      (privateSet r d i).sum w := by
  classical
  have he (j : V) : (signedNeighbor r i j : ℚ) * w j =
      (signedNeighbor (cut r d) i j : ℚ) * w j +
      (if j = d then (signedNeighbor r i d : ℚ) * w j else 0) -
      (if j ∈ privateSet r d i then w j else 0) := by
    conv_lhs => rw [entry hi j]
    unfold ind
    split_ifs <;> ring
  have hs : (∑ j : V, if j ∈ privateSet r d i then w j else 0) =
      (privateSet r d i).sum w := by
    rw [← Finset.sum_filter]
    have e : Finset.univ.filter (fun j : V => j ∈ privateSet r d i) = privateSet r d i := by
      ext j
      simp
    rw [e]
  unfold gap
  calc
    _ = _ := Finset.sum_congr rfl (fun j _ => he j)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hs]; simp

theorem arc_budget (h : cut r d i j) :
    ind (r j d) - ind (d ∈ secondNeighbors r i) ≤ ind (r i d ∧ r j d) := by
  classical
  by_cases hj : r j d
  · by_cases hi : r i d
    · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hi, hj, hs]
    · have hs : d ∈ secondNeighbors r i :=
        mem_second.mpr ⟨Ne.symm h.1, hi, j, h.2.2, hj⟩
      simp [ind, hi, hj, hs]
  · by_cases hs : d ∈ secondNeighbors r i <;> simp [ind, hj, hs]

structure Data (r : V → V → Prop) (d : V) (f : V → V → ℚ) (y : V → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ f i j
  support : ∀ i j, ¬ cut r d i j → f i j = 0
  outgoing : ∀ i, ∑ j, f i j = y i
  incoming : ∀ j, ∑ i, f i j = y j
  dual : ∀ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) ≤ 0

noncomputable def internal (r : V → V → Prop) (d : V) (f : V → V → ℚ) : ℚ :=
  ∑ i, ∑ j, f i j * ind (r i d ∧ r j d)

variable {f : V → V → ℚ} {y w : V → ℚ}

theorem column_budget (c : Data r d f y) :
    (∑ i, y i * (signedNeighbor r i d : ℚ)) ≤ internal r d f := by
  classical
  let a := fun i : V => ind (r i d)
  let b := fun i : V => ind (d ∈ secondNeighbors r i)
  have ha : (∑ i, ∑ j, f i j * a j) = ∑ j, y j * a j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, c.incoming]
  have hb : (∑ i, ∑ j, f i j * b i) = ∑ i, y i * b i := by
    simp_rw [← Finset.sum_mul, c.outgoing]
  calc
    _ = ∑ i, y i * (a i - b i) := by simp only [signed_eq, a, b]
    _ = ∑ i, ∑ j, f i j * (a j - b i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ha, hb]
    _ ≤ _ := by
      unfold internal
      refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
      by_cases h : cut r d i j
      · exact mul_le_mul_of_nonneg_left (arc_budget h) (c.nonneg i j)
      · simp [c.support i j h]

theorem budget (c : Data r d f y) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, y i * gap r w i) ≤ w d * internal r d f -
      ∑ i, y i * (privateSet r d i).sum w := by
  classical
  have hz : y d = 0 := by
    rw [← c.outgoing d]
    exact Finset.sum_eq_zero (fun j _ => c.support d j (fun h => h.1 rfl))
  have hc : (∑ i, y i * gap (cut r d) w i) ≤ 0 := by
    calc
      _ = ∑ j, (∑ i, y i * (signedNeighbor (cut r d) i j : ℚ)) * w j := by
        simp only [gap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ ≤ 0 := Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (c.dual j) (hw j))
  have he (i : V) : y i * gap r w i =
      y i * gap (cut r d) w i + y i * (signedNeighbor r i d : ℚ) * w d -
      y i * (privateSet r d i).sum w := by
    by_cases h : i = d
    · subst i; simp [hz]
    · rw [row_identity h w]; ring
  calc
    _ = (∑ i, y i * gap (cut r d) w i) +
        (∑ i, y i * (signedNeighbor r i d : ℚ)) * w d -
        ∑ i, y i * (privateSet r d i).sum w := by
      simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (column_budget c) (hw d)]

theorem clean_bypass_of_surplus (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hpos : 0 < ∑ i, y i * gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  by_contra hn
  have cost (i j : V) : w d * (f i j * ind (r i d ∧ r j d)) ≤
      f i j * (privateSet r d i).sum w := by
    have hz : 0 ≤ (privateSet r d i).sum w := Finset.sum_nonneg (fun k _ => hw k)
    by_cases hij : r i d ∧ r j d
    · by_cases hf : 0 < f i j
      · have ha : cut r d i j := by
          by_contra h
          exact hf.ne' (c.support i j h)
        have hne : (privateSet r d i).Nonempty := Finset.nonempty_iff_ne_empty.mpr
          (fun he => hn ⟨i, j, hf, ha, hij.1, hij.2, he⟩)
        obtain ⟨u, hu⟩ := hne
        have hle : w d ≤ (privateSet r d i).sum w :=
          (hmin u).trans (Finset.single_le_sum (f := w) (fun k _ => hw k) hu)
        simpa [ind, hij, mul_comm (w d)] using mul_le_mul_of_nonneg_left hle (c.nonneg i j)
      · have hzero := le_antisymm (le_of_not_gt hf) (c.nonneg i j)
        simp [hzero]
    · simp [ind, hij, mul_nonneg (c.nonneg i j) hz]
  have hbound : w d * internal r d f ≤ ∑ i, y i * (privateSet r d i).sum w := by
    calc
      _ = ∑ i, ∑ j, w d * (f i j * ind (r i d ∧ r j d)) := by
        simp only [internal, Finset.mul_sum]
      _ ≤ ∑ i, ∑ j, f i j * (privateSet r d i).sum w :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => cost i j))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_mul, c.outgoing]
  linarith [budget c hw]

theorem clean_bypass (c : Data r d f y) (hw : ∀ j, 0 ≤ w j)
    (hmin : ∀ j, w d ≤ w j) (hy : ∃ i, 0 < y i) (hg : ∀ i, 0 < gap r w i) :
    ∃ i k, 0 < f i k ∧ cut r d i k ∧ r i d ∧ r k d ∧ privateSet r d i = ∅ := by
  classical
  have hnny (i : V) : 0 ≤ y i := by
    rw [← c.outgoing i]
    exact Finset.sum_nonneg (fun j _ => c.nonneg i j)
  obtain ⟨v, hv⟩ := hy
  exact clean_bypass_of_surplus c hw hmin
    (Finset.sum_pos' (fun i _ => mul_nonneg (hnny i) (hg i).le)
      ⟨v, Finset.mem_univ _, mul_pos hv (hg v)⟩)

end DeletionCirculation

namespace DeletionPartner

variable {V : Type} [Fintype V]

noncomputable def mass (E : V → V → Prop) (f : V → V → ℚ) : ℚ := by
  classical
  exact ∑ i, ∑ j, if E i j then f i j else 0

theorem residual_bound (E : V → V → Prop) {f : V → V → ℚ} {y : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) {u : ℚ} (hu : 0 ≤ u)
    (p : V → ℚ) (hp : ∀ i, 0 ≤ p i) :
    u * mass E f - (∑ i, y i * p i) ≤
      mass E (fun i j => f i j * max (u - min u (p i) - (p j - min u (p j))) 0) := by
  classical
  let a (i : V) := min u (p i)
  let b (i : V) := p i - a i
  let c (i j : V) := max (u - a i - b j) 0
  change _ ≤ mass E (fun i j => f i j * c i j)
  have ha (i : V) : 0 ≤ a i := le_min hu (hp i)
  have hb (i : V) : 0 ≤ b i := sub_nonneg.mpr (min_le_right _ _)
  have h₁ : (∑ i, ∑ j, f i j * a i) = ∑ i, y i * a i := by
    simp_rw [← Finset.sum_mul, hout]
  have h₂ : (∑ i, ∑ j, f i j * b j) = ∑ j, y j * b j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hin]
  have hcost : (∑ i, ∑ j, f i j * (a i + b j)) = ∑ i, y i * p i := by
    calc
      _ = (∑ i, ∑ j, f i j * a i) + ∑ i, ∑ j, f i j * b j := by
        simp only [mul_add, Finset.sum_add_distrib]
      _ = _ := by
        rw [h₁, h₂, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [b]
        ring
  apply sub_le_iff_le_add.mpr
  rw [← hcost]
  unfold mass
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  by_cases h : E i j
  · simp only [if_pos h]
    have hle : u - a i - b j ≤ c i j := le_max_left _ _
    have hd : u ≤ c i j + (a i + b j) := by linarith
    calc
      u * f i j = f i j * u := mul_comm _ _
      _ ≤ f i j * (c i j + (a i + b j)) := mul_le_mul_of_nonneg_left hd (hf i j)
      _ = _ := by ring
  · simp only [if_neg h, mul_zero, zero_add]
    exact mul_nonneg (hf i j) (add_nonneg (ha i) (hb j))

theorem clean_to_light (E : V → V → Prop) {f : V → V → ℚ} {y w : V → ℚ}
    (hf : ∀ i j, 0 ≤ f i j) (hout : ∀ i, ∑ j, f i j = y i)
    (hin : ∀ j, ∑ i, f i j = y j) (d : V) (K : V → Finset V)
    (hw : ∀ j, 0 ≤ w j) (hmin : ∀ j, w d ≤ w j)
    (hgap : (∑ i, y i * (K i).sum w) < w d * mass E f) :
    ∃ i k, E i k ∧ 0 < f i k ∧ K i = ∅ ∧
      (K k).sum w < 2 * w d ∧ (K k).card ≤ 1 := by
  classical
  let p (i : V) := (K i).sum w
  have hp (i : V) : 0 ≤ p i := Finset.sum_nonneg (fun j _ => hw j)
  let g (i j : V) :=
    f i j * max (w d - min (w d) (p i) - (p j - min (w d) (p j))) 0
  have hpos : 0 < mass E g :=
    (sub_pos.mpr hgap).trans_le (residual_bound E hf hout hin (hw d) p hp)
  have hex : ∃ i j, E i j ∧ 0 < g i j := by
    by_contra! h
    have hh : mass E g ≤ 0 := by
      unfold mass
      refine Finset.sum_nonpos (fun i _ => Finset.sum_nonpos (fun j _ => ?_))
      by_cases he : E i j
      · simpa only [if_pos he] using h i j he
      · simp [he]
    exact (not_lt_of_ge hh) hpos
  obtain ⟨i, k, he, hg⟩ := hex
  have hfpos : 0 < f i k := by
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (le_max_right _ _))) hg
  have hcredit : 0 < w d - min (w d) (p i) - (p k - min (w d) (p k)) := by
    by_contra! hn
    simp [g, max_eq_right hn] at hg
  have htail : p i < w d := by
    by_contra! hn
    rw [min_eq_left hn] at hcredit
    linarith [min_le_right (w d) (p k)]
  have hhead : p k < 2 * w d := by
    have ht : 0 ≤ min (w d) (p i) := le_min (hw d) (hp i)
    linarith [min_le_left (w d) (p k)]
  refine ⟨i, k, he, hfpos, ?_, hhead, ?_⟩
  · by_contra hn
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    exact (not_lt_of_ge ((hmin j).trans
      (Finset.single_le_sum (f := w) (fun v _ => hw v) hj))) htail
  · have hsum : ((K k).card : ℚ) * w d ≤ p k := by
      have hh := Finset.sum_le_sum (s := K k) (fun j _ => hmin j)
      simpa [p, Finset.sum_const, nsmul_eq_mul] using hh
    by_contra! hn
    have htwo : 2 ≤ (K k).card := by omega
    have htwo' : (2 : ℚ) ≤ ((K k).card : ℚ) := by exact_mod_cast htwo
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right htwo' (hw d)).trans hsum)) hhead

end DeletionPartner
```
