REPORT:

Neither `answer_P` nor `answer_notP` is proved. The line does settle a larger subclass than the one-doubleton pilot: **every oriented three-layer translation graph over \(\mathbb Z/p\mathbb Z\), with no internal arcs and arbitrary offset sets, satisfies the weighted conjecture, as does every nonuniform blow-up of such a graph.** This extension is a paper proof below. The one-doubleton blow-up theorem and the rational three-row determinant criterion separately compiled in Lean without `sorry`; their source is included at the end.

**From columns to arbitrary blow-ups.** Write \(A_{ij}\) for the offsets from layer \(i\) to layer \(j\), with \(A_{ii}=\varnothing\), and \(a_{ij}=|A_{ij}|\). Define
\[
Q_{ij}=2a_{ij}-\left|A_{ij}\cup\bigcup_k(A_{ik}+A_{kj})\right|,
\qquad D_i=-Q_{ii}.
\]
Asymmetry gives \(0\notin A_{ij}+A_{ji}\), so the return offsets counted by \(D_i\) are genuine exact seconds. For arbitrary positive vertex weights \(\omega_{j,t}\), put \(x_j=\sum_t\omega_{j,t}\). The sum of the weighted first-minus-second gaps over the vertices of layer \(i\) is exactly \((Qx)_i\): for every offset \(s\) into layer \(j\), summing \(\omega_{j,t+s}\) over \(t\) gives \(x_j\). Hence it suffices to rule out \(x>0,\ Qx>0\). This handles nonuniform blow-ups by taking the vertex weights to be the fibre sizes; the library's `secondNeighbors_pullback` ensures that this counts exact seconds.

**All six offset sets nonempty.** The key inequality suggested by turn 7 is true for every prime:
\[
  \boxed{\quad \sum_{j\ne i}\max(0,Q_{ij}+Q_{ji})\ \le\ 2D_i.\quad} \tag{1}
\]
To prove it, put \(s_{ij}=a_{ij}+a_{ji}\). Asymmetry gives \(s_{ij}\le p\), since \(A_{ij}\) and \(-A_{ji}\) are disjoint. Cauchy–Davenport then gives
\[
 D_i\ \ge\ |A_{ij}+A_{ji}|\ \ge\ s_{ij}-1.
\]
In particular \(D_i\ge1\). For distinct \(i,j,k\), write \(L_{ij}=|(A_{ik}+A_{kj})\setminus A_{ij}|\), so \(Q_{ij}=a_{ij}-L_{ij}\).

There must be **both an outgoing loss and an incoming loss** at \(i\). Indeed, \(L_{ij}=L_{ik}=0\) would give
\[
 A_{ij}+A_{jk}\subseteq A_{ik},\qquad A_{ik}+A_{kj}\subseteq A_{ij}.
\]
Pick \(b\in A_{jk}\), \(c\in A_{kj}\). Then \(b+c\ne0\) and \(A_{ij}+b+c\subseteq A_{ij}\). This is impossible: iteration by the nonzero shift visits the whole prime cyclic group, whereas \(A_{ij}\) is nonempty and proper. Applying the same argument to the reversed graph gives \(L_{ji}+L_{ki}\ge1\) as well. Thus the four losses incident with \(i\) sum to at least two.

If both symmetric entries \(Q_{ij}+Q_{ji}\) and \(Q_{ik}+Q_{ki}\) are nonnegative, their sum is therefore at most \(s_{ij}+s_{ik}-2\le2D_i\). If at most one is positive, it is at most \(s_{ij}\) or \(s_{ik}\), hence at most \(D_i+1\le2D_i\). This proves (1).

Now set \(h_{ij}=\max(0,Q_{ij}+Q_{ji})\). For \(x\ge0\), using \(2x_ix_j\le x_i^2+x_j^2\) gives
\[
 2x^\mathsf TQx
 \le -2\sum_iD_ix_i^2+\sum_{i<j}h_{ij}(x_i^2+x_j^2)
 =\sum_i x_i^2\left(-2D_i+\sum_{j\ne i}h_{ij}\right)\le0.
\]
In particular \(x>0,\ Qx>0\) is impossible. The all-ones column dual itself need not work; (1) is what removes that restriction.

**Missing offset sets.** These cases do not require primeness. Form the three-vertex support digraph with arc \(i\to j\) when \(a_{ij}>0\). Suppose \(x>0,\ Qx>0\).

1. If the support is not strongly connected, take a sink strongly connected component. A singleton has zero row. For a two-layer component \(i,j\), both offset sets are nonempty and \(D_i\ge a_{ij}\), \(D_j\ge a_{ji}\), because a sumset with a nonempty set contains a translate of either summand. No first or second step leaves the component. Row \(i\) therefore forces \(x_j>x_i\), and row \(j\) forces the reverse.
2. If the support is strong with no reciprocal pair, it is a directed triangle. On consecutive arcs \(i\to j\to k\), \(Q_{ik}=-|A_{ij}+A_{jk}|\le-a_{ij}\). Thus row \(i\) forces \(x_j>x_k\), impossible around the triangle.
3. With exactly one reciprocal pair, relabel the strong support as \(0\leftrightarrow1,\ 1\to2,\ 2\to0\). Since \(Q_{21}\le-a_{20}\), row 2 forces \(x_0>x_1\). But \(D_0\ge a_{01}\) and layer 0 sends only to 1, so row 0 cannot be positive.
4. With exactly two reciprocal pairs, relabel them \(0\leftrightarrow1,\ 0\leftrightarrow2\), with \(2\to1\) absent. Then \(D_2\ge a_{20}\) and \(Q_{21}=-|A_{20}+A_{01}|\le-a_{20}\). Row 2 forces \(x_0>x_1+x_2\). Since \(D_0\ge\max(a_{01},a_{02})\), row 0 is strictly negative.

This completes the weighted three-layer result, including empty offset sets.

**Determinant test.** For three nonzero nonnegative deletion duals forming the rows of \(Y\), write \(R=YQ\). If no residual row certifies by itself, the diagonal entries are positive and the off-diagonal entries are nonpositive. Write
\[
 R=\begin{pmatrix}p&-a&-b\\-c&q&-d\\-e&-f&r\end{pmatrix},\qquad
 \Delta=pqr-acr-beq-dfp-ade-bcf.
\]
The compiled `glue_iff` proves that a nonzero nonnegative rational row mixture exists **iff \(\Delta\le0\)**. In particular it handles equality. If \(qr>df\), the explicit mixture is \((qr-df,ar+bf,ad+bq)\), whose residual is \((\Delta,0,0)\). Otherwise \((0,r,d)\) works. Dividing by \(pqr\) gives the requested \(\det(I-T)\): one minus the three reciprocal-pair products and the two triangle products.

If \(\Delta>0\), all three principal two-by-two minors are positive by the displayed expansion of \(\Delta\), and the other adjugate entries are sums of nonnegative products. Thus \(R^{-1}\ge0\), \(Q^{-1}=R^{-1}Y\ge0\), and \(x=Q^{-1}\mathbf1>0\), since an invertible matrix has no zero row. This gives \(Qx=\mathbf1\). Consequently the paper proof above also forces **\(\Delta\le0\) for every such choice of lifts** on the entire independent prime three-layer family, not just for the tested choices.

**Exact computation.** Among 88,209 gauge-fixed assignments at \(p=3\) allowing internal arcs, 47,443 failed the all-ones column test. Of these, 456 failed every individual deletion dual; none produced a positive determinant with the selected lifts. At \(p=5\), among 632,043 gauge-fixed assignments without internal arcs, 115,263 failed the column test but every one of those admitted an individual deletion dual. These counts are assignments, not isomorphism classes.

One concrete \(p=3\) example, with internal arcs allowed, had
\[
 Q=\begin{pmatrix}0&-3&1\\1&-2&0\\-2&1&0\end{pmatrix},\qquad
 Y=\begin{pmatrix}0&1&0\\0&0&1\\1&0&0\end{pmatrix},\qquad
 R=\begin{pmatrix}1&-2&0\\-2&1&0\\0&-3&1\end{pmatrix}.
\]
The offsets are \(A_{02}=\{0,1\}, A_{10}=A_{12}=\{0\}, A_{21}=\{1,2\}, A_{22}=\{1\}\), all others empty. The column test fails and none of the three **chosen** rows works alone. Here \(\Delta=-3\), and \((1,2,0)R=(-3,0,0)\), giving the layer dual \((0,1,2)\). A reciprocal pair already suffices for this example. The searches did not establish a graph example where all five individual cycle products fail but their sum succeeds.

**Limit.** The determinant is an exact decision test for a given three-row residual, not a general reason for its sign. The proof of (1) uses the absence of internal arcs to identify the return sums as pure diagonal penalties. It does not establish that sign with internal arcs, or reduce arbitrary oriented graphs to three-layer templates. The line is productive for structured families, but it does not decide \(P\).

**Compiled Lean source — one-doubleton family.** The coordinates below specify *predecessor* offsets. The result holds over every finite additive group, not only prime cyclic groups.

```lean
namespace ThreeLayerPilot

open _root_.Problem.Problem

private theorem secSpec {V : Type} [Fintype V] (r : V → V → Prop) (u z : V) :
    z ∈ secondNeighbors r u ↔ z ≠ u ∧ ¬ r u z ∧ ∃ v, r u v ∧ r v z := by
  classical
  simp [secondNeighbors]

private theorem columnEq {V : Type} [Fintype V] (r : V → V → Prop) (z : V)
    (s t : Finset V) (hs : ∀ u, z ∈ firstNeighbors r u ↔ u ∈ s)
    (ht : ∀ u, z ∈ secondNeighbors r u ↔ u ∈ t) :
    (∑ u, signedNeighbor r u z) = (s.card : ℤ) - t.card := by
  classical
  have h (u : V) : signedNeighbor r u z =
      (if u ∈ s then (1 : ℤ) else 0) - (if u ∈ t then 1 else 0) := by
    simp only [signedNeighbor, hs u, ht u]
  have filt (f : Finset V) : Finset.univ.filter (fun u => u ∈ f) = f := by
    ext u
    simp
  simp_rw [h]
  simp only [Finset.sum_sub_distrib, ← Finset.sum_filter, filt,
    Finset.sum_const, nsmul_eq_mul, mul_one]

inductive Layer where
  | A | B | C
  deriving DecidableEq

open Layer

instance : Fintype Layer where
  elems := {A, B, C}
  complete l := by cases l <;> simp

structure Diagram (X : Type) where
  a : X → X
  b : X → X
  c : X → X
  d : X → X
  e : X → X
  f : X → X
  g : X → X

variable {X : Type} [DecidableEq X]

def Diagram.pred (D : Diagram X) : Layer × X → Finset (Layer × X)
  | (A, t) => {(B, D.d t), (C, D.f t)}
  | (B, t) => {(A, D.a t), (A, D.b t), (C, D.g t)}
  | (C, t) => {(A, D.c t), (B, D.e t)}

def Diagram.edge (D : Diagram X) (u v : Layer × X) : Prop := u ∈ D.pred v

def Diagram.remote (D : Diagram X) (z : Layer × X) : Finset (Layer × X) :=
  (D.pred z).biUnion D.pred \ D.pred z

private theorem pick {x y : X} (h : x ≠ y) (z : X) :
    ∃ q, (q = x ∨ q = y) ∧ q ≠ z := by
  by_cases hx : x = z
  · exact ⟨y, Or.inr rfl, fun hy => h (hx.trans hy.symm)⟩
  · exact ⟨x, Or.inl rfl, hx⟩

theorem Diagram.column_counts (D : Diagram X) (hab : ∀ t, D.a t ≠ D.b t)
    (hd : Function.Injective D.d) (hf : Function.Injective D.f) (z : Layer × X) :
    (D.pred z).card ≤ (D.remote z).card := by
  have step {u v w : Layer × X} (hu : u ∈ D.pred v) (hv : v ∈ D.pred w)
      (hn : u ∉ D.pred w) : u ∈ D.remote w :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hv, hu⟩, hn⟩
  obtain ⟨l,t⟩ := z
  cases l with
  | A =>
    let s : Finset (Layer × X) := {(A, D.a (D.d t)), (A, D.b (D.d t))}
    have hs : s ⊆ D.remote (A,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;>
        apply step (v := (B, D.d t)) <;> simp [Diagram.pred]
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem, hab] using
      Finset.card_le_card hs
  | B =>
    obtain ⟨q,hq,hqg⟩ := pick (hf.ne (hab t)) (D.g t)
    have hq' : (C,q) ∈ D.remote (B,t) := by
      rcases hq with rfl | rfl
      · apply step (v := (A, D.a t)) <;> simp [Diagram.pred, hqg]
      · apply step (v := (A, D.b t)) <;> simp [Diagram.pred, hqg]
    let s : Finset (Layer × X) :=
      {(B, D.d (D.a t)), (B, D.d (D.b t)), (C,q)}
    have hs : s ⊆ D.remote (B,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · apply step (v := (A, D.a t)) <;> simp [Diagram.pred]
      · apply step (v := (A, D.b t)) <;> simp [Diagram.pred]
      · exact hq'
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem, hab, hd.ne (hab t)] using
      Finset.card_le_card hs
  | C =>
    obtain ⟨q,hq,hqc⟩ := pick (hab (D.e t)) (D.c t)
    have hq' : (A,q) ∈ D.remote (C,t) := by
      rcases hq with rfl | rfl <;>
        apply step (v := (B, D.e t)) <;> simp [Diagram.pred, hqc]
    let s : Finset (Layer × X) := {(C, D.f (D.c t)), (A,q)}
    have hs : s ⊆ D.remote (C,t) := by
      intro u hu
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · apply step (v := (A, D.c t)) <;> simp [Diagram.pred]
      · exact hq'
    simpa [Diagram.pred, s, Finset.card_insert_of_notMem] using Finset.card_le_card hs

theorem Diagram.column_dual [Fintype X] (D : Diagram X) (ho : IsOriented D.edge)
    (hab : ∀ t, D.a t ≠ D.b t) (hd : Function.Injective D.d)
    (hf : Function.Injective D.f) (z : Layer × X) :
    (∑ u, signedNeighbor D.edge u z) ≤ 0 := by
  apply le_of_eq_of_le (columnEq D.edge z (D.pred z) (D.remote z) ?_ ?_)
  · exact sub_nonpos.mpr (by exact_mod_cast D.column_counts hab hd hf z)
  · intro u
    simp [firstNeighbors, Diagram.edge]
  · intro u
    refine (secSpec D.edge u z).trans ?_
    constructor
    · rintro ⟨_, hn, v, huv, hvz⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, hvz, huv⟩, hn⟩
    · intro hu
      obtain ⟨hpath, hn⟩ := Finset.mem_sdiff.mp
        (show u ∈ (D.pred z).biUnion D.pred \ D.pred z from hu)
      obtain ⟨v, hvz, huv⟩ := Finset.mem_biUnion.mp hpath
      refine ⟨?_, hn, v, huv, hvz⟩
      intro he
      exact ho.asymmetric (show D.edge u v from huv)
        (show v ∈ D.pred u from he ▸ hvz)

def translations [AddGroup X] (a b c d e f g : X) : Diagram X :=
  ⟨(· + a), (· + b), (· + c), (· + d), (· + e), (· + f), (· + g)⟩

theorem translation_blowups [AddGroup X] [Fintype X]
    (a b c d e f g : X) (hab : a ≠ b)
    (ho : IsOriented (translations a b c d e f g).edge)
    {W : Type} [Fintype W] (p : W → Layer × X) (hp : Function.Surjective p) :
    ∃ w, (firstNeighbors (fun u v => (translations a b c d e f g).edge (p u) (p v)) w).card ≤
         (secondNeighbors (fun u v => (translations a b c d e f g).edge (p u) (p v)) w).card := by
  let D := translations a b c d e f g
  apply good_of_blowup_dual ho hp (fun _ => 1) (fun _ => by decide)
    ⟨(A, a), by decide⟩
  intro z
  simpa only [one_mul] using
    D.column_dual ho (fun t h => hab (add_left_cancel h))
      (fun _ _ h => add_right_cancel h) (fun _ _ h => add_right_cancel h) z

end ThreeLayerPilot
```

**Compiled Lean source — determinant alternative.**

```lean
namespace ThreeResiduals

def delta (p q r a b c d e f : ℚ) : ℚ :=
  p*q*r - a*c*r - b*e*q - d*f*p - a*d*e - b*c*f

theorem det_formula (p q r a b c d e f : ℚ) :
    Matrix.det (!![p, -a, -b; -c, q, -d; -e, -f, r] : Matrix (Fin 3) (Fin 3) ℚ) =
      delta p q r a b c d e f := by
  rw [Matrix.det_fin_three]
  simp [delta] <;> ring

theorem positive_test (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hdet : 0 < delta p q r a b c d e f) :
    ∃ u v w : ℚ, 0 < u ∧ 0 < v ∧ 0 < w ∧
      p*u-a*v-b*w = delta p q r a b c d e f ∧
      q*v-c*u-d*w = delta p q r a b c d e f ∧
      r*w-e*u-f*v = delta p q r a b c d e f := by
  have force (k m s : ℚ) (hk : 0 ≤ k) (hs : 0 ≤ s)
      (h : delta p q r a b c d e f = k*m-s) : 0 < m := by
    by_contra! hn
    linarith only [hdet, h, hs, mul_nonpos_of_nonneg_of_nonpos hk hn]
  have h₀ : 0 < q*r-d*f :=
    force p _ (a*c*r+b*e*q+a*d*e+b*c*f) hp.le (by positivity)
      (by unfold delta; ring)
  have h₁ : 0 < p*r-b*e :=
    force q _ (a*c*r+d*f*p+a*d*e+b*c*f) hq.le (by positivity)
      (by unfold delta; ring)
  have h₂ : 0 < p*q-a*c :=
    force r _ (b*e*q+d*f*p+a*d*e+b*c*f) hr.le (by positivity)
      (by unfold delta; ring)
  refine ⟨(q*r-d*f)+(a*r+b*f)+(a*d+b*q),
    (p*r-b*e)+(c*r+d*e)+(p*d+b*c),
    (p*q-a*c)+(c*f+q*e)+(p*f+a*e), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₀ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₁ (by positivity)) (by positivity)
  · exact add_pos_of_pos_of_nonneg
      (add_pos_of_pos_of_nonneg h₂ (by positivity)) (by positivity)
  all_goals unfold delta; ring

theorem glue_iff (p q r a b c d e f : ℚ)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) :
    (∃ x y z : ℚ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 < x+y+z ∧
      p*x-c*y-e*z ≤ 0 ∧ q*y-a*x-f*z ≤ 0 ∧ r*z-b*x-d*y ≤ 0) ↔
      delta p q r a b c d e f ≤ 0 := by
  constructor
  · rintro ⟨x,y,z,hx,hy,hz,hs,h₀,h₁,h₂⟩
    by_contra! hdet
    obtain ⟨u,v,w,hu,hv,hw,eu,ev,ew⟩ :=
      positive_test p q r a b c d e f hp hq hr ha hb hc hd he hf hdet
    have H : (x+y+z) * delta p q r a b c d e f ≤ 0 := calc
      _ = x*(p*u-a*v-b*w) + y*(q*v-c*u-d*w) + z*(r*w-e*u-f*v) := by
        rw [eu, ev, ew]; ring
      _ = (p*x-c*y-e*z)*u + (q*y-a*x-f*z)*v + (r*z-b*x-d*y)*w := by ring
      _ ≤ 0 := add_nonpos (add_nonpos (mul_nonpos_of_nonpos_of_nonneg h₀ hu.le)
        (mul_nonpos_of_nonpos_of_nonneg h₁ hv.le))
        (mul_nonpos_of_nonpos_of_nonneg h₂ hw.le)
    exact (not_lt_of_ge H) (mul_pos hs hdet)
  · intro hdet
    by_cases hm : 0 < q*r-d*f
    · have h₁ : 0 ≤ a*r+b*f := by positivity
      have h₂ : 0 ≤ a*d+b*q := by positivity
      refine ⟨q*r-d*f, a*r+b*f, a*d+b*q, hm.le, h₁, h₂,
        by linarith only [hm,h₁,h₂], ?_, ?_, ?_⟩
      · calc
          _ = delta p q r a b c d e f := by unfold delta; ring
          _ ≤ 0 := hdet
      · apply le_of_eq; ring
      · apply le_of_eq; ring
    · refine ⟨0,r,d,le_rfl,hr.le,hd,by linarith,?_,?_,?_⟩
      · nlinarith only [mul_nonneg hc hr.le, mul_nonneg he hd]
      · linarith only [not_lt.mp hm, mul_comm d f]
      · apply le_of_eq; ring

end ThreeResiduals
```
