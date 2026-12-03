REPORT:

**The proposed fork construction is not a counterexample.** At every depth, including on the union of all vertex sets, there is a single consistent map \(F\) into \(\mathbb R^2\) satisfying
\[
\tfrac13\|x-y\|_2\ \le\ \|F(x)-F(y)\|_2\ \le\ 3\|x-y\|_2 .
\]
Thus \(k=2,\ a=1/3,\ D=9\) work independently of depth. The depth-two obstruction at \(D=101/100\) is genuine, but it does not persist for arbitrary distortion. I did not prove `answer_P` or `answer_notP`.

**Why the planar map works.** Use the original horizontal coordinate as the parameter on every edge. If a parent edge has parameter interval \(I=[b,b+4h]\), its four child intervals have length \(h\), exactly the prescribed fork displacement. In the source construction the displacement is perpendicular to the parent in a fresh coordinate. In the plane, instead use a unit normal to the *image of this parent edge*, taking opposite signs for its two branches. Keep both old endpoints fixed and interpolate affinely on each child edge.

The planar and source speeds agree on every corresponding edge. Indeed, they start at speed \(1\); if the common parent speed is \(v\), a child has speed \(v\) on an outer quarter and \(\sqrt{v^2+1}\) on a middle quarter, by perpendicularity. In particular \(v\ge1\). The issue is not individual edge lengths but distances between points on *different* edges. The following tail estimate controls those distances.

Write \(m_I(t)\) for the distance from the horizontal parameter \(t\) to the nearer endpoint of \(I\). On quarter \(q=0,1,2,3\), write \(s=t-(b+qh)\). The magnitude \(A\) of the displacement from the parent interpolant at \(t\) is respectively \(0,s,h-s,0\). For the selected child interval \(J\),
\[
2A+m_J(t)\le m_I(t).
\]
On an outer quarter this follows from \(J\subset I\). On quarter \(1\), it says \(2s+\min(s,h-s)\le h+s\); quarter \(2\) is its reflection. Telescoping along any descendant path shows that **after selecting \(J\), the total remaining displacement at \(t\) is at most \(m_J(t)/2\)**. This holds in both realizations by the triangle inequality, regardless of the later normal directions.

Take two points at a common finite depth, with horizontal parameters \(t,t'\). If their paths select the same edges all the way, their distance agrees by equality of speeds. Otherwise consider their first distinct child edges, of a common parent of speed \(v\). Let \(z,z'\) be their signed displacements at this step. Immediately after the step their interpolants have the same distance \(L\) in both realizations:
\[
L^2=v^2(t-t')^2+(z-z')^2 .
\]
There are only two ways the children can differ.

- **Different quarters:** order their intervals \(J,J'\) from left to right. Then \(m_J(t)+m_{J'}(t')\le t'-t\le L\), by using the right endpoint of \(J\) and left endpoint of \(J'\).
- **Same quarter, opposite branches:** this is a middle quarter. Its margin is at most its fork amplitude at each point, since \(\min(s,h-s)\) is at most both \(s\) and \(h-s\). Hence \(m_J(t)+m_J(t')\le |z|+|z'|=|z-z'|\le L\).

In either case the two tails together move the interpolants by at most \(L/2\). The final source and planar distances therefore both belong to \([L/2,3L/2]\), which gives the claimed factor-three inequalities, including when \(L=0\). Refinement preserves old vertices, so the maps agree across depths. The inequalities also show that different edge descriptions of the same source point give the same image. By continuity they persist on the closure of the union.

This also gives a **uniform doubling bound**, without extrapolating from small depths. An \(r/2\)-separated family in a source \(r\)-ball maps to an \(r/6\)-separated family in a planar \(3r\)-ball. Disjoint open disks of radius \(r/12\) around its images fit in a disk of radius \(37r/12\), so there are at most \(37^2\) points. A maximal such family therefore exists and its open source \(r/2\)-balls cover.

**Exact finite checks.** The computed optimal doubling constants were **4** at depth one (6 vertices) and **7** at depth two (30 vertices). The computation used integer coordinates in units of \(1/16\). For each center and each squared-distance threshold \(T\) in its row, it covered the mask \(d^2\le T\) using masks \(4d^2\le T\), allowing every vertex as a center. These masks give the hardest radius for that outer ball: take \(r^2\) immediately above \(T\), before the next change to either mask. The minimum cover size was computed by picking an uncovered vertex, minimizing over all masks containing it, and recurring on the remaining vertices.

For the four indicated depth-two vertices the integer squared-distance matrix was
\[
\begin{pmatrix}
0&32&32&9\\32&0&64&9\\32&64&0&41\\9&9&41&0
\end{pmatrix}.
\]
Translate the first image point to zero and normalize the lower distance scale to one in these units. Write \(a,b,c\) for the three Gram diagonal entries and \(u,v,w\) for entries \(12,13,23\). At \(D=101/100\) the six squared-distance constraints imply \(|u|,|w|<1,\ |v|<33/2\), and \(\det G\ge623/4>0\). Three planar vectors have Gram determinant zero. This excludes **every** planar map at that distortion, not only projections.

**Checked Lean text.** The Gram certificate and the scalar and metric lemmas for the planar comparison compiled cleanly. The recursive construction of the planar map above is a mathematical argument, not a compiled Lean embedding theorem.

```lean
theorem fork_gram_certificate (a b c u v w : ℝ)
    (ha : 32 ≤ a) (ha' : a ≤ (101 / 100 : ℝ)^2 * 32)
    (hb : 32 ≤ b) (hb' : b ≤ (101 / 100 : ℝ)^2 * 32)
    (hc : 9 ≤ c) (hc' : c ≤ (101 / 100 : ℝ)^2 * 9)
    (hu : 64 ≤ a + b - 2*u) (hu' : a + b - 2*u ≤ (101 / 100 : ℝ)^2 * 64)
    (hv : 9 ≤ a + c - 2*v) (hv' : a + c - 2*v ≤ (101 / 100 : ℝ)^2 * 9)
    (hw : 41 ≤ b + c - 2*w) (hw' : b + c - 2*w ≤ (101 / 100 : ℝ)^2 * 41) :
    |u| < 1 ∧ |w| < 1 ∧ |v| < 33/2 ∧
      623/4 ≤ a*b*c + 2*u*v*w - a*w^2 - b*v^2 - c*u^2 := by
  have U : |u| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have V : |v| < 33/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have W : |w| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨U, W, V, ?_⟩
  have term {x q s t : ℝ} (hx : x ≤ s) (hs : 0 ≤ s) (hq : |q| ≤ t) :
      x*q^2 ≤ s*t^2 := by
    apply mul_le_mul hx _ (sq_nonneg q) hs
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) hq 2
  have A := term (show a ≤ 33 by linarith) (by norm_num) W.le
  have B := term (show b ≤ 33 by linarith) (by norm_num) V.le
  have C := term (show c ≤ 10 by linarith) (by norm_num) U.le
  have M : |u*v*w| ≤ 1*(33/2)*1 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul U.le V.le (abs_nonneg v) (by norm_num))
      W.le (abs_nonneg w) (by norm_num)
  have L : (32:ℝ)*32*9 ≤ a*b*c :=
    mul_le_mul (mul_le_mul ha hb (by norm_num) (by linarith)) hc
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  nlinarith only [A, B, C, M, L, neg_abs_le (u*v*w)]

def forkAmp (q : Fin 4) (h s : ℝ) : ℝ :=
  if q.val = 1 then s else if q.val = 2 then h - s else 0

theorem fork_margin_contract (q : Fin 4) (h s : ℝ) (hs : 0 ≤ s) (ht : s ≤ h) :
    2 * forkAmp q h s + min s (h - s) ≤
      min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
  have aux (m : ℝ) (L : m ≤ s) (R : m ≤ h - s) :
      2 * forkAmp q h s + m ≤
        min ((q.val : ℝ) * h + s) ((4 - (q.val : ℝ)) * h - s) := by
    apply le_min <;> fin_cases q <;> norm_num [forkAmp] <;> linarith only [L, R, hs, ht]
  exact aux _ (min_le_left ..) (min_le_right ..)

theorem fork_tail_telescope (A m : ℕ → ℝ) (n : ℕ)
    (step : ∀ i < n, 2 * A i + m (i+1) ≤ m i) :
    2 * (∑ i ∈ Finset.range n, A i) + m n ≤ m 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have last := step n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ]
    linarith

theorem fork_separate_quarters (i j : Fin 4) (h s t : ℝ) (hh : 0 ≤ h)
    (hij : i.val < j.val) :
    min s (h-s) + min t (h-t) ≤
      ((j.val : ℝ)*h+t) - ((i.val : ℝ)*h+s) := by
  have hidx : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  have gap := mul_le_mul_of_nonneg_right hidx hh
  linarith [min_le_right s (h-s), min_le_left t (h-t)]

theorem fork_separate_signs (q : Fin 4) (h s t : ℝ)
    (hq : q.val = 1 ∨ q.val = 2) :
    min s (h-s) + min t (h-t) ≤ forkAmp q h s + forkAmp q h t := by
  rcases hq with hi | hi
  · simpa [forkAmp, hi] using add_le_add (min_le_left s (h-s)) (min_le_left t (h-t))
  · simpa [forkAmp, hi] using add_le_add (min_le_right s (h-s)) (min_le_right t (h-t))

theorem fork_fold_pythagoras (u v r t z : ℝ) (hu : u^2 + v^2 = 1) :
    (r*t*u-z*v)^2 + (r*t*v+z*u)^2 = (r*t)^2+z^2 := by
  linear_combination ((r*t)^2+z^2) * hu

theorem fork_perturb_half {X : Type*} [PseudoMetricSpace X] (x y p q : X)
    (ht : dist x p + dist y q ≤ dist p q / 2) :
    dist p q / 2 ≤ dist x y ∧ dist x y ≤ 3 * dist p q / 2 := by
  have a := dist_triangle p x q
  have b := dist_triangle x y q
  have c := dist_triangle x p y
  have d := dist_triangle p q y
  rw [dist_comm p x] at a
  rw [dist_comm q y] at d
  constructor <;> linarith

theorem fork_fold_comparison {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x₁ x₂ p₁ p₂ : X) (y₁ y₂ q₁ q₂ : Y)
    (heq : dist p₁ p₂ = dist q₁ q₂)
    (hx : dist x₁ p₁ + dist x₂ p₂ ≤ dist p₁ p₂ / 2)
    (hy : dist y₁ q₁ + dist y₂ q₂ ≤ dist q₁ q₂ / 2) :
    dist x₁ x₂ / 3 ≤ dist y₁ y₂ ∧ dist y₁ y₂ ≤ 3 * dist x₁ x₂ := by
  obtain ⟨L, U⟩ := fork_perturb_half _ _ _ _ hx
  obtain ⟨L', U'⟩ := fork_perturb_half _ _ _ _ hy
  constructor <;> linarith
```
