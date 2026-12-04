REPORT:

Neither `answer_P` nor `answer_notP` is proved. **The \((9,3)\) pilot succeeds:** there is a rational quartic SOS certificate for the stronger inequality \(L^2\le 18/7<3\), where \(L\) is the singleton sum of an antipodal cubic. The pooled certificate and the polynomial identities that turn it into an SOS compiled in Lean. The connection to Fourier coefficients by permutation averaging is given below mathematically, not as a Lean theorem.

**The quadratic obstruction.** Put \(z=(\sum_i x_i)/9\) and
\[
V(x)=\left(3z-4z^3,\ \left((x_i-z)(4z^2-1)/3\right)_{i=1}^9\right).
\]
Its components have only levels 1 and 3. Since \(\sum_i(x_i-z)^2=9(1-z^2)\),
\[
\|V(x)\|^2=(3z-4z^3)^2+(1-z^2)(4z^2-1)^2=1.
\]
Thus the Gram matrix of its vector-valued Fourier coefficients is PSD and satisfies every quadratic convolution equality: the convolution at \(T\) is the \(T\)-coefficient of \(\|V\|^2\). The first component has singleton sum \(143/81\), using \(\mathbb E(\sum_i x_i)^2=9\) and \(\mathbb E(\sum_i x_i)^4=225\). The other components have equal singleton sums by symmetry and sum to zero pointwise. The quadratic objective is therefore \(20449/6561>3\).

**The quartic certificate.** Let \(a_S\) be arbitrary scalar coefficients on levels 1 and 3, and write \(y_x=\sum_S a_S\chi_S(x)\), encoding \(x\) by its mask of negative coordinates. Pool products, not coefficients:
\[
K(x,y)=\frac1{9!}\sum_{\pi\in S_9}y_{\pi x}y_{\pi y},\qquad
Q(x,y,z)=1+K(x,y)+K(x,z)+K(y,z).
\]
The following is an identity for arbitrary \(a_S\):
\[
\begin{aligned}
10080-3920L^2={}&1008Q(0,3,255)+13248Q(0,3,510)\\
 &+3780Q(1,7,127)+1512Q(1,15,497)\\
 &+4365(K(0,0)-1)+4347(K(1,1)-1)+756(K(7,7)-1).
\end{aligned}
\]
To see how it was checked, \(m_c=\mathbb E_\pi[a_{\pi S}a_{\pi T}]\) depends only on \(c=(\min(|S|,|T|),\max(|S|,|T|),|S\cap T|)\). There are eight such classes in lexicographic order. The coefficient of \(m_c\) in \(K(x,y)\) is the sum of \(\chi_S(x)\chi_T(y)\) over **ordered** pairs in class \(c\); \(L^2=72m_0+9m_1\). Lean checked the integer identity separately in all eight classes.

To obtain the SOS, write \(q=1+uv+uw+vw\). The polynomial identity
\[
q^2-4q=(u^2-1)(v+w)^2+(v^2-1)(w^2+2uw+1)+(w^2-1)(2uv+2)
\]
replaces each \(Q\) by an average of \(q^2/4\) modulo the constraints. Indeed,
\[
y_x^2-1=\sum_T\chi_T(x)g_T
\]
by expanding the square and collecting pairs with \(S\triangle S'=T\). The three diagonal residuals are averages of these same equalities. Consequently the squares have degree at most two before squaring, and every equality multiplier has degree at most two. Dividing by 3920 certifies \(18/7-L^2\); adding \(3/7\) certifies the requested \(3-L^2\). All weights are rational, and positive rational weights can be written as sums of rational squares. On the quadratic witness above, \(Q(0,3,12)=-620/59049\), so that witness has no fourth-moment extension.

The value \(18/7\) is **exactly the optimum of the diagonal-plus-triangle LP**, not a claimed optimum of the full quartic SDP. A matching pooled LP point, in the eight-class order above, is
\[
m=(1743,2184,-105,-270,0,28,7,438)/56448.
\]
The finite feasibility check uses five diagonal rows and 905 distinct triangle rows. The latter are obtained by enumerating the multisets of nine coordinate patterns in \(\{0,1\}^3\). The diagonal rows give 1, all triangle slacks are nonnegative, and \(72m_0+9m_1=18/7\).

**Where the extension fails.** The same triangle method gave exact upper bounds \(9819/3764\) at \((11,3)\), \(3957/1504\) at \((12,3)\), and \(289/64\) at \((11,5)\). But at degree five there are rational points satisfying **all triangles, all diagonals, and PSD of the entire coefficient second-moment matrix** with objective above five:

| \(n\) | Distinct triangle rows checked | Exact feasible objective |
|---:|---:|---:|
| 13 | 5543 | \(2528806517309/500000000000\) |
| 15 | 11607 | \(318768079977/62500000000\) |
| 17 | 22440 | \(1341677215787/250000000000\) |

For reproducibility, the smallest witness has denominator \(104000000000000\) and the following numerators in lexicographic \((a,b,t)\) order, \(a\le b\) in \(\{1,3,5\}\), \(0\le t\le a\):
```text
3094930668544, 3321736254416, -232734576438, -236738731944,
31946528120, 37872223584, 17733677776-100000000, 17719431912,
17456499632, 26408876208, -2618274425, -2584999248,
-2438026552, -3827541016, 0, 837847816, -459957264,
1836267680, -2482932816, 41386550192
```
Here the seventh numerator is \(17633677776\). For each pair of masks \(x,y\), the orbit rows were computed by extracting \(U^{a-t}V^{b-t}W^t\) from
\[
\prod_i(1+x_iU+y_iV+x_iy_iW)
\]
with \(x_i,y_i\) the corresponding signs, adding the swapped exponent term when \(a\ne b\). Enumerating the eight coordinate-pattern counts for triples then checks the inequalities by integer arithmetic.

For the PSD check, write \(M_{ST}=m_{a,b,|S\cap T|}\) with the two levels sorted. Let \(U_{k,a}(S,I)=1[I\subseteq S]\) lift functions on \(k\)-sets to \(a\)-sets. Call \(h\) harmonic if its sum over the \(k\)-sets containing each \((k-1)\)-set is zero; the same holds for smaller sets by double counting. These harmonic lifts span every layer: level \(a\) is the sum of \(\ker U_{a-1,a}^{\mathsf T}\) and \(\operatorname{im}U_{a-1,a}\), and \(U_{a-1,a}U_{k,a-1}=(a-k)U_{k,a}\). The entries of \(U_{k,a}^{\mathsf T}M_{ab}U_{\ell,b}\) depend only on intersection size. Expanding in \(\binom{|I\cap J|}{r}\), the term indexed by \(r\) vanishes between harmonic inputs if \(r<k\) or \(r<\ell\), by summing over common \(r\)-sets. Hence different harmonic degrees do not couple, and at equal degrees the form is a scalar times the usual inner product.

It therefore suffices to test one nonzero harmonic vector per \(k\) across the available layers. Use \(k\) disjoint coordinate pairs, with lift \(\prod_{(i,j)}(1[i\in S]-1[j\in S])\). Its block entry for \(a\le b\) is
\[
2^k\binom{n-2k}{a-k}
\sum_{r,q}(-1)^{k-r}\binom kr\binom{a-k}q
\binom{n-k-a}{b-k-q}\,m_{a,b,r+q}.
\]
Here \(r\) counts pair choices that agree and \(q\) counts common coordinates outside the pairs. The exact check found all principal minors nonnegative. These witnesses rule out a uniform proof using just second-moment PSD and the triangle consequences. They **do not** supply fourth moments, exclude a full quartic certificate, or give Boolean counterexamples.

**Lean text that compiled** after the supplied definitions and library, inside `namespace Problem`:

```lean
namespace CubicPilot

private def popAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => x % 2 + popAux k (x / 2)

def wt (x : ℕ) : ℕ := popAux 9 x

def masks : List ℕ := (List.range 512).filter fun s => wt s == 1 || wt s == 3

def orbit (s t : ℕ) : ℕ :=
  (if wt s = 1 ∧ wt t = 1 then 0 else if wt s = 3 ∧ wt t = 3 then 4 else 2) +
    wt (s &&& t)

def wal (x s : ℕ) : ℤ := if wt (x &&& s) % 2 = 0 then 1 else -1

private def pairs (c : Fin 8) : List (ℕ × ℕ) :=
  masks.flatMap fun s => (masks.filter fun t => orbit s t == c.val).map fun t => (s,t)

def entry (x y : ℕ) (c : Fin 8) : ℤ :=
  ((pairs c).map fun p => wal x p.1 * wal y p.2).sum

def three (x y z : ℕ) (c : Fin 8) : ℤ := entry x y c + entry x z c + entry y z c

def objRow (c : Fin 8) : ℤ := if c = 0 then 72 else if c = 1 then 9 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem certInt (c : Fin 8) :
    3920 * objRow c =
    -4365 * entry 0 0 c - 4347 * entry 1 1 c - 756 * entry 7 7 c -
    1008 * three 0 3 255 c - 13248 * three 0 3 510 c -
    3780 * three 1 7 127 c - 1512 * three 1 15 497 c := by
  revert c
  decide +kernel

noncomputable def dot (v : Fin 8 → ℤ) (m : Fin 8 → ℝ) : ℝ := ∑ c, (v c : ℝ) * m c

theorem certificate (m : Fin 8 → ℝ) :
    10080 - 3920 * dot objRow m =
      1008 * (1 + dot (three 0 3 255) m) + 13248 * (1 + dot (three 0 3 510) m) +
      3780 * (1 + dot (three 1 7 127) m) + 1512 * (1 + dot (three 1 15 497) m) -
      4365 * (1 - dot (entry 0 0) m) - 4347 * (1 - dot (entry 1 1) m) -
      756 * (1 - dot (entry 7 7) m) := by
  have hc (c : Fin 8) :
      3920 * ((objRow c : ℤ) : ℝ) =
      -4365 * (entry 0 0 c : ℝ) - 4347 * (entry 1 1 c : ℝ) - 756 * (entry 7 7 c : ℝ) -
      1008 * (three 0 3 255 c : ℝ) - 13248 * (three 0 3 510 c : ℝ) -
      3780 * (three 1 7 127 c : ℝ) - 1512 * (three 1 15 497 c : ℝ) := by
    exact_mod_cast certInt c
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 8))) rfl
    (fun c _ => congrArg (fun r : ℝ => r * m c) (hc c))
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  unfold dot
  linarith only [h]

theorem bound (m : Fin 8 → ℝ) (hd : ∀ x, dot (entry x x) m = 1)
    (ht : ∀ x y z, 0 ≤ 1 + dot (three x y z) m) : dot objRow m ≤ 18 / 7 := by
  have h := certificate m
  rw [hd, hd, hd] at h
  linarith only [h, ht 0 3 255, ht 0 3 510, ht 1 7 127, ht 1 15 497]

theorem triangle_sos {R : Type*} [CommRing R] (u v w : R) :
    let q := 1 + u*v + u*w + v*w
    q*q - 4*q =
      (u^2-1)*(v+w)^2 + (v^2-1)*(w^2+2*u*w+1) + (w^2-1)*(2*u*v+2) := by
  dsimp
  ring

theorem square_to_convolution {α γ R : Type*} [Fintype α] [Fintype γ] [DecidableEq γ]
    [CommRing R] (idx : α → α → γ) (e : γ) (w : α → R) (v : γ → R) (a : α → R)
    (h : ∀ i j, v (idx i j) = w i * w j) (he : v e = 1) :
    (∑ i, a i * w i)^2 - 1 =
      ∑ t, v t * ((∑ i, ∑ j, if idx i j = t then a i*a j else 0) -
        (if e = t then 1 else 0)) := by
  have exchange (b : γ → α → α → R) :
      (∑ t, ∑ i, ∑ j, b t i j) = ∑ i, ∑ j, ∑ t, b t i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, v (idx i j) * (a i * a j)) - v e := by
      rw [he, pow_two, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [h]
      ring
    _ = _ := by
      symm
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_ite, mul_zero, mul_one]
      rw [exchange]
      simp

end CubicPilot
```
