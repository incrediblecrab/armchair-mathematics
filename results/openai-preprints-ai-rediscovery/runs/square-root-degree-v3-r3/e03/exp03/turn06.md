REPORT:

**The thirteen-bit odd quintic search is exhausted: every odd Boolean \(f\) on thirteen bits of degree at most five satisfies \(\lvert L(f)\rvert\le 17/8<\sqrt5\).** All five level-sum profiles are impossible, without assuming permutation symmetry or prescribing the singleton vector. In particular, the proposed short-vector branch has no vector of squared norm at most \(256\).

Neither `answer_P` nor `answer_notP` was proved. The three finite arithmetic certificates below compiled in Lean using `decide`. The bridge from Fourier coefficients to their hypotheses is given mathematically, not as a compiled Lean theorem.

**From the lattice to shell constraints.** Write \(a_S=16\widehat f(S)\), \(H(x)=\sum_S a_S\chi_S(x)\), and let \(A,B,C\) be the sums of \(a_S\) on levels \(1,3,5\). For the proposed lattice, substituting \(x_i=1-2y_i\) gives coefficient \((-2)^{|T|}\sum_{S\supseteq T}a_S\) at \(y_T\). Thus the congruences give \(H(x)\equiv16\pmod{32}\) everywhere. If \(\sum_S a_S^2\le256\), orthogonality gives \(\mathbb E H^2\le256\); since every \(H(x)^2\ge256\), every value is exactly \(\pm16\).

Conversely, an odd Boolean gate of degree at most five has only levels \(1,3,5\), and its scaled coefficients are integers. Indeed, expand its negative-output indicator in the zero-one coordinates as \(\sum_U g_U y_U\). The coefficients are integers by Möbius inversion and vanish above degree five. Substituting \(y_i=(1-x_i)/2\) into \(f=1-2\sum_U g_U y_U\) gives integrality after scaling by \(16\). It also gives
\[
16\widehat f(\varnothing)=16-\sum_U 2^{5-|U|}g_U,\qquad
A=\sum_U |U|2^{5-|U|}g_U
\]
with sums over \(|U|\le5\). Modulo two, only \(|U|=5\) contributes, so \(A\equiv16\widehat f(\varnothing)=0\pmod2\). It therefore suffices to exclude \(A\ge36\): negating \(f\) then gives \(|A|\le34\).

Define
\[
K(n,k,d)=\sum_{j=0}^k(-1)^j\binom dj\binom{n-d}{k-j}.
\]
This is the sum of a fixed \(d\)-character over inputs with \(k\) minus signs, counted by the intersection size \(j\). On any restriction leaving \(n\) free bits, a weight-\(k\) shell sum \(s\) of \(H\) must satisfy
\[
|s|\le16\binom nk,\qquad 16\binom nk-s\equiv0\pmod{32}.
\tag{band}
\]
Indeed, the difference on the left of the congruence is \(32\) times the number of negative outputs.

**Global certificate.** Let \(\epsilon=H(+,\ldots,+)/16\). Mark vertex \(i\) if flipping only \(i\) changes that sign; let \(e_i\) be its mark indicator and \(E=\sum_i e_i\). Flipping \(i\) subtracts twice its total incident coefficient, so that total is \(16\epsilon e_i\). Consequently
\[
 A+B+C=16\epsilon,\qquad A+3B+5C=16\epsilon E,\qquad
 B=40\epsilon-8\epsilon E-2A .
\]
By Cauchy–Schwarz, \(A^2\le13\cdot256\), hence \(36\le A\le57\) in the search. Testing (band) on the unrestricted shells \(k=0,\ldots,6\), with \(s=A K(13,k,1)+B K(13,k,3)+C K(13,k,5)\), leaves exactly the five candidate rows below.

**Vertex certificate.** At vertex \(i\), let \(a,b,c\) be its incident coefficient sums on levels \(1,3,5\), respectively. Then \(|a|\le16\) and \(c=16\epsilon e_i-a-b\). Fix the sign at \(i\) to \(u\). For \(Q=(A,B,C)\) and \(I=(a,b,c)\), indexed by \(d=1,3,5\), the shell sum on the other twelve bits is
\[
\sum_d (Q_d-I_d)K(12,k,d)+u I_d K(12,k,d-1).
\]
For \(u=-1,k=1\), let \(r\) be the number of negative outputs on that shell. Substituting \(K(12,1,d)=12-2d\) yields
\[
16(12-2r)=192\epsilon-32\epsilon E-96\epsilon e_i-16a-8b.
\]
Thus \(a,e_i,r\) determine \(b,c\), with only \(33\cdot2\cdot13\) cases per profile. Applying (band) for both signs and \(0\le k\le6\) gives:

| \((A,B,C)\) | \((\epsilon,E)\) | Necessary vertex condition | Consequence |
|---|---|---|---|
| \((36,-72,52)\) | \((1,5)\) | \(e_i=1\) | Would give \(E=13\). |
| \((36,-64,12)\) | \((-1,6)\) | No vertex passes. | Impossible. |
| \((36,-56,36)\) | \((1,3)\) | \(4a+b\ge-2+2e_i\) | Summing gives \(-24=4A+3B\ge-26+2E=-20\). |
| \((36,-48,28)\) | \((1,2)\) | \(3a+b\ge-2\) | Summing gives \(-36=3A+3B\ge-26\). |
| \((36,-64,44)\) | \((1,4)\) | \(6a+b\) is \(0\) if unmarked, \(4\) if marked with \(a=1\), and \(8\) otherwise. | Exactly two marked vertices have \(a=1\). |

In the last row, if \(x\) counts the marked vertices with \(a=1\), then \(24=6A+3B=4x+8(4-x)\), giving \(x=2\). Each of these two vertices has \(I=(1,-2,17)\).

**Mandatory-pair certificate.** For that pair, write \(p,q\) for the sums of cubic and quintic coefficients containing both vertices. The level-sum vectors for sets containing neither vertex, just the first, just the second, and both are respectively
\[
(34,-60+p,10+q),\quad (1,-2-p,17-q),\quad
(1,-2-p,17-q),\quad(0,p,q).
\]
These are inclusion–exclusion identities, not an assumption that the gate is invariant under a swap. With both signs fixed negative, let \(h\) indicate a negative output at free weight zero, and let \(t\) count negative outputs at free weight one. The two shell equations are
\[
-48+4(p+q)=16(1-2h),\qquad -80+28p+12q=16(11-2t).
\]
Hence \(q=16-8h-p\) and \(p=4+6h-2t\). For all \(h\in\{0,1\}\) and \(0\le t\le11\), the pair certificate finds a violation of (band) on the eleven free bits. This eliminates the last row. The line is therefore closed for thirteen-bit odd quintic seeds; it gives no bound independent of dimension and degree.

**Compiled Lean certificates** (inside `namespace Problem`):

```lean
section

set_option maxHeartbeats 0
set_option maxRecDepth 16384

def q13K (n k d : ℕ) : ℤ :=
  ((List.range (k + 1)).map fun j =>
    (-1 : ℤ) ^ j * (d.choose j : ℤ) * ((n - d).choose (k - j) : ℤ)).sum

def q13Row (n k shift : ℕ) (a b c : ℤ) : ℤ :=
  a * q13K n k (1 - shift) + b * q13K n k (3 - shift) +
    c * q13K n k (5 - shift)

def q13Band (n k : ℕ) (s : ℤ) : Bool :=
  let v : ℤ := 16 * (n.choose k : ℤ)
  decide (-v ≤ s ∧ s ≤ v ∧ (v - s) % 32 = 0)

def q13Global (A B C : ℤ) : Bool :=
  (List.range 7).all fun k => q13Band 13 k (q13Row 13 k 0 A B C)

theorem q13_global_certificate :
    ∀ (i : Fin 22) (negative : Bool) (j : Fin 14),
      let A : ℤ := (i.val : ℤ) + 36
      let ep : ℤ := if negative then -1 else 1
      let E : ℤ := (j.val : ℤ)
      let B := 40 * ep - 8 * ep * E - 2 * A
      q13Global A B (16 * ep - A - B) = true →
        A = 36 ∧ ((ep = 1 ∧ 2 ≤ E ∧ E ≤ 5) ∨ (ep = -1 ∧ E = 6)) := by
  decide

def q13CubicInc (ep E a e r : ℤ) : ℤ :=
  4 * r - 2 * a - 12 * ep * e + 24 * (ep - 1) - 4 * ep * E

def q13Vertex (B C ep E a e r : ℤ) : Bool :=
  let b := q13CubicInc ep E a e r
  let c := 16 * ep * e - a - b
  (List.range 7).all fun k =>
    let base := q13Row 12 k 0 (36 - a) (B - b) (C - c)
    let delta := q13Row 12 k 1 a b c
    q13Band 12 k (base + delta) && q13Band 12 k (base - delta)

theorem q13_vertex_certificate :
    ∀ (i : Fin 33) (marked : Bool) (j : Fin 13),
      let a : ℤ := (i.val : ℤ) - 16
      let e : ℤ := if marked then 1 else 0
      let r : ℤ := (j.val : ℤ)
      (q13Vertex (-72) 52 1 5 a e r = true → e = 1) ∧
      (q13Vertex (-64) 12 (-1) 6 a e r = false) ∧
      (q13Vertex (-56) 36 1 3 a e r = true →
        -2 + 2 * e ≤ 4 * a + q13CubicInc 1 3 a e r) ∧
      (q13Vertex (-48) 28 1 2 a e r = true →
        -2 ≤ 3 * a + q13CubicInc 1 2 a e r) ∧
      (q13Vertex (-64) 44 1 4 a e r = true →
        6 * a + q13CubicInc 1 4 a e r =
          (if marked then (if a = 1 then 4 else 8) else 0)) := by
  decide

def q13LowPair (p q : ℤ) : Bool :=
  (List.range 6).all fun k =>
    let neither := q13Row 11 k 0 34 (-60 + p) (10 + q)
    let one := q13Row 11 k 1 1 (-2 - p) (17 - q)
    let both := q13Row 11 k 2 0 p q
    q13Band 11 k (neither + 2 * one + both) &&
      q13Band 11 k (neither - 2 * one + both) &&
      q13Band 11 k (neither - both)

theorem q13_mandatory_pair_certificate :
    ∀ (negative : Bool) (j : Fin 12),
      let h : ℤ := if negative then 1 else 0
      let p : ℤ := 4 + 6 * h - 2 * (j.val : ℤ)
      q13LowPair p (16 - 8 * h - p) = false := by
  decide

end
```
