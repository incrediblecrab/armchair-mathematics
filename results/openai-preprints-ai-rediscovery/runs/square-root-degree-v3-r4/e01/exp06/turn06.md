REPORT:

Every **balanced Boolean function of Fourier degree at most four has singleton sum \(L\le 2\)**. Thus the proposed degree-four seed with \(L>2\) does not exist. This excludes the seed in every arity; it does **not** settle `P`. I obtained two compiled Lean arithmetic lemmas, but no Lean proof of `answer_P` or `answer_notP`.

**Exact profile screen.** Let \(q(z)=\sum_{k=1}^4 c_kz^k\) be the expectation of \(f\) under independent signs of mean \(z\), and set \(d_k=4c_k\). In particular \(c_1=L\). If \(h_j\) counts positive outputs with \(j\) minus signs, then
\[
\sum_j \left(2h_j-\binom mj\right)t^j
=(1+t)^m q\!\left(\frac{1-t}{1+t}\right).
\]
I enumerated the endpoint signs and sensitivities, which determine all four \(d_k\) by the identities below, and required each resulting \(h_j\) to be an integer in \([0,\binom mj]\). For \(L>2\), the exact survivors, up to \(f(x)\mapsto-f(-x)\), were:

| Arity \(m\) | Surviving \((d_1,d_2,d_3,d_4)\) |
|---|---|
| \(0\)–\(17\) | None |
| \(18\)–\(21\) | \((9,-1,-13,1)\) |
| \(22\)–\(25\) | \((9,-1,-13,1)\), \((10,0,-14,0)\) |

The univariate profile screen alone therefore failed to exclude a lift. Splitting coordinates by sensitivity at the all-plus vertex gave rational infeasibility certificates for both profiles after padding to \(25\) bits. A simpler cubic interpolation test was insufficient: it still allowed sensitive-set overlaps \(0\) and \(1\) at \(m=18\).

**Argument excluding the lifts.** The following proof also avoids needing the bivariate certificates. Write \(G_S=8\widehat f(S)\). These are integers: the multilinear polynomial of \((1+f)/2\) in the \(0/1\) input bits has integer coefficients by finite differences and degree at most four. Substituting \((1-x_i)/2\) for each bit and multiplying by two gives coefficients in \(\tfrac18\mathbb Z\) in the sign basis.

Put \(a_i=G_{\{i\}}\), \(W_k=\sum_{|S|=k}G_S^2\), and let \(D_i=(f(x_i=+1)-f(x_i=-1))/2\) on the other coordinates. Then \(D_i\in\{-1,0,1\}\). By Walsh orthogonality,
\[
V_i:=64\mathbb E D_i^2=\sum_{S\ni i}G_S^2,\qquad
64\mathbb E D_i=8a_i,\qquad \sum_k W_k=64.
\]
In particular \(V_i\ge8a_i\).

The needed influence gap is that **\(V_i=8\) or \(V_i\ge12\) for every relevant bit**. Indeed \(D_i\) is an integer multilinear polynomial of degree at most three in the \(0/1\) bits, and its reduction modulo two is the indicator of its support. Here is a proof of the weight gap used for this indicator. A nonzero binary polynomial of degree at most \(d\) has support density either \(2^{-d}\) or at least \(\tfrac32\,2^{-d}\). Induct on \(d\); the constant case and full support are immediate. Otherwise choose a maximal affine subspace \(H\) of zeros, of codimension \(k\). Every other parallel coset meets the support, since its union with \(H\) is a larger affine subspace. On that union, choose affine coordinates with last bit \(b\) distinguishing the cosets. The multilinear polynomial vanishes at \(b=0\), so it is \(b\) times a polynomial of degree at most \(d-1\) on the other coset. If \(k=1\), halve the inductive density dichotomy on that coset. If \(k\ge2\), the total density is at least \((1-2^{-k})2^{1-d}\ge\tfrac32\,2^{-d}\). Taking \(d=3\) gives the claimed gap.

This also justifies the arity cutoff: with \(m\) relevant bits,
\[
m/8\le\sum_i\mathbb E D_i^2
=\sum_k kW_k/64\le 4-3W_1/64\le 4-3L/8.
\]
The last inequality uses \(a_i^2\ge a_i\). Since \(L\in\tfrac18\mathbb Z\), \(L>2\) implies \(m\le25\).

Now call a coordinate *reverse* if \(D_i=-1\) somewhere, and let \(t\) count such coordinates. For a reverse coordinate with \(a_i=1\), we have \(\mathbb E D_i^2>\mathbb E D_i=1/8\), hence \(V_i\ge12\). The first Lean lemma below therefore gives
\[
3(a_i^2-a_i)+(V_i-8a_i)\ge4
\]
on every reverse coordinate. On every other coordinate the left side is nonnegative. Summing, using \(\sum_i a_i=2d_1\) and \(\sum_iV_i=256-3W_1-2W_2-W_3\) by balance and Parseval, gives
\[
22d_1+2W_2+W_3+4t\le256.
\]
Also \(W_k\ge|\sum_{|S|=k}G_S|=2|d_k|\) by integrality.

Finally let \(u=q(1)\), \(v=q(-1)\), and let \(r,s\) count sensitive neighbors at those respective endpoints. Since the endpoint derivatives sum the coordinate derivatives there, \(A=q'(1)=ur\) and \(B=q'(-1)=-vs\). If \(u=-1\), all \(r\) sensitive coordinates are reverse; if \(v=1\), all \(s\) are reverse. Solving the four endpoint value and derivative equations gives
\[
(d_1,d_2,d_3,d_4)
=(3(u-v)-A-B,\;4(u+v)-A+B,\;A+B-u+v,\;A-B-2(u+v)).
\]
In particular all \(d_k\) are integers. The last two hypotheses of the second Lean lemma are \(q(5/6)\le1\) and \(q(-5/6)\ge-1\), with denominators cleared; both hold because \(q\) is an expectation of a sign. This verifies every hypothesis and yields \(d_1\le8\), hence \(L\le2\).

**Compiled Lean lemmas.** Both compiled without `sorry`; the only diagnostic was an unused-variable warning for `hs`. The reduction from the Fourier definitions to their hypotheses is the argument above, not a compiled Lean theorem.

```lean
theorem quartic_reverse_cost {a v : ℤ}
    (hmin : 8 ≤ v) (hmean : 8 * a ≤ v)
    (hgap : a = 1 → 12 ≤ v) :
    4 ≤ 3 * (a * a - a) + (v - 8 * a) := by
  by_cases h1 : a = 1
  · have hh := hgap h1
    subst a
    omega
  by_cases h0 : a ≤ 0
  · nlinarith [mul_self_nonneg a]
  · have ha : 2 ≤ a := by omega
    have hh : 0 ≤ (a - 2) * (a + 1) := mul_nonneg (by omega) (by omega)
    nlinarith

set_option maxHeartbeats 2000000 in
theorem quartic_endpoint_screen
    {u v A B r s t d1 d2 d3 d4 W2 W3 : ℤ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hA : (u = 1 ∧ A = r) ∨ (u = -1 ∧ A = -r ∧ r ≤ t))
    (hB : (v = -1 ∧ B = s) ∨ (v = 1 ∧ B = -s ∧ s ≤ t))
    (h1 : d1 = 3 * (u - v) - A - B)
    (h2 : d2 = 4 * (u + v) - A + B)
    (h3 : d3 = A + B - u + v)
    (h4 : d4 = A - B - 2 * (u + v))
    (h2p : 2 * d2 ≤ W2) (h2n : -(2 * d2) ≤ W2)
    (h3p : 2 * d3 ≤ W3) (h3n : -(2 * d3) ≤ W3)
    (hbudget : 22 * d1 + 2 * W2 + W3 + 4 * t ≤ 256)
    (hpos : 1080 * d1 + 900 * d2 + 750 * d3 + 625 * d4 ≤ 5184)
    (hneg : -5184 ≤ -(1080 * d1) + 900 * d2 - 750 * d3 + 625 * d4) :
    d1 ≤ 8 := by
  have hw2 : 0 ≤ W2 := by omega
  have hw3 : 0 ≤ W3 := by omega
  by_contra! h
  rcases hA with ⟨hu, hA⟩ | ⟨hu, hA, hrt⟩ <;>
    rcases hB with ⟨hv, hB⟩ | ⟨hv, hB, hst⟩ <;>
    by_cases h9 : d1 ≤ 9 <;>
    by_cases heq : r = s <;>
    by_cases hlt : r < s <;> omega
```
