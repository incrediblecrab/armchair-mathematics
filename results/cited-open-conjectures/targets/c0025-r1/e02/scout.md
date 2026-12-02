I have no certified counterexample. **Both triality actions can be ruled out:** beyond the order-13 contribution, a single class of order 21 suffices in degree 819, and a single class of order 18 suffices in degree 2457. The proposed PSL scan also stays above the bound. I cannot close the Fischer action from memory.

**Triality.** The useful classical construction is the maximal-rank \(A_1^4\) root subsystem of \(D_4\), using the highest root and the three outer simple roots. Triality fixes the first factor and cycles the other three, giving \(\mathrm{SL}_2(2)\times\mathrm{SL}_2(8)\) inside \(G={}^3D_4(2)\). This yields the following certificates; the last column is a **lower bound**, not an asserted exact derangement proportion.

| Degree | Point stabilizer modulo its normal 2-subgroup | Missed element \(x\) | \(\lvert C_G(x)\rvert\) | \(\delta-3/13\) |
|---:|---|---:|---:|---:|
| 819 | \(\mathrm{SL}_2(8)\) | order 21 | 21 | \(\ge 1/21>14/325\) |
| 2457 | \(C_7\times\mathrm{SL}_2(2)\) | order 18 | 18 | \(\ge 1/18>14/325\) |

Here is how to check the centralizers without assuming a class fusion. In torus coordinates for \(A_1^4\), the \(D_4\) roots are the coordinate permutations of \((\pm2,0,0,0)\) and the sixteen vectors \((\pm1,\pm1,\pm1,\pm1)\). For order 21 take \((y,z,z^2,z^4)\), where \(y\) has order 3 and \(z\) order 7. No root takes value 1, so the centralizer is the torus of order \(3\cdot7\). The degree-819 stabilizer misses this element because the odd-order tori of \(\mathrm{SL}_2(8)\) have orders 7 and 9, not 21.

For order 18, first take \(s=(1,z,z^2,z^4)\) with \(z\) of order 9. Only the roots of the first \(A_1\) take value 1: none of \(\pm1\pm2\pm4\) is divisible by 9. By connectedness of semisimple centralizers in simply connected \(D_4\), this gives \(C_G(s)=\mathrm{SL}_2(2)\times C_9\). Multiply \(s\) by an involution in that first factor. The product has order 18 and centralizer of order \(2\cdot9\); the degree-2457 stabilizer has order not divisible by 9. In each row the entire missed class therefore contributes \(1/|C_G(x)|\), disjointly from the order-13 classes. Carter’s *Finite Groups of Lie Type* (1985) supplies the root-system and torus machinery; the inequalities are deductions, not attributed numerical results.

**PSL plane actions.** Stong’s *Some asymptotic results on finite vector spaces* (1988) and Fulman’s *Cycle indices for the finite classical groups* (1999) are relevant sources for the rational-canonical-form enumeration. There is a direct check on the determinant conditioning at \((4,3)\): the norm-one torus in \(\mathbb F_{81}^{\times}\) has 40 elements, of which exactly \(40-8=32\) have degree four. Its eight Frobenius orbits contribute \(8/40\). The eight irreducible cubics each force a unique linear factor by the determinant condition and contribute \(8/26\) altogether. Thus the calibration is \(1/5+4/13=33/65\).

For the stated finite scan, the minimum is at **\((n,q)=(12,3)\)**, between \(42/100\) and \(43/100\). An exact form is \(r_{12}+r_{11}-1661/34862464000\), with \(r\) taken at \(q=3\) in the rational recurrence below. This gives a short reproducible check: it uses the logarithmic derivative of the proposed products, via \(P_Q(t)=\prod_{i\ge1}(1-t/Q^i)\).

```python
from fractions import Fraction as F
from math import gcd

# Coefficients of exp(sum(h(j)*u**j/j for j >= 1)).
def series(N, h):
    a = [F(1)]
    for k in range(1, N + 1):
        a.append(sum(h(j) * a[k-j] for j in range(1, k+1)) / k)
    return a

rows = []
for q in (3, 7, 11):
    r = series(60, lambda j: 1 - F(q-1 + (q*q-q)*(j % 2 == 0), q**j-1))
    s = series(15, lambda j: -F((q*q-1)//4, q**(4*j)-1))
    for n in range(4, 61, 8):
        if gcd(n, q-1) == 2:
            rows.append((r[n] + r[n-1] + s[n//4], n, q))

m, n, q = min(rows)
assert (F(33, 65), 4, 3) in rows
assert (n, q) == (12, 3) and F(42, 100) < m < F(43, 100)
print(m)
```

**Fischer action.** The source I would use is the ordinary *ATLAS of Finite Groups* (1985). There is a simplification: **the sign test needs no class fusion at all**, not even from \(\mathrm{Fi}_{24}'\) into its automorphism group. Let \(A=\mathrm{Fi}_{24}':2\), let \(\epsilon\) be its nontrivial linear character, and identify the graph character \(\pi=1+\chi_{57477}+\chi_{249458}\). Then
\[
\delta(\mathrm{Fi}_{24}')=
2\sum_{\substack{[x]_A:\ \epsilon(x)=1\\\pi(x)=0}}\frac{1}{|C_A(x)|}.
\]
Indeed, \(\epsilon(x)=1\) selects exactly the full-group classes lying in the simple subgroup; whether such a class splits there does not change its total size. Degree candidates differing by an \(\epsilon\)-twist are therefore interchangeable for this calculation. For genuinely different restrictions, the independent discriminator is the number of Fischer 3-transpositions commuting with \(x\): those are exactly its fixed vertices. I do not have verified zero-class labels or a value of \(D\) for this action, so it remains unresolved here.
