REPORT:

**The column-20 hypothesis is certified for every size. No counterexample to Conjecture 1.3 was found.** On columns \(1,\ldots,20\), the array \(A(s,k)=P_{s,k}\) is TP2, and \(L(s,k)\) is nondecreasing in both coordinates on its support. Width increases are strict. Size increases are strict except in column \(1\) and at \(L(2,2)=L(3,2)=3\).

The **first simultaneous moment anchors**, in order \(k=2,\ldots,20\), were
\[
(6,12,26,54,96,155,234,337,466,624,814,1040,1304,1609,
1958,2355,2801,3302,3858).
\]
Thus the finite bridge ends at **\(B=3858\)**. These are exact integer cross-product counts for \(1\le s\le B\):

| Adjacent comparison | Negative | Zero | Positive |
|---|---:|---:|---:|
| TP2, both columns on support | 0 | 0 | 73,112 |
| TP2, support edge \(s=k-1\) | 0 | 0 | 19 |
| TP2, off support \(s<k-1\) | 0 | 171 | 0 |
| \(L(s,k)-L(s,k-1)\), on support | 0 | 0 | 73,112 |
| \(L(s+1,k)-L(s,k)\), on support | 0 | 3,859 | 73,111 |

Every support-edge minor was exactly \(1\). The run continued through \(s=5300\) without any sign exception.

**Why the certificate covers the infinite tail.** Write \(F=F_k\), \(G=F_{k-1}\), \(a=k^2\), \(b=(k-1)^2\), and \(J_s=F(s)F(s+2)-F(s+1)^2\). At each listed \(u\), both exact tests passed:
\[
J_u>(a^2+b^2)F(u)G(u),\qquad J_{u+1}>abJ_u.
\]
The moment representation \(F(s)=\mathbb E[X^s]\), \(X=|\operatorname{tr}U|^2\in[0,a]\), gives \(J_s=\tfrac12\mathbb E[(XY)^s(X-Y)^2]\) for an independent copy \(Y\). Hence \(J_s\) is log-convex. From the anchor onward it grows by a factor greater than \(ab\), whereas \(F(s)G(s)\) grows by a factor at most \(ab\). Expanding the log-convexity difference of \(A=F-G\) therefore gives, for every \(s\ge u\),
\[
A(s,k)A(s+2,k)-A(s+1,k)^2
\ \ge\ J_s-(a^2+b^2)F(s)G(s)>0.
\]
In particular \(R(s,k)=A(s+1,k)/A(s,k)\) increases there and cannot exceed \(k^2\): otherwise its subsequent growth would contradict \(A(s,k)\le k^{2s}\).

For \(s\ge B\), all columns have reached their anchors, with \(R(s,1)=1\). The supplied branching bound gives
\[
L(s,k)\ \ge\ \frac{(s+1)k^2}{s+k^2}
\ >\ (k-1)^2\ \ge\ R(s,k-1)
\qquad(2\le k\le20).
\]
The strict inequality is exactly \(s(2k-1)>k^3(k-2)\), already valid at \(s=3693\) for every listed \(k\). Since \(R(s,k)\ge L(s,k)\), this proves both strict adjacent TP2 and strict width increase. TP2 makes \(A(s,k-1)/A(s,k)\) nonincreasing in \(s\); subtracting it from the strictly increasing \(R(s,k)\) proves strict size increase for \(k\ge2\). Adjacent TP2 chains to arbitrary minors on common support; outside common support the subtracted product is zero.

**Consequence for the paper.** The paired-split argument in the research log now certifies every full coefficient of degree \(d\le21\), for all sizes: after cancelling the \(xP_{m-1}P_n\) terms, every positive-index split \(i+j=d\) uses only columns \(1,\ldots,20\). The \(m=1\) case follows by appending the maximum. This supports Conjecture 1.3 but does not settle unrestricted degree. No failed comparison required a full-convolution retest.

**Reproduction.** Turn 4 contains the self-contained GMP verifier actually run. The following standalone Python/SymPy version verifies the reported anchors and bridge. It generates Gessel’s determinants rather than using the paper’s printed coefficient table. With \(D_k=\det(I_{i-j}(2z))\), the polynomial update is the Desnanot–Jacobi identity \(4D_{k+1}D_{k-1}=D_k(D_k''+D_k'/z)-(D_k')^2\), after stripping \(I_0(2z)^k\).

```python
from collections import defaultdict
from math import factorial
from sympy import ZZ
from sympy.polys.rings import ring

U = (6,12,26,54,96,155,234,337,466,624,814,1040,1304,1609,
     1958,2355,2801,3302,3858)
B = max(3693, *U)
N = B + 3
_, t, y = ring("t,y", ZZ)  # t=1/z, y=I_1(2z)/I_0(2z)

def deriv(p, k):
    return -t*t*p.diff(t) + (2-2*y*y-t*y)*p.diff(y) + 2*k*y*p

def moments(k, p):
    groups = defaultdict(list)
    for (h,j), c in p.items():
        assert (h+j) % 2 == 0
        groups[(h+j)//2].append((j,int(c)))
    E = max(groups)
    terms = [groups[e] for e in range(E+1)]
    buf = [None]*(E+1)
    scale, F = factorial(E), []
    for n in range(N+E+1):
        # cur[j]=(n!)^2 [z^(2n)] I_0(2z)^(k-j) (z I_1(2z))^j.
        cur = [0]*(k+2)
        if n == 0:
            cur[0] = 1
        else:
            for j in range(k,-1,-1):
                cur[j] = ((k-j)*cur[j+1] + j*n*n*old[j-1])//n
        buf[n % (E+1)] = old = cur
        s = n-E
        if s < 0:
            continue
        v = 0
        for e, group in enumerate(terms):
            row = buf[(s+e) % (E+1)]
            v = v*(s+e)**2 + sum(c*row[j] for j,c in group)
        f, rem = divmod(v, scale*scale)
        assert rem == 0 and f > 0
        F.append(f)
        scale = scale*(n+1)//(s+1)
    return F

prevp = p = t.ring.one
G = prevA = [1] + [0]*N  # F_0; also the width-zero column
for k in range(1,21):
    F = moments(k,p)
    A = [f-g for f,g in zip(F,G)]
    H = [f-g for f,g in zip(A[1:],prevA)]  # H[s]=A[s]*L(s,k)
    if k >= 2:
        a, b = k*k, (k-1)**2
        def J(s):
            return F[s]*F[s+2] - F[s+1]**2
        def anchor(s):
            v = J(s)
            return v > (a*a+b*b)*F[s]*G[s] and J(s+1) > a*b*v
        u = U[k-2]
        assert anchor(u) and not anchor(u-1)
        assert 3693*(2*k-1) > k**3*(k-2)
        for s in range(1,B+1):
            minor = prevA[s]*A[s+1] - A[s]*prevA[s+1]
            if s < k-1:
                assert minor == 0
            elif s == k-1:
                assert minor == 1
            else:
                assert minor > 0
                assert H[s]*prevA[s] > prevH[s]*A[s]
    for s in range(k,B+1):
        delta = H[s+1]*A[s] - H[s]*A[s+1]
        if k == 1 or (s,k) == (2,2):
            assert delta == 0
        else:
            assert delta > 0
    G, prevA, prevH = F, A, H
    if k < 20:
        q = deriv(p,k)
        prevp, p = p, (p*(deriv(q,k)+t*q)-q*q).exquo(4*prevp)
print("Certified through column 20; bridge endpoint", B)
```
