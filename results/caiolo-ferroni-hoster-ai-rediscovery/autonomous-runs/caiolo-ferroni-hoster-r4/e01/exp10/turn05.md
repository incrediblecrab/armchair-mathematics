```python
from itertools import accumulate
from math import comb, gcd, lcm
from functools import reduce
import sympy as sp

t = sp.Symbol("t")

def variations(a):
    s = [v > 0 for v in a if v != 0]
    return sum(i != j for i, j in zip(s, s[1:]))

def negative_roots(g, q):
    # t=-q*z/(1-z) bijects (0,1) with the negative axis. In the
    # Bernstein basis, (1-z)^m G(t) has the following integer-scaled coefficients.
    m = len(g)-1
    den = [comb(m,k) for k in range(m+1)]
    scale = lcm(*den)
    b = [v*(-q)**k*(scale//den[k]) for k,v in enumerate(g)]
    content = reduce(gcd,b)
    stack = [([v//content for v in b], 0)]
    count = deepest = 0
    while stack:
        b, d = stack.pop()
        deepest = max(d, deepest)
        n = variations(b)
        if n <= 1:
            # Descartes' rule after z=y/(1+y): exact for 0 or 1 variation.
            count += n
            continue
        if d == 32:
            return None, deepest
        left, right = [b[0] << m], [b[-1] << m]
        for j in range(1,m+1):
            b = [v+w for v,w in zip(b,b[1:])]
            left.append(b[0] << (m-j))
            right.append(b[-1] << (m-j))
        count += int(b[0] == 0)  # subdivision endpoints are excluded in both children
        stack.extend(((left,d+1), (right[::-1],d+1)))
    return count, deepest

def scan(q, R):
    H, row = [[1]], [1]
    pw = [q**j for j in range(R+1)]
    mob = [q**comb(j,2) for j in range(R+1)]
    deepest = repeats = 0
    for r in range(1,R+1):
        row = [1]+[row[j-1]+pw[j]*row[j] for j in range(1,r)]+[1]
        # Theorem 4.1 grouped by penultimate rank j. Difference array adds
        # [r:j]_q |mu_(r-j)| H_j (x+...+x^(r-j-1)).
        diff = [0]*(r+1)
        for j in range(r-1):
            w = row[j]*mob[r-j]
            for i,c in enumerate(H[j]):
                v = w*c
                diff[i+1] += v
                diff[i+r-j] -= v
        h = list(accumulate(diff[:-1]))
        h[0] += mob[r]
        assert h == h[::-1]
        H.append(h)
        if r < 5:
            continue
        rem, g = h.copy(), []
        for k in range((r-1)//2+1):
            c = rem[k]
            g.append(c)
            for i in range(r-2*k):
                rem[k+i] -= c*comb(r-1-2*k,i)
        assert not any(rem) and min(g) > 0
        count, depth = negative_roots(g,q)
        deepest = max(deepest,depth)
        if count != len(g)-1:
            P = sp.Poly.from_list(g[::-1],t,domain=sp.ZZ)
            S = P.sqf_part()
            st = S.to_field().sturm()
            vm = variations([f.LC()*(-1)**f.degree() for f in st])
            vz = variations([f.TC() for f in st])
            vp = variations([f.LC() for f in st])
            if vm-vz != S.degree():
                print("DEFICIT q,r =", (q,r), "G ascending =", g,
                      "square-free degree =", S.degree(),
                      "Sturm V(-inf),V(0),V(+inf) =", (vm,vz,vp), flush=True)
                return False
            repeats += int(S.degree() != P.degree())
        if r in (64,96,R):
            print("q =", q, "all ranks 5 through", r, "pass;",
                  "last gamma degree =", len(g)-1, "ranks with repeated roots =", repeats,
                  "maximum dyadic depth =", deepest, flush=True)
    return True

for q,R in [(2,128),(3,80),(4,64),(5,64),(7,56),(8,56),(9,56)]:
    if not scan(q,R):
        break
```
