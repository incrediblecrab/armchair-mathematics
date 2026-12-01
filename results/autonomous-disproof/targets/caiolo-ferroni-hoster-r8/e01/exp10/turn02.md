```python
from math import comb, gcd, lcm
from functools import reduce
from itertools import accumulate
from time import monotonic
import sympy as S

# For q fixed, use integral H_n = q^binom(n,2) P_n.
# Group Theorem 4.1 by final jump d. Its absolute Mobius number is q^binom(d,2).
class PG:
    def __init__(self, q):
        self.q = q
        self.gauss = [1]
        self.H = [[1]]
        self.bar = [None, [1]]

    def step(self):
        q, n = self.q, len(self.H)
        old = self.gauss
        C = self.gauss = [1] + [old[d-1] + q**d * old[d] for d in range(1,n)] + [1]
        h = [q**comb(n,2)] + [0]*(n-1)
        for d in range(2,n+1):
            c = C[d] * q**comb(d,2)
            diff = [0]*(n+1)
            for i, v in enumerate(self.H[n-d]):
                diff[i+1] += v
                diff[i+d] -= v
            for i, v in enumerate(accumulate(diff[:-1])):
                h[i] += c*v
        assert h == h[::-1]

        if n <= 12:
            # Independent inversion of the reduced sign-twisted reverse kernel.
            # chi_d=prod_{i=0}^{d-1}(x-q^i), so bar_d=prod_{i=1}^{d-1}(q^i*x-1).
            if n >= 2:
                p = self.bar[-1]
                self.bar.append([a-b for a,b in zip([0]+[v*q**(n-1) for v in p], p+[0])])
            direct = [0]*n
            for d in range(1,n+1):
                for i, a in enumerate(self.bar[d]):
                    for j, b in enumerate(self.H[n-d]):
                        direct[i+j] += C[d]*a*b
            assert direct == h

        self.H.append(h)
        m = (n-1)//2
        g = []
        for j in range(m+1):
            g.append(h[j] - sum(g[k]*comb(n-1-2*k,j-k) for k in range(j)))
        assert min(g) > 0
        # Coefficients of q^binom(n,2) K_n(z,1/q); positive rescaling is immaterial.
        a = [v*q**j for j,v in enumerate(g)]
        content = reduce(gcd, a)
        return [v//content for v in a]

def variations(a):
    s = [v > 0 for v in a if v]
    return sum(i != j for i,j in zip(s,s[1:]))

def negative_roots(a):
    # Bernstein coefficients on 0 <= u <= 1 for
    # (1-u)^m K(-u/(1-u)); a common positive integer clears denominators.
    m = len(a)-1
    den = [comb(m,i) for i in range(m+1)]
    L = lcm(*den)
    b = [v*(L//d)*(-1)**i for i,(v,d) in enumerate(zip(a,den))]
    todo = [(b,0)]
    roots = 0
    while todo:
        b, depth = todo.pop()
        V = variations(b)
        if V <= 1:
            roots += V
            continue
        if depth >= 36:
            break
        left, right = [], []
        for shift in range(m, -1, -1):
            left.append(b[0] << shift)
            right.append(b[-1] << shift)
            b = [i+j for i,j in zip(b,b[1:])]
        if left[-1] == 0:
            roots += 1
        todo.extend(((left, depth+1), (right[::-1], depth+1)))
    else:
        if roots == m:
            return roots, m, "Descartes"
    # A shortage of sign changes alone is never reported as a counterexample.
    z = S.Symbol("z")
    f = S.Poly.from_list(a[::-1], z, domain=S.ZZ).sqf_part()
    return int(f.count_roots(-S.oo,0)), int(f.degree()), "Sturm"

limits = {2:150, 3:120, 4:90, 5:90, 7:70, 8:70, 9:70, 11:60, 13:60, 16:60}
pg = {q:PG(q) for q in limits}
last = dict.fromkeys(limits,0)
start = monotonic()
for n in range(1,max(limits.values())+1):
    for q,limit in limits.items():
        if n > limit:
            continue
        a = pg[q].step()
        roots, degree, method = negative_roots(a)
        if roots < degree:
            print("COUNTEREXAMPLE rank, q, primitive K ascending, roots, sqf-degree:",
                  n,q,a,roots,degree,flush=True)
            raise SystemExit
        last[q] = n
        if degree < len(a)-1:
            print("Repeated roots:", n,q,degree,flush=True)
        if (n,q) in [(12,2),(20,2),(40,3)]:
            print("sample rank,q, negative-root count, sqf degree, method:",
                  n,q,roots,degree,method,flush=True)
    if n%25 == 0:
        print("completed rank", n, "seconds", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 225:
        break
print("Certified every rank 1 through the stated endpoint for each q:", last, flush=True)
```
