```python
from collections import Counter
from functools import lru_cache
from math import comb, factorial
from time import monotonic
import sympy as s
from sympy.polys.euclidtools import dup_resultant

k, n, g = s.symbols("k n g")
one = s.Poly(1, k, n, domain=s.ZZ)
K, N = one*k, one*n
D = N - 2*K
X = s.Poly(n, n, domain=s.ZZ)
start = monotonic()

@lru_cache(None)
def term(i, l, u, e):
    p = (-1)**(i-l) * (D-2*i)**e
    for j in range(l, i):
        p *= N-K-j
    for j in range(i+1, u+1):
        p *= K+j
    return p

def equations(A, e):
    w = A[-1]
    p = sum(i*(D-i)*term(i,A[1],w,e) for i in A[1:])
    q = sum((w-i)*(D-w-i)*term(i,0,A[-2],e) for i in A[:-1])
    return p.primitive()[1], q.primitive()[1]

def coefficient_rows(p):
    rows = [[] for _ in range(p.degree(k)+1)]
    for (i,j), a in p.terms():
        row = rows[-1-i]
        if not row:
            row.extend([0]*(j+1))
        row[-1-j] = int(a)
    assert len(rows[0]) == 1
    return rows

def horner(row, x):
    v = 0
    for c in row:
        v = v*x+c
    return v

def resultant(p, q):
    a, b = coefficient_rows(p), coefficient_rows(q)
    def at(t):
        return int(dup_resultant([s.ZZ(horner(row,t)) for row in a],
                                 [s.ZZ(horner(row,t)) for row in b], s.ZZ))
    bound = int(p.total_degree()*q.total_degree())
    vals = [at(t) for t in range(bound+1)]
    co = []
    for j in range(bound+1):
        c, r = divmod(vals[0], factorial(j))
        assert not r
        co.append(c)
        vals = [y-x for x,y in zip(vals,vals[1:])]
    R = X*0
    for j in reversed(range(len(co))):
        R = R*(X-j)+co[j]
    assert not R.is_zero and R.eval(bound+1) == at(bound+1)
    return R.primitive()[1]

def eligible_roots(R, w, e):
    found = set()
    for j in range(-w-3, 2*w+3):
        while R.degree() > 0 and R.eval(j) == 0:
            if j > 2*w and j%2 == e:
                found.add(j)
            R = R.exquo(X-j)
    if R.degree() > 0:
        shifted = R.shift(2*w+1)
        coeffs = shifted.coeffs()
        if not (shifted.TC() and (min(coeffs)>0 or max(coeffs)<0)):
            found.update(int(z) for z in R.ground_roots()
                         if z.q == 1 and z > 2*w and int(z)%2 == e)
    return sorted(found)

def search(A, e, stats, largest, unresolved):
    w = A[-1]
    rev = tuple(w-i for i in reversed(A))
    orientations = [(A, False)] if rev == A else [(A,False),(rev,True)]
    p, q = equations(A,e)
    h = p.gcd(q)
    extra = set()
    if h.total_degree():
        for f, m in h.factor_list()[1]:
            expr = f.as_expr()
            if f.degree(k) == 0:
                extra.update(eligible_roots(s.Poly(expr,n,domain=s.ZZ),w,e))
                stats["vertical factors"] += 1
                continue
            for B, right in orientations:
                t = 2*k+2*w+1+g
                b = t-w-k if right else k
                shifted = s.Poly(expr.subs({k:b,n:t}, simultaneous=True), k,g)
                cs = shifted.coeffs()
                if shifted.TC() and (min(cs)>0 or max(cs)<0):
                    stats["factor-orientations excluded by sign"] += 1
                else:
                    unresolved.append((B,e,str(shifted.as_expr())))
    R = resultant(p.exquo(h),q.exquo(h))
    stats["resultants"] += 1
    stats["oriented parity systems"] += len(orientations)
    stats["max residual degree"] = max(stats["max residual degree"],R.degree())
    for t in sorted(extra | set(eligible_roots(R,w,e))):
        stats["projected oriented n roots"] += len(orientations)
        largest.append((t,A,e))
        largest.sort(reverse=True)
        del largest[8:]
        H = p.eval(n,t).gcd(q.eval(n,t))
        for B, right in orientations:
            hi = (t-1)//2-w
            if H.is_zero:
                print("VERTICAL FAMILY",B,e,t,"all translations 0 through",hi,flush=True)
                bs = range(hi+1)
            else:
                bs = [t-w-int(z) if right else int(z)
                      for z in H.ground_roots() if z.q == 1]
            for b in sorted(bs):
                if not 0 <= b <= hi:
                    continue
                support = sorted({v for i in B for v in (b+i,t-b-i)})
                S = tuple(sum((-1)**(v-j)*comb(t-3,v-j) for v in support
                              if 0 <= v-j <= t-3) for j in range(4))
                assert S == (0,0,0,0)
                label = "constant" if len(support) == t+1 else "COUNTEREXAMPLE"
                stats[label] += 1
                print("CERTIFICATE",label,"A",B,"n",t,"k",b,
                      "support",support,"S",S,flush=True)

for w in range(8,13):
    stats, largest, unresolved = Counter(), [], []
    for mask in range(1,1<<(w-1)):
        if mask.bit_count() < 2:
            continue  # all triples through width 12 were completed in turn 1
        A = (0,*(i for i in range(1,w) if mask & (1<<(i-1))),w)
        if A > tuple(w-i for i in reversed(A)):
            continue
        if monotonic()-start > 235:
            print("PARTIAL width",w,"next representative mask",mask,"stats",dict(stats),
                  "largest projected roots",largest,"unresolved",unresolved,flush=True)
            break
        for e in (0,1):
            search(A,e,stats,largest,unresolved)
    else:
        assert stats["oriented parity systems"] == 2*((1<<(w-1))-w)
        print("COMPLETE dense width",w,dict(stats),"largest projected roots",largest,
              "unresolved",unresolved,"seconds",round(monotonic()-start,1),flush=True)
        continue
    break
```
