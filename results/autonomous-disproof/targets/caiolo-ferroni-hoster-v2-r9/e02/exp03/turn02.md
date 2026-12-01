```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

V = range(6)  # 5 = infinity
base = sorted({tuple(sorted(f)) for i in range(5) for f in
               [(5,i,(i+1)%5), (i,(i+1)%5,(i+3)%5)]})
missing = sorted(set(combinations(V,3)) - set(base))
actions = []
for p in permutations(V):
    def image(f):
        return tuple(sorted(p[v] for v in f))
    if {image(f) for f in base} == set(base):
        actions.append(tuple(missing.index(image(f)) for f in missing))
assert len(actions) == 60

# Omit the star at infinity: a cycle supported on that tree is zero.
edges = list(combinations(range(5),2))
def col(f):
    a,b,c = f
    v = {(b,c):1, (a,c):-1, (a,b):1}
    return tuple(v.get(e,0) for e in edges)
det = sp.Matrix([col(f) for f in base]).det()
assert abs(det) == 2
print("det", det, "missing in index order", missing, flush=True)

def ranks(faces,p):
    cols = [tuple(x%p for x in col(f)) for f in faces]
    n = len(cols)
    R = np.empty(1<<n, dtype=np.int16)
    piv = [None]*10
    def visit(i,S,r):
        R[S] = r
        for k in range(i,n):
            v = list(cols[k])
            T = S | (1<<k)
            for j in range(10):
                a = v[j]
                if not a:
                    continue
                if piv[j] is None:
                    b = pow(a,-1,p)
                    piv[j] = tuple(x*b%p for x in v)
                    visit(k+1,T,r+1)
                    piv[j] = None
                    break
                for l in range(j,10):
                    v[l] = (v[l]-a*piv[j][l])%p
            else:
                visit(k+1,T,r)
    visit(0,0,0)
    return R

def chow(R,n):
    N, r = len(R), int(R[-1])
    S = np.arange(N)
    flat = np.ones(N,dtype=bool)
    for i in range(n):
        b = 1<<i
        flat &= ((S & b) != 0) | (R[S|b] > R)
    levels = [S[flat & (R==j)] for j in range(r+1)]
    assert list(levels[0]) == [0] and list(levels[-1]) == [N-1]

    # Integer polynomial coefficients, ascending. Start with Z(-x)[:,top].
    H = np.zeros((N,r+1),dtype=object)
    for j,L in enumerate(levels):
        H[L,r-j] = (-1)**(r-j)
    for q in range(r,0,-1):
        m = r-q+1
        z = np.zeros((N,m),dtype=object)
        z[levels[q]] = H[levels[q],:m]
        for i in range(n):
            pair = z.reshape(-1,2,1<<i,m)
            pair[:,0] += pair[:,1]
        # z[S] now sums H[T,top] over rank-q flats T containing S.
        for j in range(q):
            L, d = levels[j], q-j
            A = H[L]
            term = z[L] * (-1)**(d+1)
            for k in range(d+1):
                A[:,k:k+m] += term
            H[L] = A
    h = list(map(int,H[0]))
    assert h.pop() == 0 and h == h[::-1]
    mu = sum((-1)**int(s).bit_count() for s in S[R==r])
    assert h[0] == (-1)**r * mu > 0
    return h, int(flat.sum())

def gamma(h):
    a, d, g = h.copy(), len(h)-1, []
    for i in range(d//2+1):
        c = a[i]
        g.append(c)
        for j in range(d-2*i+1):
            a[i+j] -= c*comb(d-2*i,j)
    assert not any(a)
    return tuple(g)

t = sp.Symbol("t")
def sturm(c):
    F = sp.Poly.from_list(c[::-1],t,domain=sp.QQ).sqf_part()
    assert F.eval(0) != 0
    seq = F.sturm()
    def V(values):
        signs = [1 if v>0 else -1 for v in values if v!=0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return (int(F.degree()), V([f.LC()*(-1)**f.degree() for f in seq]),
            V([f.eval(0) for f in seq]))

all_g, profiles = [], Counter()
for k, num in [(2,2),(3,5),(4,7)]:
    seen, reps = set(), 0
    for A in combinations(range(10),k):
        if A in seen:
            continue
        orb = {tuple(sorted(p[a] for a in A)) for p in actions}
        assert not (seen & orb)
        seen |= orb
        reps += 1
        faces = base + [missing[i] for i in A]
        tables, gs = [], []
        for p in (2,251):
            R = ranks(faces,p)
            assert R[1023] == (9 if p==2 else 10)
            assert all(R[1023^(1<<i)] == 9 for i in range(10))
            h,nf = chow(R,len(faces))
            g = gamma(h)
            sg, sh = sturm(g), sturm(h)
            print("A", A, "|orbit|", len(orb), "p", p, "rank", int(R[-1]),
                  "flats", nf, "G ascending", g, "Sturm(deg,V-,V0) G,H", sg, sh,
                  flush=True)
            if sh[1]-sh[2] != sh[0]:
                print("COUNTEREXAMPLE", faces, p, "H ascending", h, flush=True)
            tables.append(R)
            gs.append(g)
            all_g.append(g)
        R2,RQ = tables
        changes = Counter((int(s).bit_count(),int(R2[s]),int(RQ[s]))
                          for s in np.flatnonzero(R2!=RQ))
        delta = tuple(b-a for a,b in zip(*gs))
        profiles[(tuple(sorted(changes.items())),delta)] += 1
    assert reps == num and len(seen) == comb(10,k)
print("paired (changed subsets by (size,r2,rQ), G_Q-G_2) frequencies", dict(profiles))

if all(len(g)==5 and min(g[0],g[-1])>0 for g in all_g):
    def ev(g,u):
        a,b = u.numerator,u.denominator
        return sum(c*a**i*b**(4-i) for i,c in enumerate(g))
    for grid in ([ -Fraction(2)**i for i in range(5,-16,-1) ],
                 sorted({Fraction(-a,2**b) for a in range(1,33) for b in range(16)})):
        cuts = []
        for u in grid:
            sign = (-1)**(len(cuts)+1)
            margin = min(sign*ev(g,u) for g in all_g)
            if margin>0:
                cuts.append((str(u),sign,margin))
                if len(cuts)==3:
                    break
        if len(cuts)==3:
            print("common cuts (t, sign, minimum signed denominator^4 G(t))", cuts)
            break
```
