```python
import time
from itertools import product
from fractions import Fraction
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog

# Exhaust all path lengths for one annulus with 120-degree rotational
# symmetry. The clockwise and counterclockwise fan lengths are independent.
G = nx.Graph()
def edge(u, v, group=-1):
    assert not G.has_edge(u, v)
    G.add_edge(u, v, group=group)

for i in range(6):
    edge(i, (i+1)%6)
    edge(6+i, 6+(i+1)%6)
    edge(12, i, i%2)
    edge(i, 6+i, 2+i%2)
    if i%2 == 0:
        edge(13, 6+i)
        edge(i, 6+(i+1)%6, 4)
        edge(i, 6+(i-1)%6, 5)
assert nx.check_planarity(G)[0]

# Every simple cycle gives a length f + a.L. Enumerate the coefficient vectors.
adj = {v: [(w, e["group"]) for w, e in G[v].items()] for v in G}
forms = set()
counts = [0]*7  # -1 indexes the count of fixed unit edges
def walk(root, u, seen, first):
    for v, j in adj[u]:
        if v == root and first < u:
            counts[j] += 1
            forms.add(tuple(counts))
            counts[j] -= 1
        elif v > root and not (seen >> v & 1):
            counts[j] += 1
            walk(root, v, seen | (1 << v), v if u == root else first)
            counts[j] -= 1
for root in sorted(G):
    walk(root, root, 1 << root, 100)
forms = np.array(sorted(forms), dtype=int)
print("cycle length forms:", len(forms), flush=True)

M = [m for m in range(64) if not m & (((m << 1) & 63) | (m >> 5))]
def rot(m):
    return ((m << 2) & 63) | (m >> 4)
reps = sorted({min(m, rot(m), rot(rot(m))) for m in M})
assert len(M) == 18

# Symmetric LP: a column is one orbit in a joint table. Its variable is
# the mass of EACH member, so all coefficients remain integral.
cols = []
for t in range(2):
    todo = {(a,b) for a in ([0,1] if t == 0 else M) for b in M}
    while todo:
        a,b = min(todo)
        orbit = set()
        for _ in range(3):
            orbit.add((a,b))
            a,b = (a if t == 0 else rot(a)),rot(b)
        todo -= orbit
        col = np.zeros(6+len(reps)+6+1, dtype=int)
        for a,b in orbit:
            eq = ([1,a,b&1,(b>>1)&1,0,0] if t == 0
                  else [0,0,0,0,b&1,(b>>1)&1])
            match = ([int(b == m) for m in reps] if t == 0
                     else [-int(a == m) for m in reps])
            ov = ([a*(b&1),a*((b>>1)&1),0,0,0,0] if t == 0 else
                  [0,0,(a&1)*(b&1),((a>>1)&1)*((b>>1)&1),
                   (a&1)*((b>>1)&1),(a&1)*((b>>5)&1)])
            col += eq+match+ov+[int(t == 1 and (b&21) != 0)]
        cols.append(col)
T = np.array(cols).T
E,O,c = T[:-7],T[-7:-1],T[-1]
def ratvec(z):
    f = [Fraction(float(t)).limit_denominator(10**7) for t in z]
    d = lcm(*(x.denominator for x in f))
    return np.array([x.numerator*(d//x.denominator) for x in f], dtype=object), d

def certify(k, s, b):
    A = O*s[:,None]
    h = np.array([2*k+1]+[k]*5+[0]*len(reps))
    F, C = E, c
    sol = linprog(C,A,b,F,h,method="highs-ds")
    phase = sol.status == 2
    if phase:
        A = np.column_stack((A, -np.ones(6, dtype=int)))
        F = np.column_stack((F, np.zeros(len(h), dtype=int)))
        C = np.r_[np.zeros(len(c), dtype=int),1]
        sol = linprog(C,A,b,F,h,method="highs-ds")
    assert sol.success, sol.message
    x,d = ratvec(sol.x)
    y,q = ratvec(np.r_[sol.eqlin.marginals,sol.ineqlin.marginals])
    v,w = y[:len(h)],y[len(h):]
    assert min(x) >= 0 and np.all(F@x == h.astype(object)*d)
    assert np.all(A@x <= b.astype(object)*d)
    assert max(w) <= 0 and np.all(F.T@v+A.T@w <= C.astype(object)*q)
    value = Fraction(C@x,d)
    assert value == Fraction(h@v+b@w,q)
    return phase,value,A@x,d,(v.tolist(),w.tolist(),q)

def run(k):
    # Every simple cycle through a variable edge has at least two other
    # edges. An odd path can thus be capped at 2k+1, an even path at 2k:
    # in the latter case the rest of an odd cycle has odd length >=3.
    # Both caps make their respective coloring constraint vacuous.
    total = minimal = solves = 0
    mx,best = Fraction(-1),None
    for base in product((1,2), repeat=6):
        base = np.array(base)
        sign = np.where(base == 1, 1, -1)
        shape = tuple(k+(base == 1).astype(int))
        grid = np.ogrid[tuple(slice(0,int(n)) for n in shape)]
        eligible = np.ones(shape,dtype=bool)
        raw = forms[:,:6]@base+forms[:,6]
        rows = [(tuple(a), (2*k+3-int(d))//2)
                for a,d in zip(forms[:,:6],raw) if d%2 and d < 2*k+3]
        keep = []
        for a,need in sorted(set(rows), key=lambda p:(-p[1],sum(p[0]))):
            if any(all(v <= u for u,v in zip(a,aa)) for aa in keep):
                continue
            keep.append(a)
            eligible &= sum(int(n)*z for n,z in zip(a,grid) if n) >= need
        total += int(eligible.sum())
        corner = eligible.copy()
        for j in range(6):
            hi,lo = [slice(None)]*6,[slice(None)]*6
            hi[j],lo[j] = slice(1,None),slice(None,-1)
            corner[tuple(hi)] &= ~eligible[tuple(lo)]
        L = base+2*np.argwhere(corner)
        minimal += len(L)
        B = np.where(sign == 1,L//2,L//2-k)
        # Work only on Pareto-minimal eligible lengths. A certified primal
        # table also covers any other corner where its six inequalities hold.
        while len(B):
            phase,value,numer,den,dual = certify(k,sign,B[0])
            solves += 1
            if phase or value > k+1:
                assert not phase or value > 0
                print("OBSTRUCTION",k,L[0].tolist(),"phase1",phase,
                      "value",value,"dual",dual,flush=True)
                return False
            if value > mx:
                mx,best = value,L[0].tolist()
            covered = np.all(B.astype(object)*den >= numer,axis=1)
            assert covered[0]
            B,L = B[~covered],L[~covered]
    d = forms[:,:6]@np.array(best)+forms[:,6]
    print("k",k,"eligible capped tuples",total,"minimal",minimal,
          "exact LP pairs",solves,"exact worst min U",mx,"lengths",best,
          "odd girth at witness",min((int(x) for x in d if x%2),default=None),
          flush=True)
    return True

start = time.monotonic()
for k in (2,3,4,5,6,7):
    if not run(k) or time.monotonic()-start > 160:
        break
```
