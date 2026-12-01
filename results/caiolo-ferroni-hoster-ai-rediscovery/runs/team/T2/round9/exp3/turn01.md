```python
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
z = sp.Symbol("z")
N = 1 << 16
masks = np.arange(N, dtype=np.int32)
bits = 1 << np.arange(16, dtype=np.int32)
parity = np.array([(-1)**i.bit_count() for i in range(N)], dtype=np.int32)
edges = list(combinations(range(7), 2))
pairs = list(combinations(range(5), 2))
B = [tuple(sorted((i, (i+1)%5, (i+3)%5))) for i in range(5)]
cones = [(i, (i+1)%5, a) for a in (5, 6) for i in range(5)]

def placements(C):
    def image(P, a):
        return tuple(sorted((a-i)%5 for i in P))
    a, = [a for a in range(5) if image(C, a-1) == C]
    reps = [(I,J) for I,J in product(pairs, repeat=2)
            if (I,J) <= (image(I,a), image(J,a))]
    assert len(reps) == 52
    return reps

def boundary(faces):
    M = np.zeros((21,len(faces)), dtype=np.int16)
    for i, face in enumerate(faces):
        a,b,c = sorted(face)
        for edge, sign in (((a,b),1), ((a,c),-1), ((b,c),1)):
            M[edges.index(edge),i] = sign
    return M

def ranks(C,I,J,p):
    faces = [B[i] for i in C] + [B[i] for i in range(5) if i not in C] + cones
    faces += [((i-1)%5,i,(i+1)%5) for i in I] + [(5,6,j) for j in J]
    M = boundary(faces) % p
    piv = []
    for j in range(19):
        k = len(piv)
        nz = np.flatnonzero(M[k:,j])
        if not len(nz):
            continue
        h = k + nz[0]
        M[[k,h]] = M[[h,k]]
        row = M[k] * pow(int(M[k,j]), -1, p) % p
        M = (M - M[:,j,None]*row) % p
        M[k] = row
        piv.append(j)
    assert piv[:3] == [0,1,2]
    free = sorted(set(range(19))-set(piv))
    K = np.zeros((len(free),19),dtype=np.int16)
    K[:,free] = np.eye(len(free), dtype=np.int16)
    K[:,piv] = -M[:len(piv),free].T % p
    assert not np.any((K @ boundary(faces).T) % p)
    # Projection gives exactly the relation space of the quotient columns:
    # independent contracted columns make the lift of any relation unique.
    w = np.array(list(product(range(p),repeat=len(free))),dtype=np.int16)
    supports = (((w @ K[:,3:]) % p) != 0) @ bits
    counts = np.bincount(supports, minlength=N)
    for b in bits:
        v = counts.reshape(-1,2*b)
        v[:,b:] += v[:,:b]
    logs = np.full(p**len(free)+1,-1,dtype=np.int8)
    for i in range(len(free)+1):
        logs[p**i] = i
    null = logs[counts]
    assert np.min(null) >= 0
    return sizes-null

sizes = np.array([i.bit_count() for i in range(N)],dtype=np.int8)

def gamma(R):
    r = int(R[-1])
    cl = masks.copy()
    for b in bits:
        c, v = cl.reshape(-1,2*b), R.reshape(-1,2*b)
        c[:,:b] |= (v[:,:b] == v[:,b:])*b
    flat = masks[cl == masks]
    levels = [flat[R[flat] == s] for s in range(r+1)]
    loc = np.empty(N,dtype=np.int32)
    for L in levels:
        loc[L] = np.arange(len(L))
    assert levels[0].tolist() == [0] and levels[-1].tolist() == [N-1]

    # The EL descent-set enumerator gives the flag h-vector. Count paths
    # with isolated ascents, weighting each ascent by z and forbidding
    # a final ascent (Theorem 4.9). Labels are distinct on each path.
    D = np.zeros((16,len(levels[1]),1),dtype=np.int64)
    A = np.zeros_like(D)
    for j,b in enumerate(bits):
        if (cl[b] & -cl[b]) == b:
            D[j,loc[cl[b]],0] = 1
    for s in range(1,r):
        L = levels[s]
        w, nw = D.shape[2], 1+(s+1)//2
        nD = np.zeros((16,len(levels[s+1]),nw),dtype=np.int64)
        nA = np.zeros_like(nD)
        above = D.sum(axis=0) + A.sum(axis=0)
        below = np.zeros_like(above)
        for j,b in enumerate(bits):
            above -= D[j] + A[j]
            G = cl[L | b]
            ok = ((G ^ L) & (2*b-1)) == b
            dest = loc[G[ok]]
            np.add.at(nD[j,:,:w], dest, above[ok])
            if s+1 < r:
                np.add.at(nA[j,:,1:], dest, below[ok,:nw-1])
            below += D[j]
        D,A = nD,nA
    # Each chain is determined by its distinct label sequence: even the
    # total count at any fixed rank is at most 16!, safely within int64.
    g = tuple(map(int,D.sum(axis=(0,1))[:1+(r-1)//2]))
    assert g[0] == (-1)**r * int(parity[R==r].sum()) and min(g) > 0
    return g,len(flat)

@lru_cache(None)
def sturm(g):
    P = sp.Poly.from_list(g[::-1],z,domain=sp.QQ).sqf_part()
    seq = P.sturm()
    def variations(vals):
        signs = [int(sp.sign(v)) for v in vals if v != 0]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    return (P.degree(), variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.TC() for f in seq]))

def chow(r,g):
    return tuple(sum(c*comb(r-1-2*k,j-k) for k,c in enumerate(g)
                     if 0 <= j-k <= r-1-2*k) for j in range(r))

def diff(a,b):
    return tuple((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))

results = {}
outcomes = Counter()
for C in ((0,1,2),(0,1,3)):
    for t,(I,J) in enumerate(placements(C)):
        for p in (2,3):
            R = ranks(C,I,J,p)
            core = tuple(int(R[m]) for m in (3|(31<<2),3|(31<<7),4095))
            assert core == ((6,6,10) if p==2 else (7,7,11)), (C,I,J,p,core)
            r = int(R[-1])
            g,nflat = gamma(R)
            sf,vm,v0 = sturm(g)
            results[C,I,J,p] = (r,g,nflat)
            outcomes[p,r,sf,vm,v0] += 1
            if vm-v0 < sf:
                print("COUNTEREXAMPLE",C,I,J,p,"rank",r,"gamma",g,
                      "H*",chow(r,g),"square-free degree, variations",sf,vm,v0,flush=True)
                raise SystemExit
        if t < 2:
            print("example",C,I,J,[(p,results[C,I,J,p]) for p in (2,3)],
                  "gamma3-gamma2",diff(results[C,I,J,3][1],results[C,I,J,2][1]),flush=True)
        if (t+1)%13 == 0:
            print("completed",C,t+1,"pairs; seconds",round(monotonic()-start,1),flush=True)

print("outcomes (field,rank,square-free degree,V(-inf),V(0))",dict(outcomes))
for p in (2,3):
    vals = [v for k,v in results.items() if k[-1]==p]
    print("field",p,"distinct gamma",len({g for r,g,n in vals}),
          "flat count range",min(n for r,g,n in vals),max(n for r,g,n in vals))
delta = {(C,I,J):diff(val[1],results[C,I,J,2][1])
         for (C,I,J,p),val in results.items() if p==3}
print("distinct field differences",len(set(delta.values())))
for C in ((0,1,2),(0,1,3)):
    for I in pairs:
        rows = [(J,delta[C,I,J]) for J in pairs if (C,I,J) in delta]
        if len(set(d for J,d in rows)) > 1:
            j0,d0 = rows[0]
            j1,d1 = next((j,d) for j,d in rows if d != d0)
            print("fixed C,I interaction",C,I,j0,d0,j1,d1)
            break

# Look for a single exact separator certificate across the whole rank class.
def evaluation(g,t):
    a,b = -t.numerator,t.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
for r in sorted({v[0] for v in results.values()}):
    gs = {g for rr,g,n in results.values() if r==rr}
    d = len(next(iter(gs)))-1
    grid = sorted({Fraction(a,b) for a in range(1,13) for b in range(1,161)}
                  | {Fraction(1,2**i) for i in range(1,20)})
    runs = []
    for t in grid:
        vals = [evaluation(g,t) for g in gs]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if sign and (not runs or sign != runs[-1][0]):
            runs.append((sign,[t]))
        elif sign:
            runs[-1][1].append(t)
    cuts = [min(group,key=lambda t:(t.numerator+t.denominator,t))
            for sign,group in runs if group]
    print("rank",r,"grid sign runs",[s for s,_ in runs],
          "representatives",list(map(str,cuts)))
    if len(runs)==d+1 and runs[0][0]==1:
        interior = cuts[1:-1]
        print("common interior cuts -t",list(map(str,interior)),
              "min signed cleared evaluations",
              [min((-1)**i*evaluation(g,t) for g in gs)
               for i,t in enumerate(interior,1)])
```
