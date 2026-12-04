```python
from math import comb, factorial
from fractions import Fraction
from functools import cache
from time import monotonic
import numpy as np

H = 14
CUT = 10080

@cache
def S(d, r):
    return sum(comb(d, j) for j in range(r + 1))

@cache
def block(t, r):
    return S(t + 2*r, r)

def product(p, q, h):
    s = h // 2
    return (1 << (h % 2)) * max(block(p, i)*block(q, s-i) for i in range(s+1))

@cache
def words(h):
    out = []
    for u in range(1 << h):
        pref = tuple((u & ((1 << j)-1)).bit_count() for j in range(h+1))
        k = pref[-1]
        peak = max(2*z-j for j, z in enumerate(pref))
        out.append((pref, k, peak//2, (peak+h-2*k)//2))
    return out

counts = {}
for pref, k, ma, mb in words(H):
    for a in range(ma+1):
        for b in range(min(mb, 6-a)+1):
            counts[a,b] = counts.get((a,b), 0) + 1
N = tuple(counts[j,0] for j in range(7))
assert all(v == N[a+b] for (a,b), v in counts.items())
assert N == (16384, 9949, 4944, 1941, 576, 121, 16)
ratio = sum(Fraction(c*2**j, factorial(j)*CUT**(6-j)) for j,c in enumerate(N))
assert ratio < 2 and CUT == 2*factorial(7)
print("interior coefficients:", N, "uniform upper bound on W(2M)/M^6 for M>=10080:", ratio, flush=True)

def bits(arr):
    return int.from_bytes(np.packbits(arr, bitorder="little").tobytes(), "little")

def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def certify_slice(a, b):
    # The slice is a (2a,2b)-family on 14 points. Independently bound it;
    # do not assume the product conjecture for the auxiliary problem.
    t, z = 2*a, 2*b
    if not t or not z:
        return S(14, 7-max(a,b)) if (a or b) else 16384, "one block", 0
    h = 14-t-z
    P = product(t,z,h)
    hk = S(14,7-a)*S(14,7-b)//16384
    profiles = [(x,y,pref,k) for pref,k,mx,my in words(h)
                for x in range(min(mx,t)+1) for y in range(min(my,z)+1)]
    X = np.array([r[0] for r in profiles], dtype=np.int16)
    Y = np.array([r[1] for r in profiles], dtype=np.int16)
    U = np.array([r[2] for r in profiles], dtype=np.int16)
    K = U[:,-1]
    T = np.arange(h+1, dtype=np.int16)
    wt = [comb(t,x)*comb(z,y) for x,y,_,_ in profiles]
    def compatible(i):
        peak = (U + (U[i]-T)).max(axis=1)
        return (peak >= X+X[i]) & (peak >= K+K[i]+Y+Y[i]-h)
    interior = X+Y < h//2
    for i in np.flatnonzero(~interior):
        assert sum(wt[j] for j in np.flatnonzero(compatible(i))) <= P
    keep = np.flatnonzero(interior)
    ww = [wt[i] for i in keep]
    groups = {}
    for j,i in enumerate(keep):
        row = bits(~compatible(i)[keep])
        assert not ((row >> j) & 1)
        groups.setdefault(row, []).append(j)
    # Identical open conflict neighborhoods are mutually compatible.
    gr = sorted(groups.items(), key=lambda g: (-sum(ww[j] for j in g[1]), g[0].bit_count()))
    weights = [sum(ww[j] for j in js) for _,js in gr]
    reps = [js[0] for _,js in gr]
    conflicts = [sum(1 << k for k,j in enumerate(reps) if (row >> j) & 1) for row,_ in gr]
    full = (1 << len(gr))-1
    def cover(mask):
        rem = weights.copy()
        cost = 0
        while mask:
            avail, clique = mask, []
            while avail:
                v = (avail & -avail).bit_length()-1
                clique.append(v)
                avail &= conflicts[v]
            charge = min(rem[v] for v in clique)
            cost += charge
            for v in clique:
                rem[v] -= charge
                if rem[v] == 0:
                    mask ^= 1 << v
        return cost
    root = cover(full)
    upper = min(hk, max(P, root))
    assert upper >= P
    if upper == P:
        return P, "certified", 1
    deadline = monotonic()+8
    stack, nodes = [(full,0)], 0
    while stack and monotonic() < deadline:
        mask, fixed = stack.pop()
        nodes += 1
        if fixed + cover(mask) <= P:
            continue
        v = max(indices(mask), key=lambda j: (conflicts[j]&mask).bit_count(), default=None)
        if v is None or not conflicts[v]&mask:
            actual = fixed + sum(weights[j] for j in indices(mask))
            assert actual <= P, ("auxiliary strict win; reconstruct before using", a,b,actual,P)
            continue
        rest = mask ^ (1 << v)
        stack.extend(((rest, fixed), (rest & ~conflicts[v], fixed+weights[v])))
    return (upper, "upper only", nodes) if stack else (P, "certified", nodes)

caps = {}
for j in range(7):
    for a in range(j//2+1):
        b = j-a
        cap, status, nodes = certify_slice(a,b)
        assert cap <= counts[a,b]
        caps[a,b] = caps[b,a] = cap
        print("slice", (a,b), "cap", cap, status, "nodes", nodes, flush=True)

W = [sum(c*comb(d,j) for j,c in enumerate(N)) for d in range(2*CUT)]
@cache
def bins(t):
    return tuple(comb(t,i) for i in range(7))

raw = []
for q in range(2,CUT):
    # On a parameter interval, W is largest on the right, P smallest on the left.
    stack = [(2,q)]
    while stack:
        l,r = stack.pop()
        if W[q+r] <= product(l,q,H):
            continue
        if r-l <= 12:
            for p in range(l,r+1):
                P = product(p,q,H)
                if W[p+q] > P:
                    raw.append((p,q,P))
        else:
            mid = (l+r)//2
            stack.extend(((l,mid),(mid+1,r)))

surv = []
for p,q,P in raw:
    bp,bq = bins(p),bins(q)
    ub = sum(c*bp[a]*bq[b] for (a,b),c in caps.items())
    if ub > P:
        surv.append((p,q,P,ub))
print("p=1 excluded by paper (1.1); tested 2<=p<=q<10080:", (CUT-2)*(CUT-1)//2)
print("raw survivors:", len(raw), "max p,q:", tuple(max(x[i] for x in raw) for i in (0,1)))
print("slice survivors:", len(surv), "max p,q:", tuple(max((x[i] for x in surv),default=0) for i in (0,1)))
print("slice frontier (p, number of surviving q, last q):",
      [(p,len(qs),max(qs)) for p in sorted({s[0] for s in surv})
       if (qs := [q for pp,q,_,_ in surv if pp==p])])
print("small cases (p,q,P,slice upper):", [s for s in surv if s[1] <= 6])
```
