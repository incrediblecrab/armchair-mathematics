```python
from itertools import combinations
from collections import defaultdict, Counter
from math import gcd, isqrt
from fractions import Fraction
from array import array
from pathlib import Path
import gzip, json, tempfile
import numpy as np

def loadcat():
    for path in sorted(Path(".").glob("shifted_product_56_*.json.gz")):
        with gzip.open(path, "rt") as f:
            data = json.load(f)
        if "triples" in data and "rect" in data:
            return data
    raise FileNotFoundError("Turn 1 catalog missing")

cat = loadcat()
def mask(S):
    return sum(1 << int(i) for i in S)
def bits(m):
    while m:
        v = m & -m
        yield v.bit_length()-1
        m ^= v
def rev(S):
    return tuple(S[-1]-i for i in reversed(S))
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

unknown = {(0,1,2,6,10),(0,3,5,6,10),(0,2,4,5,11),
           (0,2,5,7,11),(0,1,5,8,11),(0,1,6,8,11)}
unknown |= {rev(s) for s in unknown}
shapes = {tuple(s) for s,v in cat["rect"]}
shapes |= {(0,1,50,51),(0,1,26,27),(0,1,25,26)}
shapes |= {(0,)+s for s in combinations(range(1,12),4)
           if gcd(*s) == 1 and (0,)+s not in unknown}
shapes |= {(0,13,24,33,49),(0,1,2,51,53,54),(0,1,3,51,52,54),
           (0,1,15,38,52,53)}
shapes |= {rev(s) for s in shapes}
edges = set()
for s in shapes:
    for d in range(1,55//s[-1]+1):
        m = mask(d*i for i in s)
        edges.update(m << j for j in range(56-d*s[-1]))

# In a stride-d subprogression, gcd(first term, d*q) divides d
# when the original progression is primitive. Square-factor removal
# thus leaves |step| >= |q|. Table 2 applies also in these windows.
# Include windows clipped by 0 or 55; they can be padded externally.
window = {}
for length,cap in [(4,3),(10,4),(12,5),(15,5),(22,6),
                   (26,7),(35,8),(40,9),(51,10),(52,11)]:
    for d in range(1,55//cap+1):
        for r in range(d):
            seq = tuple(range(r,56,d))
            for j in range(max(1,len(seq)-length+1)):
                w = mask(seq[j:j+length])
                if w.bit_count() > cap:
                    window[w] = min(window.get(w,cap),cap)

inside = mask(range(5,51))
def enumerate_masks(fixed):
    # A branch acquires a forbidden hyperedge precisely when it takes
    # its largest vertex. Therefore delete that vertex as soon as its
    # penultimate vertex is selected and its earlier vertices are present.
    A = inside
    E = set()
    for e in edges:
        if e & ~(fixed|inside):
            continue
        t = e & inside
        if not t:
            return array("Q")
        if t & (t-1):
            E.add(t)
        else:
            A &= ~t
    C = {}
    for w,cap in window.items():
        limit = cap-(fixed&w).bit_count()
        t = w & A
        if limit < 0:
            return array("Q")
        if limit == 0:
            A &= ~t
        elif limit < t.bit_count():
            C[t] = min(C.get(t,limit),limit)
    unconditional = [0]*56
    hyper = [defaultdict(int) for i in range(56)]
    cardinal = [defaultdict(int) for i in range(56)]
    for e in E:
        if e & ~A:
            continue
        last = 1 << (e.bit_length()-1)
        prev = e ^ last
        i = prev.bit_length()-1
        early = prev ^ (1 << i)
        if early:
            hyper[i][early] |= last
        else:
            unconditional[i] |= last
    for t,limit in C.items():
        t &= A
        if t.bit_count() <= limit:
            continue
        for i in bits(t):
            lo = t & ((1 << i)-1)
            hi = t & ~((2 << i)-1)
            if hi and lo.bit_count() >= limit-1:
                if limit == 1:
                    unconditional[i] |= hi
                else:
                    cardinal[i][lo,limit-1] |= hi
    H = [list(v.items()) for v in hyper]
    C = [[(lo,k,hi) for (lo,k),hi in v.items()] for v in cardinal]
    out = array("Q")
    def dfs(P,A,k):
        if k == 1:
            while A:
                v = A & -A
                out.append(fixed|P|v)
                A ^= v
            return
        while A.bit_count() >= k:
            v = A & -A
            A ^= v
            i = v.bit_length()-1
            rest = A & ~unconditional[i]
            for lo,hi in H[i]:
                if P & lo == lo:
                    rest &= ~hi
            for lo,n,hi in C[i]:
                if (P & lo).bit_count() >= n:
                    rest &= ~hi
            if rest.bit_count() >= k-1:
                dfs(P|v,rest,k-1)
    dfs(0,A,13-fixed.bit_count())
    return out

trip = []
for S,pp,H,B,U,T,m,g,xs in cat["triples"]:
    S,T = tuple(S),tuple(T)
    x = Fraction(-H,B)
    p,d = x.as_integer_ratio()
    a,q = (p*p,p*d) if p else (0,55)
    singular_ok = all(sq(a+q*i) for i in (0,55,*S))
    assert not singular_ok and xs in (None,[])
    trip.append((mask(S),min(T,rev(T)),xs == []))

coverage = Counter()
coverage_dead = Counter()
stats = Counter()
outpath = Path(tempfile.mkdtemp(prefix="sp56_masks_",dir="."))
for idx,(L,R,S) in enumerate(cat["boundary"]):
    f = mask(S)
    raw = enumerate_masks(f)
    M = np.frombuffer(raw,dtype=np.uint64)
    assert len(set(raw)) == len(raw)
    for v in raw[:25]:
        assert v.bit_count() == 13 and v&f == f
        assert not any(v&e == e for e in edges)
        assert all((v&w).bit_count() <= n for w,n in window.items())
    byshape = {}
    dead = np.zeros(len(M),dtype=bool)
    for s,t,excluded in trip:
        if s & ~(inside|f):
            continue
        hit = (M & np.uint64(s)) == np.uint64(s)
        if not hit.any():
            continue
        if t not in byshape:
            byshape[t] = hit
        else:
            byshape[t] |= hit
        if excluded:
            dead |= hit
    anyhit = np.zeros(len(M),dtype=bool)
    for t,h in byshape.items():
        anyhit |= h
        coverage[t] += int((h & ~dead).sum())
        coverage_dead[t] += int((h & dead).sum())
    live = M[~dead]
    np.save(outpath / f"case{idx}.npy",live,allow_pickle=False)
    row = (len(M),int(anyhit.sum()),int(dead.sum()),
           int((anyhit & ~dead).sum()),int((~anyhit).sum()))
    print("case",idx,L,R,"old-sieve / any triple / excluded / unresolved triple only / no triple:",row,flush=True)
    stats.update(dict(zip(("old","any","excluded","unknown_only","none"),row)))

print("totals (one boundary orientation; interiors not reflection-quotiented):",dict(stats))
print("highest unique-mask coverage on remaining masks:",[(s,n) for s,n in coverage.most_common(20) if n])
print("highest coverage on masks removed by a complete list:",coverage_dead.most_common(10))
print("remaining mask arrays:",outpath)
```
