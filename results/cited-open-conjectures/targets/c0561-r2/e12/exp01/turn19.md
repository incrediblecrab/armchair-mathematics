```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

# Exactly one missing pair, forbidden trace 00 (11 by complementation).
# Disjoint orbit branching: after testing completions using a point of
# an orbit, remove the entire orbit before testing the next branch.
def bits(A):
    return sum(1 << x for x in A)
def elems(B):
    while B:
        b = B & -B
        B -= b
        yield b.bit_length()-1
def subs(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s

V = list(range(128,512))
U = bits(V)
v = np.array(V,dtype=np.int16)
G = csr_matrix(((v[:,None]&v[None,:])==v[:,None]) & (v[:,None]!=v[None,:]))
comp = {x:bits(y for y in V if (x&y) in (x,y)) for x in V}
rank = [bits(x for x in V if x.bit_count()==k) for k in range(10)]
one = [bits(x for x in V if x>>i&1) for i in range(9)]
swaps = [(i,j,one[i]&~one[j],one[j]&~one[i],(1<<j)-(1<<i))
         for i in range(9) for j in range(i+1,9) if (i<7)==(j<7)]
probes = [(k,tuple(bits(x for x in V if x&s==t) for t in subs(s)),
           (1<<s)|(1<<(511^s))) for s in range(512) if (k:=s.bit_count()) in (3,4)]
need = {4:(5,6,6,7,7,7,9,15,23),5:(4,4,5,5,5,5,5,6,6)}

@lru_cache(maxsize=16000)
def cover(P):
    X = list(elems(P))
    if not X:
        return ()
    I = np.array(X)-128
    match = maximum_bipartite_matching(G[I][:,I],perm_type="column")
    chains = []
    for i in set(range(len(X)))-set(match):
        c = d = 0
        while i>=0:
            x = X[i]
            c |= 1<<x
            d = comp[x] if not d and c==(1<<x) else d&comp[x]
            i = match[i]
        chains.append((c,d))
    return tuple(chains)

def admissible(chains,slack,P):
    # Forcing x deletes each chain wholly comparable with x. Use one
    # bit-parallel counter per candidate, pruning when slack is exceeded.
    plane = []
    for chain,d in chains:
        w = d&P
        i = 0
        while w:
            if i==len(plane):
                plane.append(w)
                break
            a = plane[i]
            plane[i] ^= w
            w &= a
            i += 1
    if slack >= 1<<len(plane):
        return P
    eq = P
    gt = 0
    for i in reversed(range(len(plane))):
        if slack>>i&1:
            eq &= plane[i]
        else:
            gt |= eq&plane[i]
            eq &= ~plane[i]
    return P&~gt

@lru_cache(maxsize=4096)
def orbit_masks(part):
    O = defaultdict(int)
    for x in V:
        O[tuple((x&m).bit_count() for m in part)] |= 1<<x
    return tuple(O.values())

def orbits(F,P):
    part = [1<<i for i in range(9)]
    for i,j,low,high,delta in swaps:
        if part[i]==part[j]:
            continue
        if any(((x>>i)^(x>>j))&1 for x in F):
            continue
        if ((P&low)<<delta)!=(P&high):
            continue
        joined = part[i]|part[j]
        for t in elems(joined):
            part[t] = joined
    return orbit_masks(tuple(sorted(set(part))))

def margin(fix,L,n):
    full = fix|L
    h = full.bit_count()-n
    den = lcm(*range(1,h+1)) if h else 1
    base = 756+63*35-84*n
    loads = Counter()
    for k,cs,am in probes:
        if not all(c&full for c in cs):
            continue
        groups = [(cs,48 if k==3 else 14)]
        if k==4 and full&am:
            groups.append((cs+(am,),14))
        for cells,w in groups:
            base += w
            E = sorted({c&L for c in cells if not c&fix and (c&L).bit_count()<=h},
                       key=int.bit_count)
            minimal = []
            for e in E:
                if all(e&z!=z for z in minimal):
                    minimal.append(e)
                    q = w*den//e.bit_count()
                    for x in elems(e):
                        loads[x] += q
    return base-sum(sorted(loads.values(),reverse=True)[:h])//den

def run(lo,hi,limit):
    start = monotonic()
    ct = Counter()
    unresolved = Counter()
    examples = {}
    worst = {}
    def visit(F,fix,P):
        ct["nodes"] += 1
        if ct["nodes"]%128==0 and monotonic()-start>limit:
            raise TimeoutError
        f = len(F)
        if f+P.bit_count()<lo:
            return
        C = cover(P)
        w = f+len(C)
        if w<lo:
            return
        ct["width survivors"] += 1
        r = max(range(10),key=lambda j:(P&rank[j]).bit_count())
        L = P&rank[r]
        off = (fix&~rank[r]).bit_count()
        for n in range(lo,min(hi,f+L.bit_count())+1):
            if r in need and off<need[r][n-86]:
                ct["closed by rank prerequisite"] += 1
            else:
                z = margin(fix,L,n)
                ct["evaluated containers"] += 1
                worst[n] = min(z,worst.get(n,z))
                if z<0:
                    unresolved[n] += 1
                    examples.setdefault(n,(F,r,L.bit_count(),z))
        A = admissible(C,w+1-lo,P&~L)
        if not A:
            return
        # The matching's chain cover itself need not be symmetric. An
        # orbit disjoint from A is impossible; an orbit meeting A must
        # be tested in full before removing it.
        branches = []
        for O in orbits(F,P):
            if O&A:
                B = O&P
                x = next(elems(O&A))
                assert not B&L
                branches.append((B.bit_count(),(comp[x]&P).bit_count(),x,B))
        branches.sort(reverse=True)
        for size,_,x,O in branches:
            if f+sum(bool(c&P) for c,d in C)<lo:
                break
            visit(F+(x,),fix|(1<<x),P&~comp[x])
            P &= ~O
    complete = True
    try:
        visit((),0,U)
    except TimeoutError:
        complete = False
    print("00 / sizes / complete / seconds", (lo,hi),complete,round(monotonic()-start,1),
          "counts",dict(ct),"minimum evaluated scaled margin",worst,
          "uncertified",dict(unresolved),"first examples",examples,flush=True)

for lo,hi,budget in [(93,93,62),(92,92,60),(90,91,78),(86,89,65)]:
    run(lo,hi,budget)
```
