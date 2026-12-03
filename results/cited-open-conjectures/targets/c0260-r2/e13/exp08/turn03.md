```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import comb, prod
from hashlib import sha256
from time import monotonic
from pysat.solvers import Solver

# Exhaust a face of the original k=12 pairing problem, still at order 26.
# A subdivided K3,3 is bridged to a 19-cycle. Leave one free incidence
# at each vertex 8,...,25. Every allowed completion is connected, simple,
# cubic, and has a bridge (so does not even have a proper 3-edge-coloring).
K = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)]
core = K + [(0,6),(3,6),(6,7)] + [(v,v+1) for v in range(7,25)] + [(7,25)]
M = [(0,4),(1,3),(2,5)] + [(v,v+1) for v in range(7,25,2)]
assert len(M)==12 and set(M)<=set(core)
assert set(range(26))-{v for e in M for v in e}=={6,25}
assert (6,25) not in core
P = [(i,j) for i in range(18) for j in range(i+2,18)]
B = {p:1<<k for k,p in enumerate(P)}
rev = {b:p for p,b in B.items()}
allpairs = sum(rev)
full = (1<<18)-1

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def branches(mask):
    low = mask & -mask
    i = low.bit_length()-1
    r = mask ^ low
    for b in bits(r & ~((1<<(i+2))-1)):
        j = b.bit_length()-1
        yield B[i,j], r^b

# For each tail mask, rank its legal perfect matchings. For each available
# edge, record the exact bitset of ranks containing that edge.
@cache
def catalog(mask):
    if not mask: return 1,{}
    n, cols = 0,{}
    for e,r in branches(mask):
        t,D = catalog(r)
        if not t: continue
        cols[e] = cols.get(e,0) | (((1<<t)-1)<<n)
        for f,z in D.items(): cols[f] = cols.get(f,0) | (z<<n)
        n += t
    return n,cols

def unrank(mask,k):
    if not mask:
        assert k==0
        return 0
    for e,r in branches(mask):
        n = catalog(r)[0]
        if k<n: return e | unrank(r,k)
        k -= n
    raise AssertionError("invalid rank")

def cells_for(mask,pre):
    if mask.bit_count()==10:
        n = catalog(mask)[0]
        if n: yield pre,mask,(1<<n)-1
    else:
        for e,r in branches(mask): yield from cells_for(r,pre|e)

cells = list(cells_for(full,0))
total = sum(z.bit_count() for _,_,z in cells)
# Independent count: inclusion-exclusion over adjacent pairs on P18.
def df(n): return prod(range(1,n,2))
assert total == sum((-1)**j*comb(18-j,j)*df(18-2*j) for j in range(10))
print("bridged order-26 face:",total,"distinct labeled completions;",
      len(cells),"initial cells",flush=True)

def color(q):
    E = core + [(i+8,j+8) for i,j in q]
    inc = [set() for _ in range(26)]
    for k,(u,v) in enumerate(E): inc[u].add(k); inc[v].add(k)
    assert len(set(E))==39 and all(len(a)==3 for a in inc)
    N = [(inc[u]|inc[v])-{k} for k,(u,v) in enumerate(E)]
    def x(i,c): return 6*i+c+1
    with Solver(name='g4') as s:
        for i in range(len(E)):
            xs = [x(i,c) for c in range(6)]
            s.add_clause(xs)
            for a,b in combinations(xs,2): s.add_clause([-a,-b])
            for j in N[i].union(*(N[h] for h in N[i])):
                if j>=i: continue
                for c in range(0 if j in N[i] else 2,6):
                    s.add_clause([-x(i,c),-x(j,c)])
        # The decision tested is always unrestricted. Only AFTER obtaining
        # a model, look for a witness likely to cover many other pairings.
        if not s.solve(): return None
        pos = set(s.get_model())
        hints = [x(i,0) for i in range(len(core),len(E))]
        hints += [x(E.index((v,v+1)),1) for v in range(8,25,2)]
        favored = s.solve(assumptions=hints)
        if favored: pos = set(s.get_model())
        C = [next(c for c in range(6) if x(i,c) in pos) for i in range(39)]
    labels = [None]*18
    for (i,j),c in zip(q,C[len(core):]): labels[i]=labels[j]=c
    return tuple(C[:len(core)]+labels),favored

def compatibility(w):
    # Reconstruct the fixed incidence labels, not the SAT conflict clauses.
    local = [[] for _ in range(26)]
    for (u,v),c in zip(core,w): local[u].append(c); local[v].append(c)
    labs = w[len(core):]
    for i,c in enumerate(labs): local[i+8].append(c)
    assert len(labs)==18 and all(len(set(a))==len(a)==3 for a in local)
    S = [set(a)-{0,1} for a in local]
    assert all(S[u]&S[v]<={c} for (u,v),c in zip(core,w))
    return sum(b for (i,j),b in B.items()
               if labs[i]==labs[j] and S[i+8]&S[j+8]<={labs[i]})

bank, progress = [], []
favored_n = 0
start = monotonic()
left = total
while cells and monotonic()-start<210:
    pre,mask,live = cells[-1]
    sel = pre | unrank(mask,(live&-live).bit_length()-1)
    q = [rev[b] for b in bits(sel)]
    result = color(q)
    if result is None:
        print("POTENTIAL COUNTEREXAMPLE, not proof-checked: core plus",
              [(i+8,j+8) for i,j in q],flush=True)
        break
    w, favored = result
    good = compatibility(w)
    assert sel&good==sel
    bad = allpairs^good
    survive, tailgood = [],{}
    removed = 0
    for p,m,z in cells:
        if p&bad:
            survive.append((p,m,z))
            continue
        if m not in tailgood:
            n,D = catalog(m)
            blocked = 0
            for b,d in D.items():
                if b&bad: blocked |= d
            tailgood[m] = ((1<<n)-1)^blocked
        hit = z&tailgood[m]
        removed += hit.bit_count()
        if z!=hit: survive.append((p,m,z^hit))
    assert removed>0
    bank.append(w)
    favored_n += favored
    left -= removed
    cells = survive
    if len(bank) in (1,10,50,100,250,500,1000):
        progress.append((len(bank),left))
    if len(bank)==1:
        print("first witness core colors + active incidence labels:",
              ''.join(map(str,w)),"covers",removed,flush=True)
print("checked witnesses",len(bank),"preferred models",favored_n,
      "uncovered",left,"progress (witnesses,uncovered)",progress,
      "bank SHA256",sha256(b''.join(bytes(w) for w in bank)).hexdigest(),flush=True)

if left==0:
    # Independent exhaustion proof: enumerate from the LARGEST remaining
    # vertex (opposite to the catalog ranking), carrying a bitset of
    # surviving witnesses. No catalog, prefix cells, or SAT proof required.
    supporters = [[0]*18 for _ in range(18)]
    for k,w in enumerate(bank):
        for b in bits(compatibility(w)):
            i,j = rev[b]
            supporters[j][i] |= 1<<k
    pairs = {m:[] for m in range(1<<18) if m.bit_count()==2}
    for (i,j),b in B.items(): pairs[(1<<i)|(1<<j)]=[(j,i)]
    @cache
    def splits(m):
        j = m.bit_length()-1
        r = m^(1<<j)
        return [(b.bit_length()-1,r^b) for b in bits(r & ((1<<max(0,j-1))-1))]
    def verify(m,alive):
        if m.bit_count()==2:
            for j,i in pairs[m]:
                assert alive & supporters[j][i], ("uncovered",m)
                return 1
            return 0
        j = m.bit_length()-1
        return sum(verify(r,alive & supporters[j][i]) for i,r in splits(m))
    checked = verify(full,(1<<len(bank))-1)
    assert checked==total
    print("reverse-order proof checked every one of",checked,
          "completions; entire k=12 family NOT exhausted")
```
