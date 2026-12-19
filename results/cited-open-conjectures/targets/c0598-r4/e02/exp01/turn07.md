```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import defaultdict, Counter
from functools import lru_cache
from time import monotonic
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def code(H,S):
    return sum(((H[a]>>b)&1)<<i for i,(a,b) in enumerate(combinations(S,2)))

one,two = defaultdict(set),defaultdict(set)
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    H = [0]*6
    for a,b in zip(p,p[1:]):
        H[a] |= 1<<b
        H[b] |= 1<<a
    one[code(H,range(5))].add(H[5]&31)
    if H[4]&32:
        two[code(H,range(4))].add((H[4]&15,H[5]&15))

@lru_cache(None)
def lift(S):
    return [sum(1<<v for j,v in enumerate(S) if m&(1<<j)) for m in range(1<<len(S))]

def subgraph(H,V):
    return [sum(((H[a]>>b)&1)<<j for j,b in enumerate(V)) for a in V]

seed = [84898,38469,206218,20052,103336,205905,145578,245845,146453,
        256027,248110,251721,256338,119652,16009,16018,147125,73700]
assert all(not ((s>>v)&1) and all((seed[w]>>v)&1 for w in bits(s)) for v,s in enumerate(seed))
assert all(code(seed,S) not in {code([2,5,10,20,40,16],p) for p in ()} for S in ())
p6codes = {code([2,5,10,20,40,16],p) for p in permutations(range(6))}
assert not any(code(seed,S) in p6codes for S in combinations(range(18),6))

# Prior sound upper bounds for three distinct cycle cops, including cycle
# robber positions encoded as -1-r. Transport them through the dihedral group.
canon = {(0,1,2):[-5,40,56],(0,1,3):[36,52],(0,2,4):[42]}
cyclebound = {}
for k,d in product(range(6),(-1,1)):
    g = [(k+d*v)%6 for v in range(6)]
    for c,T in canon.items():
        cc = tuple(sorted(g[v] for v in c))
        tt = {(-1-g[-1-t]) if t<0 else sum(1<<g[v] for v in bits(t)) for t in T}
        assert cc not in cyclebound or tt==cyclebound[cc]
        cyclebound[cc] = tt
assert len(cyclebound)==20

def pack(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def exterior_masks(H):
    h = len(H)
    valid = np.ones((2,)*h,dtype=bool)
    for S in combinations(range(h),5):
        for m in one.get(code(H,S),()):
            ix = [slice(None)]*h
            for j,v in enumerate(S):
                ix[h-1-v] = (m>>j)&1
            valid[tuple(ix)] = False
    V = np.flatnonzero(valid.ravel())
    return V[(V&63)!=0]

def assess(H, mode):
    # mode 0: exact single-vertex extensions and just the first cop move;
    # mode 1: greatest safety fixed point, all exterior-exterior moves allowed;
    # mode 2: as 1, but reject transitions creating a P6 with four core vertices.
    h = len(H)
    V = exterior_masks(H)
    n = h+len(V)
    full = (1<<n)-1
    ext = full ^ ((1<<h)-1)
    R = [s|(1<<i)|(pack((V&(1<<i))!=0)<<h) for i,s in enumerate(H)]
    R.extend(int(m)|ext for m in V)
    C = list(combinations_with_replacement(range(h),3))
    ix = {c:j for j,c in enumerate(C)}
    W = [full&~(R[a]|R[b]|R[c]) for a,b,c in C]
    dom = [c for c,w in zip(C,W) if not w]
    if dom:
        return "universal domination",dom[0],len(V),0
    typ = [-1-r for r in range(6)]+[H[r]&63 for r in range(6,h)]+[int(m)&63 for m in V]
    for c,T in cyclebound.items():
        W[ix[c]] &= sum(1<<r for r,t in enumerate(typ) if t in T)
    roots = [((0,2,4),6),((1,3,5),7)]
    location = [list(bits(s|(1<<i))) for i,s in enumerate(H)]
    for c,r in roots:
        for dest in product(*(location[v] for v in c)):
            d = tuple(sorted(dest))
            if not (R[r]&W[ix[d]]):
                return "forced start trapped", (c,r,d),len(V),1
    if mode==0:
        return "open",None,len(V),0
    if mode==2:
        for S in combinations(range(h),4):
            bad = two.get(code(H,S),())
            if not bad:
                continue
            L = lift(S)
            Z = V&L[-1]
            group = [pack(Z==m)<<h for m in L]
            for a,b in bad:
                sb = group[b]
                if sb:
                    for x in bits(group[a]):
                        R[x] &= ~sb
        for r in range(h,n):
            R[r] |= 1<<r
    D = [sorted({ix[tuple(sorted(d))] for d in product(*(location[v] for v in c))}) for c in C]
    depth = 0
    while True:
        reply = {}
        for w in set(W):
            if mode==1:
                reply[w] = sum(1<<r for r in range(h) if R[r]&w)
                if w&ext:
                    reply[w] |= ext
                else:
                    for v in bits(w):
                        reply[w] |= R[v]&ext
            else:
                reply[w] = sum(1<<r for r,s in enumerate(R) if s&w)
        B = [reply[w] for w in W]
        U = W[:]
        for i,ds in enumerate(D):
            for d in ds:
                U[i] &= B[d]
        for c,r in roots:
            if not (U[ix[c]]&(1<<r)):
                return "forced start trapped", (c,r),len(V),depth+1
        for c,w in zip(C,U):
            if not w:
                return "winning core placement",c,len(V),depth+1
        if W==U:
            return "open",None,len(V),depth
        W = U
        depth += 1

started = monotonic()
extra = tuple(range(8,18))
@lru_cache(None)
def test(S,mode):
    return assess(subgraph(seed,tuple(range(8))+S),mode)

def run():
    for mode in range(3):
        res = test(extra,mode)
        print("18-vertex seed, all P6-free extensions, relaxation",mode,res,flush=True)
        if res[0]!="open":
            break
    else:
        return
    S = extra
    for v in extra:
        smaller = tuple(x for x in S if x!=v)
        if test(smaller,mode)[0]!="open":
            S = smaller
    print("deletion-minimal obstructed seed subcore: extra indices",S,
          "extra masks modulo 256",[seed[v]&255 for v in S],
          "core adjacency",subgraph(seed,tuple(range(8))+S),
          "obstruction",test(S,mode),flush=True)
    for k in range(min(4,len(S))+1):
        outcomes = Counter()
        ex = None
        for T in combinations(extra,k):
            if monotonic()-started>220:
                print("partial tier",k,"checked",sum(outcomes.values()),dict(outcomes),flush=True)
                return
            z = test(T,mode)
            outcomes[z[0]] += 1
            if z[0]!="open" and ex is None:
                ex = (T,z)
        print("seed subcores with",k,"extra vertices:",dict(outcomes),"first obstruction",ex,flush=True)
run()
```
