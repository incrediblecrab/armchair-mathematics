```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import time

# Generate saturations on 9--11 cells, retaining nonmaximal bases via
# the deletion-robust Gram majorant, not via monotonicity of s+.
# Delete a MINIMUM-degree vertex x of a saturation H and saturate H-x
# to G. Every inserted edge has both ends in S=N(x): its K4 witness
# in H used x. Moreover G[S] must lose a minimal triangle transversal
# to recover H[S]: every inserted edge already completes a triangle in
# H[S]. This yields bounded-size extensions (|S| <= floor(2|H|/3)).
start = time.monotonic()
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def twins(A):
    groups = {}
    for i,a in enumerate(A):
        groups.setdefault(a,[]).append(i)
    return list(groups.values())

def compress(A):
    cl = twins(A)
    return tuple(sum(((A[c[0]]>>d[0])&1)<<j for j,d in enumerate(cl)) for c in cl), tuple(map(len,cl))

def canonical(B,w):
    # Individualize/refine the twin quotient with multiplicities as
    # vertex colors. Canonical encoding also supplies an explicit base.
    n = len(B)
    def refine(P):
        while True:
            masks = [sum(1<<j for j in c) for c in P]
            Q = []
            for c in P:
                blocks = defaultdict(list)
                for i in c:
                    blocks[tuple((B[i]&m).bit_count() for m in masks)].append(i)
                Q.extend(tuple(blocks[k]) for k in sorted(blocks))
            if len(Q)==len(P):
                return Q
            P = Q
    def rec(P):
        P = refine(P)
        c = min((c for c in P if len(c)>1),key=len,default=None)
        if c is None:
            pi = [v[0] for v in P]
            a = tuple(sum(((B[i]>>j)&1)<<k for k,j in enumerate(pi)) for i in pi)
            return tuple(w[i] for i in pi),a
        j = P.index(c)
        return min(rec(P[:j]+[(i,),tuple(v for v in c if i!=v)]+P[j+1:]) for i in c)
    blocks = defaultdict(list)
    for i in range(n):
        blocks[(w[i],B[i].bit_count())].append(i)
    return rec([tuple(blocks[k]) for k in sorted(blocks)])

def g6(A):
    b = [A[i]>>j&1 for i in range(len(A)) for j in range(i)]
    b += [0]*((-len(b))%6)
    return chr(63+len(A))+''.join(chr(63+sum(b[i+j]<<(5-j) for j in range(6)))
                                     for i in range(0,len(b),6))

def hasedge(A,S):
    return any(A[i]&S for i in bits(S))

def saturated(A):
    allv = (1<<len(A))-1
    return all(hasedge(A,a&A[j]) for i,a in enumerate(A)
               for j in bits(allv & ~a & ~((2<<i)-1)))

def colorable(A):
    def go(left,c):
        if not left:
            return True
        i = max(bits(left),key=lambda j:(sum(bool(a&A[j]) for a in c),A[j].bit_count()))
        for k,a in enumerate(c):
            if a&A[i]:
                continue
            if go(left^(1<<i),c[:k]+(a|(1<<i),)+c[k+1:]):
                return True
            if not a:
                break
        return False
    return go((1<<len(A))-1,(0,0,0))

def extensions(A):
    n = len(A)
    classes = twins(A)
    lower = [max((j for j in c if j<i),default=-1) for i in range(n)
             for c in classes if i in c]
    edges = [(i,j) for i in range(n) for j in bits(A[i]) if j>i]
    ei = {e:k for k,e in enumerate(edges)}
    tris = []
    for i,j in edges:
        for k in bits(A[i]&A[j]&~((2<<j)-1)):
            tris.append(((1<<i)|(1<<j)|(1<<k),
                         (1<<ei[i,j])|(1<<ei[i,k])|(1<<ei[j,k])))
    for S in range(1<<n):
        d = S.bit_count()
        if 3*d>2*(n+1):
            continue
        if any(lower[i]>=0 and not (S>>lower[i]&1) for i in bits(S)):
            continue
        if any(a.bit_count()+(S>>i&1)<d for i,a in enumerate(A)):
            continue
        tr = [t for v,t in tris if S&v==v]
        # Incremental minimal hitting sets of the triangles of G[S].
        hit = {0}
        for t in tr:
            keep = {h for h in hit if h&t}
            candidates = {h|(1<<i) for h in hit if not h&t for i in bits(t)}
            hit = keep | {h for h in candidates if not any((h&k)==k for k in keep)}
        for h in hit:
            b = [a|((S>>i&1)<<n) for i,a in enumerate(A)]+[S]
            for k in bits(h):
                i,j = edges[k]
                b[i] ^= 1<<j
                b[j] ^= 1<<i
            if min(a.bit_count() for a in b)<d or not saturated(b):
                continue
            yield tuple(b)

current = [(0,)]
for n in range(2,12):
    bykey = {}
    raw = set()
    finished = True
    for A in current:
        if time.monotonic()-start>258:
            finished = False
            break
        for b in extensions(A):
            if b in raw:
                continue
            raw.add(b)
            B,w = compress(b)
            key = canonical(B,w)
            if key not in bykey:
                bykey[key] = b
    current = list(bykey.values())
    hard = [b for b in current if not colorable(b)]
    reduced = {}
    for b in hard:
        B,w = compress(b)
        _,C = canonical(B,(1,)*len(B))
        reduced[C] = g6(C)
    full = sorted(s for c,s in reduced.items() if len(c)==n)
    print("order",n,"exhaustive",finished,"saturations",len(current),
          "non-3-colorable",len(hard),"hard cores by size",
          sorted(Counter(map(len,reduced)).items()),flush=True)
    if n>=8:
        print("new hard twin-free cores, graph6:",repr(full),flush=True)
    if n==8:
        assert len(current)==13 and len(hard)==8
    if not finished:
        break
```
