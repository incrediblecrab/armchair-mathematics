```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
import numpy as np

# Order-12 residuals containing an induced Petersen graph. This includes
# every fold-reducible order-12 three-cop residual, by the order-11 search.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def ext(A, m):
    n = len(A)
    return tuple(a | (((m >> i) & 1) << n) for i,a in enumerate(A)) + (m,)

def components(A, m):
    while m:
        c = f = m & -m
        while f:
            u = 0
            for i in bits(f):
                u |= A[i]
            f = u & m & ~c
            c |= f
        yield c
        m ^= c

def copwin(A, m):
    while m & (m-1):
        for i in bits(m):
            ni = (A[i] | 1 << i) & m
            if any(not (ni & ~(A[j] | 1 << j)) for j in bits(A[i] & m)):
                m ^= 1 << i
                break
        else:
            return False
    return True

def p6(A):
    def go(x, available, left):
        opts = A[x] & available
        if left == 1:
            return bool(opts)
        return any(go(y, available & ~A[x], left-1) for y in bits(opts))
    return any(go(x, ((1 << len(A))-1) ^ (1 << x), 5) for x in range(len(A)))

# A bit in the result represents an entire possible neighborhood of a new
# vertex x. Delete exactly the masks giving a P6 through x, or through a
# leaf v attached to x when rooted=True. The old graph must be P6-free.
patterns = {4:{}, 5:{}}
for k in (4,5):
    pairs = list(combinations(range(k),2))
    seqs = permutations(range(k)) if k == 4 else permutations(range(6))
    for seq in seqs:
        edges = {tuple(sorted(ij)) for ij in zip(seq,seq[1:])}
        code = sum(1 << j for j,e in enumerate(pairs) if e in edges)
        mask = (1 << seq[0]) if k == 4 else sum(1 << j for j in range(5) if (j,5) in edges)
        patterns[k].setdefault(code,set()).add(mask)

@lru_cache(None)
def tables(n):
    size = 1 << n
    full = (1 << size)-1
    pos = [full // ((1 << (1 << i))+1) << (1 << i) for i in range(n)]
    return full,pos

@lru_cache(None)
def local_bad(n, sub, code):
    full,pos = tables(n)
    out = 0
    for m in patterns[len(sub)][code]:
        b = full
        for j,i in enumerate(sub):
            b &= pos[i] if m >> j & 1 else full ^ pos[i]
        out |= b
    return out

@lru_cache(None)
def subdata(n,k):
    return [(ss,tuple((i,1 << j) for i,j in combinations(ss,2)))
            for ss in combinations(range(n),k)]

def masks(A, rooted=False):
    n = len(A)
    ok = tables(n)[0]
    for k in ((4,5) if rooted else (5,)):
        for ss,pairs in subdata(n,k):
            code = sum(1 << t for t,(i,b) in enumerate(pairs) if A[i] & b)
            if code in patterns[k]:
                ok &= ~local_bad(n,ss,code)
    return ok

# Two mobile cops, with robber confined to H but cops allowed everywhere.
# Ordered placements make the universal simultaneous cop move two successive
# bitwise intersections, one on each coordinate.
def evasion2(A, H):
    n = len(A)
    B = np.array([a | 1 << i for i,a in enumerate(A)],dtype=np.uint16)
    S = np.uint16(H) & ~(B[:,None] | B[None,:])
    if not S.all():
        return False
    N = [list(bits(int(b))) for b in B]
    ix = np.array(sum(N,[]))
    off = np.array([sum(map(len,N[:i])) for i in range(n)])
    def tab(seq):
        a = [0]
        for b in seq:
            a += [int(b) | t for t in a]
        return np.array(a,dtype=np.uint16)
    lo,hi = tab(B[:6]),tab(B[6:])
    while True:
        reach = lo[S & 63] | hi[S >> 6]
        q = np.bitwise_and.reduceat(reach[ix,:],off,axis=0)
        T = S & np.bitwise_and.reduceat(q[:,ix],off,axis=1)
        if not T.all():
            return False
        if np.array_equal(T,S):
            return True
        S = T

L = list(combinations(range(5),2))
P = tuple(sum(1 << j for j,b in enumerate(L) if set(a).isdisjoint(b)) for a in L)
group = []
for pi in permutations(range(5)):
    t = [0]
    for u,v in L:
        b = 1 << L.index(tuple(sorted((pi[u],pi[v]))))
        t += [a | b for a in t]
    group.append(t)
rep = [min(t[m] for t in group) for m in range(1024)]
first = masks(P)
assert all(bool(first >> m & 1) == (not p6(ext(P,m))) for m in range(1024))
assert (masks(P,True) & ~1).bit_count() == 261
assert evasion2(P,1023)

summary, attachments, degree_summary = Counter(), Counter(), Counter()
survivors, hardcores = [], []
for a in sorted(set(rep)):
    if not (first >> a & 1):
        continue
    stab = [t for t in group if t[a] == a]
    A = ext(P,a)
    second = masks(A)
    for b in range(1024):
        # Canonical unordered pair of masks under S5; the edge between
        # the two new vertices is independent of swapping their labels.
        if rep[b] < a or b != min(t[b] for t in stab):
            continue
        if rep[b] == a and min(t[a] for t in group if t[b] == a) < b:
            continue
        for q in (0,1):
            if (not a and not b) or ((not a or not b) and not q):
                continue
            z = b | (q << 10)
            if not (second >> z & 1):
                continue
            G = ext(A,z)
            summary["connected P6-free marked core orbits"] += 1
            if not evasion2(G,4095):
                continue
            assert not p6(G)
            hardcores.append((a,b,q))
            summary["two-cop evasion covers every opening"] += 1
            ok = masks(G,True) & ~1
            hardest = 0
            for m in bits(ok):
                attachments["compatible nonempty labeled masks"] += 1
                J = 4095 ^ m
                if all(copwin(G,c) for c in components(G,J)):
                    attachments["stationary x suffices"] += 1
                    continue
                hardest = max(hardest,1)
                if not evasion2(ext(G,m),4095):
                    attachments["two mobile cops suffice in H+x"] += 1
                    continue
                hardest = 2
                assert not p6(ext(ext(G,m),1 << 12))
                mindeg = max(1+m.bit_count(), max(ai.bit_count()+((m>>i)&1)
                                                    for i,ai in enumerate(G)))
                degree_summary[mindeg] += 1
                survivors.append((a,b,q,m,mindeg))
            summary[("hardest attachment stage",hardest)] += 1
print("Order-12 Petersen-containing residuals, up to marked S5 x S2:",dict(summary))
print("Explicit three-or-more-cop cores (Petersen masks a,b, edge q):",hardcores)
print("Attachment counts across marked representatives:",dict(attachments))
print("Unresolved by minimum possible ambient maximum degree:",dict(sorted(degree_summary.items())))
print("Unresolved (a,b,q,x-mask,minimum possible Delta):",len(survivors),survivors[:80])
```
