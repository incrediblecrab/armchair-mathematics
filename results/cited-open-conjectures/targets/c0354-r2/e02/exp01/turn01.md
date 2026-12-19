```python
from itertools import product, combinations_with_replacement
from functools import cache
from math import comb, prod
from collections import Counter
from time import monotonic
import sys
import numpy as np

sys.setrecursionlimit(10000)
start = monotonic()

@cache
def tail(d, h):
    return sum(comb(d, j) for j in range(h, d + 1))

def factor(d, t):
    e = d - (d - t) % 2
    return (1 << (d - e)) * tail(e, (e + t) // 2)

def splits(n, p, q):
    return [(a, factor(a, p) * factor(n-a, q)) for a in range(p, n-q+1)]

pairs = list(combinations_with_replacement(range(2, 7), 2))
M = {}
print("Benchmark columns (p,q):", pairs)
for n in range(14, 27):
    for p, q in pairs:
        m = max(v for _, v in splits(n, p, q))
        assert m == max((1 << (n-a-b)) * tail(a, (a+p)//2) * tail(b, (b+q)//2)
                        for a in range(p, n-q+1, 2) for b in range(q, n-a+1, 2))
        M[n,p,q] = m
    print(n, [M[n,p,q] for p,q in pairs])

@cache
def layouts(n, k, free):
    out = []
    def parts(left, prefix):
        slots = k - len(prefix)
        lo = prefix[-1] if prefix else 1
        if slots == 1:
            if left >= lo:
                yield prefix + (left,)
        else:
            for j in range(lo, left//slots + 1):
                yield from parts(left-j, prefix+(j,))
    for d in parts(n, ()):
        full = (1 << k) - 1
        sizes = [sum(v for i,v in enumerate(d) if s >> i & 1) for s in range(full+1)]
        choices = []
        for f in range(full):
            if sizes[f] != free:
                continue
            active = full ^ f
            a = (active-1) & active
            while a:
                b = active ^ a
                choices.append((sizes[a], sizes[b], a, b))
                a = (a-1) & active
        if choices:
            out.append((d, choices))
    return out

def pick(n, p, q, k):
    free = (n-p-q) % 2
    best = None
    for d, choices in layouts(n, k, free):
        vals = sorted(((1 << free) * tail(a, (a+p)//2) * tail(b, (b+q)//2)
                       for a,b,i,j in choices if a >= p and b >= q
                       and (a-p)%2 == (b-q)%2 == 0 and (p != q or i < j)), reverse=True)
        if not vals:
            continue
        key = tuple((vals+[0]*3)[:3]) + (-prod(t+1 for t in d),)
        if best is None or key > best[0]:
            best = (key, d)
    assert best is not None and best[0][0] == M[n,p,q]
    return best[1]

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def graph(d, p, q):
    X = np.array(list(product(*(range(t+1) for t in d))), dtype=np.int16)
    z = 2*X - d
    X = X[(z.clip(min=0).sum(1) >= p) & ((-z).clip(min=0).sum(1) >= q)]
    rows = sorted((tuple(map(int, x)) for x in X),
                  key=lambda x: -prod(comb(t,i) for t,i in zip(d,x)))
    W = [prod(comb(t,i) for t,i in zip(d,x)) for x in rows]
    if not W:
        return rows, W, []
    X = np.array(rows, dtype=np.int16)
    N = len(W)
    ones, zeros = [0]*N, [0]*N
    for s in range(1, 1 << len(d)):
        ix = list(bits(s))
        h = sum(d[i] for i in ix)
        ranks = X[:,ix].sum(1)
        eq = [int.from_bytes(np.packbits(ranks == t, bitorder="little").tobytes(), "little")
              for t in range(h+1)]
        ge, le = [0]*(h+2), [0]*(h+1)
        for t in range(h,-1,-1):
            ge[t] = ge[t+1] | eq[t]
        acc = 0
        for t,v in enumerate(eq):
            acc |= v
            le[t] = acc
        plus = [ge[min(h+1, h+p-t)] for t in range(h+1)]
        minus = [le[h-q-t] if h-q-t >= 0 else 0 for t in range(h+1)]
        for i,t in enumerate(ranks.tolist()):
            ones[i] |= plus[t]
            zeros[i] |= minus[t]
    A = [u & v for u,v in zip(ones,zeros)]  # closed compatibility neighborhoods
    assert all(a >> i & 1 for i,a in enumerate(A))
    return rows,W,A

class Expired(Exception):
    pass

def decide(W, A, target, seconds):
    deadline = monotonic() + seconds
    N = len(W)
    full = (1 << N)-1
    bad = [full ^ a for a in A]
    planes = [sum(1 << i for i,w in enumerate(W) if w >> j & 1)
              for j in range(max(W, default=0).bit_length())]
    def weight(S):
        return sum((S & b).bit_count() << j for j,b in enumerate(planes))
    nodes = 0
    def dfs(S, need, chosen):
        nonlocal nodes
        nodes += 1
        if nodes % 32 == 1 and monotonic() >= deadline:
            raise Expired
        if need <= 0:
            return chosen
        if weight(S) < need:
            return None
        force, pivot, few = 0, -1, N+1
        for v in bits(S):
            deg = (S & bad[v]).bit_count()
            if deg == 0:
                force |= 1 << v
            elif deg < few:
                pivot, few = v, deg
        S ^= force
        chosen |= force
        need -= weight(force)
        if need <= 0:
            return chosen
        if not S:
            return None
        options = S & (bad[pivot] | (1 << pivot))

        # Each color is pairwise incompatible. A clique takes at most its
        # heaviest vertex. Removing colors of total bound < need leaves
        # a set that every winning clique must hit.
        rest, budget = S, need-1
        while rest:
            v = (rest & -rest).bit_length()-1
            if W[v] > budget:
                break
            budget -= W[v]
            avail = rest
            while avail:
                b = avail & -avail
                i = b.bit_length()-1
                rest ^= b
                avail &= bad[i]
        if not rest:
            return None
        if rest.bit_count() < options.bit_count():
            options = rest
        # Otherwise branch on the pivot or one of its conflicts: any
        # winning clique extends to a maximal clique hitting these options.
        for v in bits(options):
            b = 1 << v
            S ^= b
            ans = dfs(S & A[v], need-W[v], chosen | b)
            if ans is not None:
                return ans
        return None

    try:
        # Distinct connected components cannot occur in the same clique.
        left = full
        while left:
            frontier = left & -left
            comp = frontier
            while frontier:
                nxt = 0
                for v in bits(frontier):
                    nxt |= A[v]
                frontier = nxt & ~comp
                comp |= frontier
            left ^= comp
            if weight(comp) >= target:
                ans = dfs(comp, target, 0)
                if ans is not None:
                    return "WIN", list(bits(ans)), nodes
        return "exhausted", [], nodes
    except Expired:
        return "timeout", [], nodes

def certify(n,p,q,d,L):
    w = sum(prod(comb(t,i) for t,i in zip(d,x)) for x in L)
    a = min(sum(max(0,i+j-t) for i,j,t in zip(x,y,d))
            for x,y in combinations_with_replacement(L,2))
    b = min(sum(max(0,t-i-j) for i,j,t in zip(x,y,d))
            for x,y in combinations_with_replacement(L,2))
    allsplits = splits(n,p,q)
    assert len(set(L)) == len(L) and a >= p and b >= q and w > max(v for _,v in allsplits)
    print("CERTIFICATE", (n,p,q), d, sorted(L), "weight/minima", (w,a,b),
          "all (intersection dimension, product size)", allsplits, flush=True)

counts = Counter()
samples = {}
unresolved = []
attempted = 0
for n in (14,20,26,16,22,24,18,15,21,25,17,23,19):
    for p,q in pairs:
        for k in (3,4):
            if monotonic()-start > 260:
                break
            d = pick(n,p,q,k)
            rows,W,A = graph(d,p,q)
            state,I,nodes = decide(W,A,M[n,p,q]+1,0.24 if k == 3 else 0.36)
            attempted += 1
            counts[n,k,state] += 1
            sample = (n,p,q,d,M[n,p,q],len(rows),nodes)
            old = samples.get((k,state))
            if old is None or nodes > old[-1]:
                samples[k,state] = sample
            if state == "timeout":
                unresolved.append((n,p,q,d))
            if state == "WIN":
                certify(n,p,q,d,[rows[i] for i in I])
                raise SystemExit
        if monotonic()-start > 260:
            break
    print("n", n, "(exhausted,timeout) for k=3,4:",
          [(counts[n,k,"exhausted"],counts[n,k,"timeout"]) for k in (3,4)], flush=True)
    if monotonic()-start > 260:
        break
print("Attempted", attempted, "exhausted", attempted-len(unresolved),
      "timeout", len(unresolved), "unattempted", 390-attempted)
print("Examples (n,p,q,blocks,M,eligible profiles,nodes):", samples)
print("First 18 timeouts:", unresolved[:18])
```
