```python
from itertools import permutations, combinations
from functools import lru_cache
from math import gcd
from time import monotonic
import numpy as np
import networkx as nx

def rot(b, t, n):
    return ((b << t) | (b >> (n-t))) & ((1 << n)-1)

def pts(b, n):
    return tuple(i for i in range(n) if b >> i & 1)

def reps(n):
    seen = set()
    for b in range(1, 1 << n):
        if b in seen or not 4 <= b.bit_count() < n:
            continue
        for a in range(1, n):
            if gcd(a, n) == 1:
                c = sum(1 << (a*i % n) for i in pts(b, n))
                seen.update(rot(c, t, n) for t in range(n))
        yield b

designs = sorted({
    tuple(sorted(sum(1 << p[(j+d) % 7] for d in (0, 1, 3)) for j in range(7)))
    for p in permutations(range(7))
})
assert len(designs) == 30
eligible = [tuple(s for s in range(128) if any(s & l == l for l in lines))
            for lines in designs]
assert all(all(x & y for x in A for y in A) for A in eligible)
envelope = tuple(s for s in range(128) if s.bit_count() >= 3)
order = sorted(envelope, key=lambda s: (-s.bit_count(), s))
neighbors = {s: sorted((r for r in range(128) if not r & s),
                       key=lambda r: (-r.bit_count(), r)) for s in order}

def greedy(L, R):
    # Every unit sent is an actual flow. Failure merely triggers an exact cut.
    residual = list(R)
    for s in order:
        need = L[s]
        if need:
            for r in neighbors[s]:
                v = min(need, residual[r])
                residual[r] -= v
                need -= v
                if not need:
                    break
            if need:
                return False
    return True

@lru_cache(maxsize=4096)
def exact(n, L, R):
    g = nx.DiGraph()
    source, sink = 256, 257
    g.add_nodes_from((source, sink))
    for j, v in enumerate(R):
        if v:
            g.add_edge(128+j, sink, capacity=v)
    for i, v in enumerate(L):
        if v:
            g.add_edge(source, i, capacity=v)
            for j in neighbors[i]:
                if R[j]:
                    g.add_edge(i, 128+j, capacity=(1 << n)+1)
    val, (side, _) = nx.minimum_cut(g, source, sink)
    X = tuple(i for i in range(128) if L[i] and i in side)
    D = tuple(j for j in range(128) if R[j] and any(not j & i for i in X))
    gain = sum(L[i] for i in X)-sum(R[j] for j in D)
    assert gain == sum(L)-val >= 0
    return gain, X, D

def embedding(W):
    a = np.zeros((len(W), 1), dtype=np.int64)
    for t in np.array(W, dtype=np.int64).T:
        a = np.concatenate((a, a + (1 << t[:, None])), axis=1)
    return a

def weights(n, b, bc, emb):
    u = np.zeros(1 << n, dtype=np.int64)
    for i in range(n):
        h = 1 << i
        u[h:2*h] = u[:h] | rot(b, i, n)
    w = (1 << (n-bc[u]))[emb]
    for i in range(8):
        h = 1 << i
        v = w.reshape(len(emb), -1, 2*h)
        v[:, :, :h] -= v[:, :, h:]
    assert np.all(w >= 0) and np.all(w.sum(1) == 1 << n)
    assert np.all(w[:, 1::2].sum(1) == 1 << (n-b.bit_count()))
    return w

def certify_positive(n, b, W, d, w, X, D, gain):
    copies = [rot(b, t, n) for t in W]
    hist = [0]*256
    for s in range(1 << n):
        sig = sum(1 << i for i, c in enumerate(copies) if s & c == c)
        hist[sig] += 1
    assert hist == list(w)
    accepted = sorted([2*i for i in X] +
                      [2*j+1 for j in range(128) if hist[2*j+1] and j not in D])
    assert all(x & y for x in accepted for y in accepted)
    size = sum(hist[i] for i in accepted)
    assert size == (1 << (n-b.bit_count())) + gain
    print("POSITIVE", n, "B", pts(b,n), "W", W, "Fano line masks", designs[d],
          "accepted (eight-bit mask,weight)", [(i,hist[i]) for i in accepted],
          "size", size, "star", size-gain, flush=True)

def example():
    n = 14
    b = sum(1 << i for i in range(0,n,2)) | 2
    W = (0,2,4,6,8,10,12,1)
    bc = np.array([s.bit_count() for s in range(1 << n)])
    w = weights(n, b, bc, embedding([W]))[0]
    A = set(eligible[0])
    L = tuple(int(w[2*i]) if i in A else 0 for i in range(128))
    R = tuple(map(int,w[1::2]))
    take = tuple(i for i,v in enumerate(L) if v)
    drop = tuple(j for j,v in enumerate(R) if v and any(not i & j for i in take))
    optimum = exact(n, L, R)[0]
    print("Explicit Fano comparison: n", n, "B", pts(b,n), "W", W,
          "satellite line masks", designs[0], "star", sum(R),
          "take-all adds", sum(L), "take-all deletes", sum(R[j] for j in drop),
          "optimal gain", optimum, flush=True)

def search():
    start = monotonic()
    E = np.array(envelope)
    for n in range(8,15):
        W = [(0,) + z for z in combinations(range(1,n),7)]
        emb = embedding(W)
        bc = np.array([s.bit_count() for s in range(1 << n)])
        total_reps = list(reps(n))
        checked = nonempty = beyond_single = beyond_envelope_greedy = exact_designs = 0
        for b in total_reps:
            if n == 14 and monotonic()-start > 215:
                break
            w = weights(n,b,bc,emb)
            raw, right = w[:,::2], w[:,1::2]
            mass = raw[:,E].sum(1)
            nonempty += int(np.count_nonzero(mass))
            unresolved = np.flatnonzero(mass > right[:,0])
            beyond_single += len(unresolved)
            for z in unresolved:
                R = tuple(map(int,right[z]))
                L0 = tuple(int(v) if i.bit_count() >= 3 else 0
                           for i,v in enumerate(raw[z]))
                if greedy(L0,R):
                    continue
                beyond_envelope_greedy += 1
                # A cut on the envelope is a simultaneous certificate for all
                # thirty Fano labelings if it saturates every source edge.
                if exact(n,L0,R)[0] == 0:
                    continue
                for d,A in enumerate(eligible):
                    mass_d = sum(L0[i] for i in A)
                    if mass_d <= R[0]:
                        continue
                    L = [0]*128
                    for i in A:
                        L[i] = L0[i]
                    if greedy(L,R):
                        continue
                    exact_designs += 1
                    gain,X,D = exact(n,tuple(L),R)
                    if gain:
                        certify_positive(n,b,W[z],d,w[z],X,D,gain)
                        return
            checked += 1
        print("eight witnesses: n", n, "B reps", (checked,len(total_reps)),
              "W cases", checked*len(W), "Fano-labeled cases", 30*checked*len(W),
              "nonempty envelopes", nonempty, "envelopes beyond pivot-only", beyond_single,
              "envelopes needing mincut after greedy", beyond_envelope_greedy,
              "individual Fano cuts after shortcuts", exact_designs,
              "maximum gain", 0, flush=True)

example()
search()
```
