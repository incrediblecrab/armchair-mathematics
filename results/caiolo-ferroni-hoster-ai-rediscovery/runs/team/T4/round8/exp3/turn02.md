```python
from itertools import combinations, permutations
from math import comb, perm
import numpy as np
import sympy as sp

V = [(i,j) for i in range(1,5) for j in range(1,5) if i != j]
E = []
for i in range(1,5):
    a,b,c = [k for k,v in enumerate(V) if v[0] == i]
    E.extend([(a,b),(b,c),(a,c)])
for i,j in combinations(range(1,5), 2):
    E.append((V.index((i,j)), V.index((j,i))))
N = 1 << 18
masks = np.arange(N, dtype=np.int32)
forced = sum(1 << j for j in (2,5,8,11))
tree = [j for j in range(15) if not (forced >> j & 1)]
adj = [[] for _ in V]
for j in tree:
    u,v = E[j]
    adj[u].append((v,j))
    adj[v].append((u,j))

def orbit(code):
    neg = forced | (code << 15)
    edge_index = {tuple(sorted(e)): j for j,e in enumerate(E)}
    out = set()
    for p in permutations(range(1,5)):
        vmap = [V.index((p[i-1],p[j-1])) for i,j in V]
        s = 0
        for j,(u,v) in enumerate(E):
            if neg >> j & 1:
                s |= 1 << edge_index[tuple(sorted((vmap[u],vmap[v])))]
        switch = [None]*12
        switch[0] = 0
        stack = [0]
        while stack:
            u = stack.pop()
            for v,j in adj[u]:
                if switch[v] is None:
                    switch[v] = switch[u] ^ (s >> j & 1)
                    stack.append(v)
        norm = sum(((s >> j & 1) ^ switch[u] ^ switch[v]) << j
                   for j,(u,v) in enumerate(E))
        assert norm & ((1 << 15)-1) == forced
        out.add(norm >> 15)
    return tuple(sorted(out))

# Independent of column elimination: track signed connected components.
def component_ranks(code):
    neg = forced | (code << 15)
    parent = list(range(12))
    parity = [0]*12
    bad = [False]*12
    lift, frame = bytearray(N), bytearray(N)
    def find(v):
        q = 0
        while parent[v] != v:
            q ^= parity[v]
            v = parent[v]
        return v,q
    def visit(start, mask, c, u):
        lift[mask] = 12-c+(u > 0)
        frame[mask] = 12-c+u
        for j in range(start,18):
            a,p = find(E[j][0])
            b,q = find(E[j][1])
            d = p ^ q ^ (neg >> j & 1)
            new = mask | (1 << j)
            if a == b:
                old = bad[a]
                bad[a] = old or bool(d)
                visit(j+1, new, c, u+(bad[a] and not old))
                bad[a] = old
            else:
                old = bad[b]
                ub = u-(old and bad[a])
                parent[a], parity[a], bad[b] = b,d,old or bad[a]
                visit(j+1, new, c-1, ub)
                parent[a], parity[a], bad[b] = a,0,old
    visit(0,0,12,0)
    return [np.frombuffer(t, dtype=np.uint8) for t in (lift,frame)]

def rebuild(r):
    R = int(r[-1])
    flat = np.ones(N, dtype=bool)
    for j in range(18):
        b = 1 << j
        z = r.reshape(-1,2,b)
        flat.reshape(-1,2,b)[:,0] &= (z[:,0] < z[:,1])
    f = masks[flat]
    levels = [f[r[f] == i] for i in range(R+1)]

    # Propositions 4.6 and 4.7, in Z/(2^64). The final nonnegative
    # coefficients are at most H*(1) <= 2^(R-1) times the number of
    # maximal chains, at most 18!/(18-R)! by their unique label words.
    assert 2**(R-1)*perm(18,R) < 2**64
    F = [np.zeros((len(l), i+1), dtype=np.uint64) for i,l in enumerate(levels)]
    F[0][0,0] = 1
    for i in range(R):
        Z = np.zeros((N, i+1), dtype=np.uint64)
        Z[levels[i]] = F[i]
        for j in range(18):
            B = Z.reshape(-1,2,1 << j,i+1)
            B[:,1] += B[:,0]
        for k in range(i+1,R+1):
            S = Z[levels[k]]
            for d in range(k-i+1):
                dest = F[k][:,d:d+i+1]
                if (k-i) % 2:
                    dest += S
                else:
                    dest -= S
        del Z,B
    H = np.zeros(R+1,dtype=np.uint64)
    for i in range(R+1):
        S = F[i].sum(axis=0,dtype=np.uint64)
        if (R-i) % 2:
            H[R-i:] -= S
        else:
            H[R-i:] += S
    h = list(map(int,H[:-1]))
    assert R == 12 and H[-1] == 0 and h == h[::-1]
    g = []
    for k in range(6):
        g.append(h[k]-sum(a*comb(11-2*j,k-j) for j,a in enumerate(g)))
    return len(f),h,g

x = sp.Symbol("x")
def sturm_counts(h):
    p = sp.Poly.from_list(h[::-1],x,domain=sp.QQ).sqf_part()
    seq = p.sturm()
    def V(vals):
        s = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a,b in zip(s,s[1:]))
    return (p.degree(), V([(-1)**q.degree()*q.LC() for q in seq]),
            V([q.eval(0) for q in seq]), V([q.LC() for q in seq]))

orbits = sorted({orbit(c) for c in range(8)})
print("Relabeling/switching orbits:", orbits, flush=True)
polys = []
for C in orbits:
    for kind,r in zip(("lift","frame"),component_ranks(C[0])):
        nf,h,g = rebuild(r)
        polys.append(g)
        print(C[0], kind, "flats", nf, "H*[0..5]", h[:6], "gamma", g,
              "sqf degree and variations", sturm_counts(h), flush=True)

cuts = [sp.Integer(0)]
want = -1
for k in range(-22,12):
    t = -sp.Integer(2)**k
    if all(want*sum(a*t**j for j,a in enumerate(g)) > 0 for g in polys):
        cuts.append(t)
        want *= -1
print("Common exact alternating-sign points for G, starting positive:", cuts)
```
