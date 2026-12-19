```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from functools import lru_cache
import numpy as np
import sympy as sp

# Complete the product test on the lambda_3 survivors without bounding
# multiplicities: interlacing after deletion of the three normalized port
# indicators leaves at most three tail eigenvalues in (-1,0). Identify
# induced submatrices that pay for all three in the exact trace identity.
x = sp.symbols("x")
for name, n, ed in [
    ("P4",4,[(0,1),(1,2),(2,3)]), ("C4",4,[(0,1),(1,2),(2,3),(3,0)]),
    ("claw",4,[(0,1),(0,2),(0,3)]), ("P3",3,[(0,1),(1,2)])]:
    A = sp.zeros(n)
    for i,j in ed:
        A[i,j] = A[j,i] = 1
    print(name, "characteristic polynomial", sp.factor(A.charpoly(x).as_expr()))

edges = ((0,1),(0,2),(1,2))
even = sum(1 << m for m in range(8) if m.bit_count()%2 == 0)
locked = [s for s in range(1,256) if s & even != even and s & (255^even) != (255^even)]
ms = {s: [m for m in range(8) if s >> m & 1] for s in locked}
cols = {s: [sum(m >> i & 1 for m in ms[s]) for i in range(3)] for s in locked}
grams = {s: [sum((m >> i & 1)*(m >> j & 1) for m in ms[s]) for i,j in edges]
         for s in locked}
un = {s: sum(1 << i for i,c in enumerate(cols[s]) if c) for s in locked}

def master(J):
    adj = [0]*19
    def add(i,j):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    for side in (0,8):
        for i,j in combinations(range(side,side+8),2):
            add(i,j)
        for m in range(8):
            for i in range(3):
                if m >> i & 1:
                    add(side+m,16+i)
    for k,(i,j) in enumerate(edges):
        if J >> k & 1:
            add(16+i,16+j)
    return adj

def obstruction_table(adj):
    # Bits 1,2,4,8: induced P4, C4, claw, 3K2, respectively.
    M = np.zeros((256,256),dtype=np.uint8)
    for n in (4,6):
        for sub in combinations(range(19),n):
            v = sum(1 << i for i in sub)
            d = tuple(sorted((v & adj[i]).bit_count() for i in sub))
            bit = {(1,1,2,2):1,(2,2,2,2):2,(1,1,1,3):4,(1,)*6:8}.get(d,0)
            if bit:
                M[v&255,(v>>8)&255] |= bit
    for k in range(8):
        step = 1 << k
        a = M.reshape(-1,2,step,256)
        a[:,1] |= a[:,0]
        a = M.reshape(256,-1,2,step)
        a[:,:,1] |= a[:,:,0]
    return M

@lru_cache(None)
def connected(a,b,J):
    adj = [a<<2,b<<2]+[(a>>i&1)+2*(b>>i&1) for i in range(3)]
    for k,(i,j) in enumerate(edges):
        if J >> k & 1:
            adj[2+i] |= 1 << (2+j)
            adj[2+j] |= 1 << (2+i)
    v = 1
    while True:
        t = v
        for i in range(5):
            if v >> i & 1:
                t |= adj[i]
        if v == t:
            return v == 31
        v = t

def orbit_maps(J):
    edge_set = {e for k,e in enumerate(edges) if J>>k&1}
    out = []
    for p in permutations(range(3)):
        if {tuple(sorted((p[i],p[j]))) for i,j in edge_set} == edge_set:
            f = [sum(1<<p[i] for i in range(3) if m>>i&1) for m in range(8)]
            out.append({s:sum(1<<f[m] for m in ms[s]) for s in locked})
    return out

def nonnegative(s,z,J,c,h):
    a,b = ([c*y for y in cols[v]] for v in (s,z))
    d,e,f = [h*(c*(grams[s][i]+grams[z][i])+2*(J>>i&1)) for i in range(3)]
    g,k,w = [h*(u+v)-2 for u,v in zip(a,b)]
    a,b = [h*y for y in a],[h*y for y in b]
    M = [[h*(c*len(ms[s])-2),0,*a],[0,h*(c*len(ms[z])-2),*b],
         [a[0],b[0],g,d,e],[a[1],b[1],d,k,f],[a[2],b[2],e,f,w]]
    pos = 0
    while M:
        n = len(M)
        i = next((i for i in range(n) if M[i][i]),None)
        if i is None:
            pivot = next(((i,j) for i in range(n) for j in range(i) if M[i][j]),None)
            if pivot is None:
                return pos+n
            i,j = pivot
            M[i][i] = 2*M[i][j]
            for k in range(n):
                if k != i:
                    M[i][k] = M[k][i] = M[i][k]+M[j][k]
        v = M[i][i]
        pos += v>0
        ix = [k for k in range(n) if i!=k]
        sg = 1 if v>0 else -1
        M = [[sg*(v*M[j][k]-M[i][j]*M[i][k]) for j in ix] for k in ix]
    return pos

def component(v,adj):
    seen = v & -v
    while True:
        t = seen
        for i in range(19):
            if seen >> i & 1:
                t |= adj[i] & v
        if t == seen:
            return t
        seen = t

def clique(v,adj):
    return all((adj[i] & v) == (v ^ (1<<i)) for i in range(19) if v>>i&1)

best = None
for J in (0,1,3,7):
    adj,aut = master(J),orbit_maps(J)
    motifs = obstruction_table(adj)
    stats, largest = Counter(), []
    for s,z in combinations_with_replacement(locked,2):
        if not connected(un[s],un[z],J):
            continue
        if any((min(f[s],f[z]),max(f[s],f[z])) < (s,z) for f in aut):
            continue
        tag = int(motifs[s,z])
        v = s | (z<<8) | (7<<16)
        n = v.bit_count()
        if nonnegative(s,z,J,1,1) >= 3:
            stats['excluded with induced 3K2' if tag&8 else 'excluded without induced 3K2'] += 1
            if not tag&8 and min(len(ms[s]),len(ms[z]))>=2:
                key = (n,J,s,z)
                if best is None or key < best:
                    best = key
            continue
        assert not tag&8
        motif = 'P4' if tag&1 else 'C4' if tag&2 else 'claw' if tag&4 else 'none'
        stats['survivor: '+motif] += 1
        if motif == 'none':
            # Verify explicitly the exceptional join-of-cliques structure.
            U = sum(1<<i for i in range(19) if v>>i&1 and adj[i]&v == v^(1<<i))
            assert U and U != v
            B = component(v^U,adj)
            C = v^U^B
            assert C and clique(B,adj) and clique(C,adj)
        if nonnegative(s,z,J,8,4) < 3:
            largest.append(f"{s:02x}:{z:02x}")
    print("join",J,dict(stats),"(8,4) survivors:", " ".join(largest),flush=True)

n,J,s,z = best
v = s|(z<<8)|(7<<16)
ids = [i for i in range(19) if v>>i&1]
adj = master(J)
A = sp.Matrix([[adj[i]>>j&1 for j in ids] for i in ids])
print("smallest dense-screen example with at least two masks on each side:",
      n,J,f"{s:02x}:{z:02x}",sp.factor(A.charpoly(x).as_expr()))
```
