```python
from itertools import permutations, product, combinations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

edges = [(3*l+i, 3*l+j) for l in range(3) for i,j in [(0,1),(1,2),(0,2)]]
edges += [(3*l+i, 3*l+3+i) for l in range(2) for i in range(3)]
edge_id = {e:i for i,e in enumerate(edges)}
free = (10,11,13,14)

def gains(a):
    return (0,0,1, 0,0,2, 0,0,3, 0,a[0],a[1], 0,a[2],a[3])

actions = []
for p in permutations(range(3)):
    for rev in (False,True):
        v = [3*(2-l if rev else l)+p[i] for l in range(3) for i in range(3)]
        actions.append(([edge_id[tuple(sorted((v[u],v[w])))] for u,w in edges],
                        (0,3,2,1) if rev else (0,1,2,3)))

def orbit(a):
    out = set()
    for perm, lin in actions:
        g = [0]*15
        for j,k in enumerate(perm):
            g[k] = lin[gains(a)[j]]
        s = [0]*9
        for l in range(3):
            i = 3*l
            if l:
                s[i] = s[i-3] ^ g[9+i-3]
            s[i+1] = s[i] ^ g[i]
            s[i+2] = s[i+1] ^ g[i+1]
        switched = tuple(b ^ s[u] ^ s[w] for b,(u,w) in zip(g,edges))
        a1 = tuple(switched[j] for j in free)
        assert switched == gains(a1)
        out.add(a1)
    return out

todo = set(product(range(4), repeat=4))
reps = {}
while todo:
    a = min(todo)
    o = orbit(a)
    assert a in o and o <= todo
    reps[a] = len(o)
    todo -= o
print("orbit sizes:", sorted(Counter(reps.values()).items()), "assignments:",sum(reps.values()), flush=True)

n, r = 15, 10
N = 1 << n
pop = np.array([s.bit_count() for s in range(N)], dtype=np.int16)
sizesigns = 1 - 2*(pop % 2)
log = np.full(1<<n, -1, dtype=np.int16)
for j in range(15):
    log[1<<j] = j

def compute(a):
    cols = [(1<<u) ^ (1<<v) ^ (g<<9) for (u,v),g in zip(edges,gains(a))]
    xor = np.zeros(N, dtype=np.int16)
    for j,c in enumerate(cols):
        b = 1<<j
        xor[b:2*b] = xor[:b] ^ c
    null = (xor == 0).astype(np.int32)
    for j in range(n):
        z = null.reshape(-1,2,1<<j)
        z[:,1] += z[:,0]
    assert null[-1] == 32 and np.all(log[null] >= 0)
    rank = pop - log[null]
    assert rank[-1] == r and rank[511] == 8
    assert all(rank[511 ^ (1<<j)] == 8 for j in range(9))

    flat = np.ones(N, dtype=bool)
    for j in range(n):
        t = rank.reshape(-1,2,1<<j)
        flat.reshape(-1,2,1<<j)[:,0] &= (t[:,0] < t[:,1])
    ids = [np.flatnonzero(flat & (rank == k)) for k in range(r+1)]
    assert list(ids[0]) == [0] and list(ids[r]) == [N-1]

    F = np.zeros((N,r+1), dtype=np.int64)
    F[0,0] = 1
    H = np.zeros(r+1, dtype=np.int64)
    xH = np.zeros_like(H)
    for k,I in enumerate(ids):
        vals = F[I,:k+1]
        assert np.all(vals >= 0) and np.array_equal(vals,vals[:,::-1])
        # Each destination coefficient receives at most (r+1)^2 signed
        # subset sums. Bound every such sum before using int64 arithmetic.
        assert int(vals.max()) * len(I) * (r+1)**2 < 2**62
        totals = vals.sum(axis=0)
        sign = (-1)**(r-k)
        H[r-k:] += sign*totals
        xH[:k+1] += sign*totals
        if k == r:
            break
        Z = np.zeros((N,k+1), dtype=np.int64)
        Z[I] = vals
        for j in range(n):
            t = Z.reshape(-1,2,1<<j,k+1)
            t[:,1] += t[:,0]
        for m in range(k+1,r+1):
            d = m-k
            J = ids[m]
            w = ((-1)**(d+1)) * Z[J]
            for i in range(d+1):
                F[J,i:i+k+1] += w
    assert H[-1] == 0 and xH[0] == 0 and np.array_equal(xH[1:],H[:-1])
    h = tuple(map(int,H[:-1]))
    assert h == h[::-1] and h[0] == int(sizesigns[rank == r].sum())
    g = []
    rem = list(h)
    for j in range(5):
        g.append(rem[j])
        for i in range(10-2*j):
            rem[i+j] -= g[j]*comb(9-2*j,i)
    assert not any(rem) and min(g) >= 0 and g[0] > 0
    return tuple(g),h,tuple(map(len,ids))

t = sp.symbols("t")
def sturm(g):
    f = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    P = f.exquo(f.gcd(f.diff()))
    seq = P.sturm()
    def variations(s):
        s = [u for u in s if u]
        return sum(a != b for a,b in zip(s,s[1:]))
    v = variations([sp.sign(q.LC())*(-1)**q.degree() for q in seq])
    w = variations([sp.sign(q.eval(0)) for q in seq])
    return f.degree(),P.degree(),v,w

rows = []
for a,mult in reps.items():
    g,h,fc = compute(a)
    cert = sturm(g)
    rows.append((a,mult,g,h,fc,cert))
    if cert[2]-cert[3] < cert[1]:
        print("DEFICIT",rows[-1],flush=True)

print("distinct G:",len(set(z[2] for z in rows)))
counts = Counter()
for a,m,g,h,fc,c in rows:
    counts[c] += m
print("(deg G, deg square-free, V(-inf), V(0)) weighted counts:",dict(counts))
print("gamma coefficient ranges:",[(min(v),max(v)) for v in zip(*(z[2] for z in rows))])
print("total flat range:", min(sum(z[4]) for z in rows),max(sum(z[4]) for z in rows))
for z in [rows[0],min(rows,key=lambda z:z[2][0]),max(rows,key=lambda z:z[2][0])]:
    print("gains, multiplicity, gamma, H*, flats by rank, Sturm:",z)

def scaled(g,u):
    p,q = u.numerator,u.denominator
    return sum(c*(-p)**i*q**(4-i) for i,c in enumerate(g))

cuts = [Fraction(2)**j for j in range(-20,11)]
values = {u:[scaled(z[2],u) for z in rows] for u in cuts}
ok = [(a,b,c) for a,b,c in combinations(cuts,3)
      if max(values[a])<0 and min(values[b])>0 and max(values[c])<0]
if ok:
    a,b,c = min(ok,key=lambda v:sum(u.numerator+u.denominator for u in v))
    print("common negative cuts (magnitudes):",str((a,b,c)))
    print("strict signed lower bounds (0, cuts, leading):",
          (min(z[2][0] for z in rows),-max(values[a]),min(values[b]),-max(values[c]),
           min(z[2][-1] for z in rows)))
```
