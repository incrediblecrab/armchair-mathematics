```python
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

import math
import random
from collections import Counter
import numpy as np

# Masks are 0,...,7; port joins, in bit order, are 01,02,12.
pairs = ((0, 1), (0, 2), (1, 2))
ij = ((0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2))
D = 10**10
rng = random.Random(643031)
seen = set()
stats = Counter()
best = {}
interesting = []

def moments(c):
    return tuple(sum(c[s] for s in range(8)
                     if (s >> i) & (s >> j) & 1) for i, j in ij)

def shift_range(c):
    return (-min(c[s] for s in range(8) if s.bit_count() % 2 == 0),
             min(c[s] for s in range(8) if s.bit_count() % 2 == 1))

templates = []
for e in range(8):
    T = np.zeros((19, 19))
    for k in (0, 8):
        T[k:k+8, k:k+8] = 1
        for s in range(8):
            for i in range(3):
                T[k+s, 16+i] = T[16+i, k+s] = (s >> i) & 1
    for bit, (i, j) in enumerate(pairs):
        T[16+i, 16+j] = T[16+j, 16+i] = (e >> bit) & 1
    templates.append(T)

def test(h, c, f, e):
    key = (h, c, f, e)
    if key in seen:
        return
    seen.add(key)
    q, p = sum(c), sum(f)
    M, N = moments(c), moments(f)
    u, v = tuple(M[i] for i in (0, 3, 5)), tuple(N[i] for i in (0, 3, 5))
    edges = [(i, 3) for i in range(3) if u[i]] + [(i, 4) for i in range(3) if v[i]]
    edges += [(i, j) for b, (i, j) in enumerate(pairs) if e >> b & 1]
    reached = {3}
    for _ in range(4):
        for i, j in edges:
            if i in reached or j in reached:
                reached.update((i, j))
    if len(reached) != 5:
        stats["disconnected"] += 1
        return
    rc, rf = shift_range(c), shift_range(f)
    active = (rc[0] != rc[1]) + (rf[0] != rf[1])
    stats["connected", active] += 1
    stats["shifted members incl seed", active] += (rc[1]-rc[0]+1)*(rf[1]-rf[0]+1)
    m = (q*(q-1)+p*(p-1))//2 + sum(h[i]*(u[i]+v[i]) for i in range(3))
    m += sum(h[i]*h[j] for b, (i,j) in enumerate(pairs) if e >> b & 1)

    # Floating point only proposes brackets. The counts at their endpoints
    # are verified on the full adjacency matrix using integer arithmetic.
    sizes = np.array(c+f+h)
    keep = sizes > 0
    z = np.sqrt(sizes[keep])
    Q = templates[e][np.ix_(keep, keep)] * z[:, None] * z[None, :]
    Q.flat[::len(z)+1] -= (np.flatnonzero(keep) < 16)
    t0, L0 = np.linalg.eigvalsh(Q)[-2:]
    H = math.prod(h)
    mom = tuple(x+y for x, y in zip(M, N))
    uu = tuple(u[i]*u[j] for i, j in ij)
    vv = tuple(v[i]*v[j] for i, j in ij)
    joins = (0, e&1, (e>>1)&1, 0, (e>>2)&1, 0)

    def above(a):
        # x=a/D. Eliminate the two clique blocks from xI-A. On the
        # ports use class indicators divided by class size; the omitted
        # port contrasts have eigenvalue x>0 in xI-A.
        b = D
        w = a+b
        d0, d1 = w-q*b, w-p*b
        assert a > 0 and d0*d1 != 0
        C = H*abs(d0*d1)
        F = b*b*C
        U, V = b*(F//d0), b*(F//d1)
        J = w*b*C
        K = [-F*mom[k]-U*uu[k]-V*vv[k]-J*joins[k] for k in range(6)]
        for k, i in ((0,0), (3,1), (5,2)):
            K[k] += a*w*(C//h[i])
        A,B,C1,E,F1,G = K
        co = (1, A+E+G, A*E+A*G+E*G-B*B-C1*C1-F1*F1,
              A*(E*G-F1*F1)-B*(B*G-C1*F1)+C1*(B*F1-C1*E))
        # det(yI+K) is real-rooted: sign variations count negative
        # eigenvalues of K exactly, including when a coefficient vanishes.
        signs = [z > 0 for z in co if z]
        return int(d0 < 0)+int(d1 < 0)+sum(x != y for x,y in zip(signs, signs[1:]))

    def bracket(root, rank):
        center = round(float(root)*D)
        radius = 3
        while True:
            l, r = center-radius, center+radius
            while l in ((q-1)*D, (p-1)*D):
                l -= 1
            while r in ((q-1)*D, (p-1)*D):
                r += 1
            if above(l) >= rank and above(r) < rank:
                return l, r
            radius *= 2

    l, L = bracket(L0, 1)
    t, T = bracket(t0, 2)
    lo, hi = m*D*D-L*(T+D), m*D*D-l*(t+D)
    row = (lo, hi, key, m, (l,L), (t,T), rc, rf)
    if active not in best or lo < best[active][0]:
        best[active] = row
    if lo > 0:
        stats["strictly screened", active] += 1
    elif hi < 0:
        stats["strict survivor", active] += 1
        interesting.append(row)
    else:
        stats["needs refinement", active] += 1
        interesting.append(row)

def fill(q, base, parity, mass):
    c = [mass*int(parity == s.bit_count()%2) for s in range(8)]
    if sum(c) > q:
        return None
    c[base] += q-sum(c)
    return tuple(c)

# Dense-lobe, weak-attachment, and shared-port seeds. Vary the actual
# lobe-size imbalance, which ports belong to each lobe, and all port joins.
for h in ((1,1,1),(1,1,2),(1,2,3),(2,3,5),(1,3,11),(4,7,9)):
    for size in (12, 32, 128, 1024, 8192):
        for delta in (0, 1, 4):
            for a,b in ((1,6),(0,0),(1,2),(3,6),(7,0)):
                q = size+delta-sum(h[i] for i in range(3) if a>>i&1)
                p = size-sum(h[i] for i in range(3) if b>>i&1)
                if min(q,p) < 4:
                    continue
                for pa,pb,k in ((-1,-1,1),(0,-1,1),(1,-1,1),
                                (1,0,1),(0,1,1),(1,1,1),(0,1,3)):
                    c, f = fill(q,a,pa,k), fill(p,b,pb,k)
                    if c is not None and f is not None:
                        for e in range(8):
                            test(h,c,f,e)

# Less structured seeds with independently chosen attachment counts.
for _ in range(6000):
    q = rng.choice((8,13,31,64,127,255,1000,4096))
    p = max(4,q+rng.choice((-17,-4,-1,0,1,3,12)))
    h = tuple(rng.choice((1,2,3,5,9,17,33)) for i in range(3))
    def random_clique(n):
        base, pa = rng.randrange(8), rng.choice((-1,0,1))
        c = list(fill(n,base,pa,rng.randint(1,min(4,n//4))))
        for j in range(rng.randrange(1,8)):
            s = rng.randrange(8)
            take = rng.randrange(1+min(c[base],rng.choice((1,3,9,n))))
            c[base] -= take
            c[s] += take
        return tuple(c)
    test(h,random_clique(q),random_clique(p),rng.randrange(8))

print("denominator for eigenvalue endpoints:", D, "; for screen slack:", D*D)
print("distinct input seeds:",len(seen))
for k,v in sorted(stats.items(), key=lambda kv: str(kv[0])):
    print(k,v)
print("rows: slack lower/upper numerators, (h,c_left,c_right,joins), m, L bracket, t bracket, shift ranges")
for a,row in sorted(best.items()):
    print("smallest certified lower bound, active lobes =",a,":",row)
print("survivors or unresolved:", len(interesting))
for row in sorted(interesting)[:12]:
    print(row)
```
