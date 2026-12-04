```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def bits(xs):
    return sum(1 << x for x in xs)

def sub(f, h):
    return f & h == f

E = 255
pts = [1 << i for i in range(8)]
pairs = [bits(p) for p in combinations(range(8), 2)]
triples = [bits(t) for t in combinations(range(8), 3)]
legs = [3 << (2*i) for i in range(4)]
fixed = [legs[i] | legs[j] for i, j in combinations(range(4), 2) if (i,j) != (2,3)]
U = [bits(2*i+v for i,v in enumerate(s)) for s in product(range(2), repeat=4)
     if sum(s) % 2 == 0]
profiles = list(product(range(4), range(4), range(4), range(3)))
P = len(profiles)
c = np.array([[w if sub(l,U[0]) and sub(l,U[1]) else
               u if sub(l,U[0]) else v if sub(l,U[1]) else 0
               for u,v,w,e in profiles] for l in pairs], dtype=np.int64)
extra = np.array([e for u,v,w,e in profiles])

# The star and disjoint-edge bounds were certified attainable in run 1.
height = {}
for h in triples + fixed + U:
    idx = [j for j,l in enumerate(pairs) if sub(l,h)]
    bounds = [sum(c[j] for j in idx if p & pairs[j]) for p in pts if p & h]
    bounds += [c[j]+c[k] for j,k in combinations(idx,2) if not pairs[j] & pairs[k]]
    height[h] = np.maximum.reduce(bounds) + (extra if h in U else 0)

def final_lattice(mask):
    blocks = fixed + [h for j,h in enumerate(U) if mask >> j & 1]
    return blocks + [t for t in triples if not any(sub(t,h) for h in blocks)]

def chow_table(flats):
    # Straighten directly by I and J. For repeated f choose i in f\below,
    # j in above\f, and replace one x_f using the relation alpha_j-alpha_i.
    @lru_cache(None)
    def degree(chain):
        a,f,b = chain
        if a != f != b:
            return 1
        below = a if a != f else 0
        above = b if b != f else E
        ii = (f & ~below) & -(f & ~below)
        jj = (above & ~f) & -(above & ~f)
        ans = 0
        for g in flats:
            if g == f or not all(sub(x,g) or sub(g,x) for x in (a,b)):
                continue
            coeff = int(bool(g & jj)) - int(bool(g & ii))
            if coeff:
                ans += coeff * degree(tuple(sorted((a,g,b))))
        return ans

    rows = []
    down = [[i for i,f in enumerate(flats) if sub(f,g)] for g in flats]
    for k in range(len(flats)):
        for j in down[k]:
            for i in down[j]:
                d = degree((flats[i],flats[j],flats[k]))
                if d:
                    rows.append((i,j,k,d))
    degree.cache_clear()
    return rows

shape = (256,8,P)
Vall = np.empty(shape, dtype=np.int64)
Qall = np.empty_like(Vall)
gap = np.empty(shape, dtype=bool)
need = np.empty((256,P), dtype=np.int64)
for mask in range(256):
    H = final_lattice(mask)
    flats = sorted(pts + pairs + H)
    simpflats = pairs + H + [E]
    alpha = np.array([int(bool(f & 1)) for f in flats], dtype=np.int64)[:,None]
    S = alpha - np.array([[int(sub(s,f)) for s in simpflats] for f in flats])
    b = np.array([height[h] for h in H])
    incidence = np.array([[int(sub(l,h)) for h in H] for l in pairs])
    need[mask] = (incidence @ b - (incidence.sum(axis=1)[:,None]-1)*c).max(axis=0)
    tproper = np.vstack([c, b - incidence.T @ c])
    t0 = np.vstack([tproper, -tproper.sum(axis=0)])
    W = S @ t0
    z = {**dict(zip(pairs,c)), **dict(zip(H,b))}
    assert all(np.all(W[i] == -z.get(f,0)) for i,f in enumerate(flats))

    rows = chow_table(flats)
    I,J,K,d = np.array(rows, dtype=np.int64).T
    mult = d * np.where(I == K, 1, np.where((I == J) | (J == K), 3, 6))
    def cube(X):
        return (mult[:,None] * X[I] * X[J] * X[K]).sum(axis=0)
    assert cube(alpha)[0] == 1

    # second[i,s] = deg(x_i u_s^2), third[s] = deg(u_s^3).
    second = np.zeros_like(S)
    for i,j,k,deg in rows:
        second[i] += deg*(1 if j == k else 2)*S[j]*S[k]
        if j != i:
            second[j] += deg*(1 if i == k else 2)*S[i]*S[k]
        if k != j:
            second[k] += deg*(1 if i == j else 2)*S[i]*S[j]
    third = (S*second).sum(axis=0)
    assert np.array_equal(third, cube(S))
    second0, third0 = second @ t0, third @ t0
    prev = cube(W+4*alpha)
    for a in range(5,13):
        X = W + (a-1)*alpha
        # Apply LLPP to prod(1-u_s)^t_s /(1-alpha). Absorb the
        # denominator by subtracting 1 from t_E, then take degree three.
        mixed = (X*(second0 + (a-1)*second[:,[-1]])).sum(axis=0)
        sixQ = prev - 3*mixed + 2*(third0 + (a-1)*third[-1])
        assert np.all(sixQ % 6 == 0)
        Qall[mask,a-5] = sixQ//6
        prev = cube(X+alpha)
        Vall[mask,a-5] = prev
        gap[mask,a-5] = b.max(axis=0) <= a-3

pos = gap & (Vall > 0)
bad = pos & (Qall < 0)
multi = bad & ~bad[[0]+[1<<i for i in range(8)]].any(axis=0)
deficit = need[:,None,:] - np.arange(5,13)[None,:,None]
print("Independent final-lattice LLPP counts by a (rows: gap,V>0,bad,multi-only,bad passing lines):")
for cond in (gap,pos,bad,multi,bad & (deficit <= 0)):
    print(cond.sum(axis=(0,2)).tolist())
print("Worst-line deficit histogram on all negatives:", sorted(Counter(deficit[bad].tolist()).items()))
print("Multi-only counts by (a,u,v,w,extra):")
print(sorted(Counter((a+5,)+profiles[p] for m,a,p in np.argwhere(multi)).items()))
p = profiles.index((2,2,3,1))
print("Near miss a=11, u=v=2,w=3,extra=1. Columns mask,V,Q,min a from lines:")
for m in [0,1,2,3]+[1<<i for i in range(2,8)]:
    print(m,int(Vall[m,6,p]),int(Qall[m,6,p]),int(need[m,p]))
l = U[0] & U[1]
print("Mask 3, common pair", l, "height", int(c[pairs.index(l),p]),
      "planes through it (flat bitset,height):",
      [(h,int(height[h][p])) for h in final_lattice(3) if sub(l,h)])
```
