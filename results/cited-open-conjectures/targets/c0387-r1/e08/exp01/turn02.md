```python
from itertools import combinations, permutations
from functools import cache
from collections import Counter, defaultdict
from math import comb, gcd
import numpy as np

@cache
def comp(k, r):
    if r == 1:
        return ((k,),)
    return tuple((i,) + a for i in range(k + 1) for a in comp(k-i, r-1))

@cache
def mult(n, r):
    return np.array(comp(n-r, r), dtype=np.int64) + 1

@cache
def sub(n, r):
    x = mult(n, r)
    out = np.zeros((len(x), 1 << r), dtype=np.int64)
    for a in range(1, 1 << r):
        b = a & -a
        out[:, a] = out[:, a ^ b] + x[:, b.bit_length()-1]
    return out

@cache
def W(n, r, k):
    x, y = mult(n, r), np.array(comp(k, r))
    t = np.array([[comb(a+b-1, b) if a else int(b == 0) for b in range(k+1)]
                  for a in range(n+1)], dtype=np.int64)
    w = np.ones((len(x), len(y)), dtype=np.int64)
    for j in range(r):
        w *= t[x[:, j, None], y[None, :, j]]
    return w

@cache
def inc(r, k):
    idx = {x:i for i, x in enumerate(comp(k, r))}
    return tuple(np.array([idx[x[:j] + (x[j]+1,) + x[j+1:]] for x in comp(k-1, r)])
                 for j in range(r))

def uniontab(v):
    u = [0] * (1 << len(v))
    for a in range(1, len(u)):
        b = a & -a
        u[a] = u[a ^ b] | v[b.bit_length()-1]
    return u

def conn(a, b, u, v):
    if not a or not b:
        return a.bit_count() + b.bit_count() == 1
    x = a & -a
    while True:
        y = u[x] & b
        z = x | (v[y] & a)
        if z == x:
            return x == a and y == b
        x = z

@cache
def perms(c):
    return [tuple(sum(1 << p[j] for j in range(c) if a >> j & 1)
                  for a in range(1 << c)) for p in permutations(range(c))]

def graphs(r, c):
    R, C = (1 << r)-1, (1 << c)-1
    seen = set()
    for rows in combinations(range(1, C+1), r):
        if rows in seen:
            continue
        seen.update(tuple(sorted(p[a] for a in rows)) for p in perms(c))
        cols = tuple(sum(1 << i for i in range(r) if rows[i] >> j & 1) for j in range(c))
        if min(cols) == 0 or len(set(cols)) != c:
            continue
        u, v = uniontab(rows), uniontab(cols)
        if not conn(R, C, u, v):
            continue
        def cycle():
            for a in range(1, R+1):
                h = a.bit_count()
                if h < 3:
                    continue
                js = [j for j in range(c) if (a & cols[j]).bit_count() == 2]
                for J in combinations(js, h):
                    b = sum(1 << j for j in J)
                    if all((rows[i] & b).bit_count() == 2 for i in range(r) if a >> i & 1) and conn(a,b,u,v):
                        return True
            return False
        if cycle():
            continue
        cuts = [(a, u[a]) for a in range(1, R) if u[a] != C and
                conn(a,u[a],u,v) and conn(R^a,C^u[a],u,v)]
        ar = [i for i in range(r) if not conn(R^(1<<i), C, u, v)]
        ac = [j for j in range(c) if not conn(R, C^(1<<j), u, v)]
        yield rows, cuts, ar, ac

def pairs(n, r, c, cuts, ar, ac):
    m, q = mult(n,r), mult(n,c)
    left = sub(n,r)[:,[a for a,b in cuts]] + 1
    right = sub(n,c)[:,[b for a,b in cuts]]
    groups = defaultdict(list)
    for j in np.flatnonzero((q[:,ac] >= 2).all(1)):
        groups[right[j].tobytes()].append(j)
    ij = [(i,j) for i in np.flatnonzero((m[:,ar] >= 2).all(1))
          for j in groups.get(left[i].tobytes(), ())]
    if not ij:
        return [], []
    i, j = np.array(ij).T
    keep = np.minimum(m[i].min(1),q[j].min(1)) != np.maximum(m[i].max(1),q[j].max(1))
    return i[keep], j[keep]

# Independent feasibility computation: grow the exact support of integral
# edge sums, rather than testing Hall inequalities on the candidate margins.
def extend(f, rows, r, c, k):
    out = np.zeros((len(comp(k,r)), len(comp(k,c))), dtype=bool)
    for i, ri in enumerate(inc(r,k)):
        for j, cj in enumerate(inc(c,k)):
            if rows[i] >> j & 1:
                ij = np.ix_(ri,cj)
                out[ij] |= f
    return out

def trim(a):
    while a and not a[-1]:
        a.pop()
    return a

def primitive(a):
    d = gcd(*a) if a else 1
    return [v//d for v in a]

def negrem(a, b):
    a = a[:]
    while a and len(a) >= len(b):
        k, q = len(a)-len(b), a[-1] * (1 if b[-1] > 0 else -1)
        a = [v*abs(b[-1]) for v in a]
        for j, v in enumerate(b):
            a[k+j] -= q*v
        a = primitive(trim(a))
    return [-v for v in a]

def variations(seq):
    s = [x > 0 for x in seq if x]
    return sum(a != b for a,b in zip(s,s[1:]))

@cache
def all_negative_real(g):
    a = trim(list(g))
    if len(a) <= 1:
        return True
    b = primitive([i*a[i] for i in range(1,len(a))])
    chain = [a,b]
    while True:
        rem = negrem(chain[-2],chain[-1])
        if not rem:
            break
        chain.append(rem)
    left = variations([p[-1]*(-1)**(len(p)-1) for p in chain])
    right = variations([p[0] for p in chain])
    distinct = len(a)-len(chain[-1])
    return left-right == distinct

assert all_negative_real((1,2,1)) and not all_negative_real((1,1,1))
assert all_negative_real((1,5,6,0)) and not all_negative_real((1,0,-1))
hist = defaultdict(Counter)
nonreal = {}
diff = defaultdict(set)
examples = {}
for r in range(2,6):
    for c in range(r,6):
        if c >= 1 << r:
            continue
        for rows,cuts,ar,ac in graphs(r,c):
            fs = [np.ones((1,1), dtype=bool)]
            fm = [None]
            for n in range(5,13):
                I,J = pairs(n,r,c,cuts,ar,ac)
                if not len(I):
                    continue
                s, D = n-1, 2*n-1
                ui, ix = np.unique(I, return_inverse=True)
                uj, jx = np.unique(J, return_inverse=True)
                L = [np.ones(len(I), dtype=np.int64)]
                G = [L[0]]
                for k in range(1,s//2+1):
                    if len(fs) <= k:
                        fs.append(extend(fs[-1],rows,r,c,k))
                        fm.append(fs[-1].astype(np.int64))
                    A, B = W(n,r,k)[ui], W(n,c,k)[uj]
                    if len(A)*B.shape[1] < len(B)*A.shape[1]:
                        T = A @ fm[k]
                        L.append(np.einsum("ij,ij->i",T[ix],B[jx]))
                    else:
                        T = B @ fm[k].T
                        L.append(np.einsum("ij,ij->i",T[jx],A[ix]))
                    h = sum((-1)**j*comb(D,j)*L[k-j] for j in range(k+1))
                    G.append(h-sum(comb(s-2*j,k-j)*G[j] for j in range(k)))
                gam = np.array(G).T
                for gs, idx, freq in zip(*np.unique(gam,axis=0,return_index=True,return_counts=True)):
                    g = tuple(map(int,gs))
                    real = all_negative_real(g)
                    hist[n][real] += int(freq)
                    diff[n].add(g)
                    if not real:
                        nonreal.setdefault(n,set()).add(g)
                    if min(g)<0 or not real and n not in examples:
                        examples[n] = (rows, tuple(map(int,mult(n,r)[I[idx]])),
                                       tuple(map(int,mult(n,c)[J[idx]])),g)
        print("finished shape",r,c,flush=True)

for n in sorted(hist):
    print("n, all assignments, non-real h* assignments, distinct gamma, distinct non-real:",
          n, sum(hist[n].values()), hist[n][False], len(diff[n]), len(nonreal.get(n,())))
print("negative gamma vectors:",[(n,g) for n,S in diff.items() for g in S if min(g)<0][:10])
print("non-real samples:",examples)

# The repeated zero witness is a balanced biclique with two square ears on
# disjoint edges. For n=5,6 also enumerate expanded edge sums without classes.
def ear_edges(n):
    h = n-2
    return ([(i,j) for i in range(h) for j in range(h)] +
            [(i,h+i) for i in (0,1)] + [(h+i,i) for i in (0,1)] +
            [(h+i,h+i) for i in (0,1)])

def ear_L(n,k):
    b = n-3
    # Each ear contributes (1+t)/(1-t)^2 to the Ehrhart series.
    return sum(comb(j+b,b)**2 * sum(comb(2,i)*comb(k-j-i+3,3)
                                    for i in range(min(2,k-j)+1))
               for j in range(k+1))

for n in (5,6):
    base = n
    E = [base**i + base**(n+j) for i,j in ear_edges(n)]
    pts = {0}
    out = [1]
    for k in range(1,n):
        pts = {p+e for p in pts for e in E}
        out.append(len(pts))
    assert out == [ear_L(n,k) for k in range(n)]
    print("expanded ear graph n, L(0..n-1):",n,out)
n = 12
L = [ear_L(n,k) for k in range(2*n-1)]
H = [sum((-1)**j*comb(2*n-1,j)*L[i-j] for j in range(i+1)) for i in range(len(L))]
assert H[n:] == [0]*(n-1) and H[:n] == H[:n][::-1]
print("n=12 ear graph, full numerator:",H[:n])
```
