```python
from itertools import combinations
from functools import cmp_to_key
from collections import Counter
from fractions import Fraction

seed = "+++++++++++++---------++----++++++--+---+--++------+---++++++---+------+++---+++++++"
assert len(seed) == 84
C = dict(zip(combinations(range(1, 10), 3), (1 if x == "+" else -1 for x in seed)))

def sign(x):
    return int(x > 0) - int(x < 0)

def chi(C, i, j, k):
    if i == j or j == k or i == k:
        return 0
    return (-1)**((i > j) + (i > k) + (j > k)) * C[tuple(sorted((i, j, k)))]

def extend(C, n, a, epsilon):
    D = C.copy()
    for i, j in combinations(range(1, n+1), 2):
        D[i, j, n+1] = chi(C, i, j, a) or epsilon * chi(C, i, j, 1)
    return D

def below(x, p):
    return all(not a or a == b for a, b in zip(x, p))

def compose(x, y):
    return tuple(a or b for a, b in zip(x, y))

def faces(C, n):
    E = range(1, n+1)
    cc = set()
    for i, j in combinations(E, 2):
        x = tuple(chi(C, i, j, k) for k in E)
        assert any(x)
        cc.update((x, tuple(-a for a in x)))
    zero = (0,)*n
    seen, todo = {zero}, [zero]
    while todo:
        x = todo.pop()
        if 0 not in x:
            continue
        for y in cc:
            z = compose(x, y)
            if z not in seen:
                seen.add(z)
                todo.append(z)
    finite = {x for x in seen if x[0] == 1}
    assert max(x.count(0) for x in finite) <= 2
    T = {p for p in finite if 0 not in p}
    inf = [d for d in cc if d[0] == 0]
    U = {}
    for p in T:
        d = zero
        for e in inf:
            if below(e, p):
                d = compose(d, e)
        if any(d):
            U[p] = d
    return finite, T, U

def straight(C, n):
    # f_i = s_i (x + k_i y + c_i). Rank-two comparisons determine
    # direction ranks k_i and the strict offset order inside each class.
    I = list(range(2, n+1))
    a = I[0]
    w = next(j for j in I if chi(C, 1, a, j))
    s = {i: chi(C, 1, a, i) or chi(C, 1, i, w)*chi(C, 1, a, w) for i in I}
    groups = []
    for i in sorted(I, key=cmp_to_key(lambda i,j: -s[i]*s[j]*chi(C, 1, i, j))):
        if not groups or chi(C, 1, groups[-1][0], i):
            groups.append([])
        groups[-1].append(i)
    k, exponent = {}, {}
    for slope, G in enumerate(groups):
        w = next(j for j in I if chi(C, 1, G[0], j))
        G.sort(key=cmp_to_key(lambda i,j: chi(C, i, j, w)*s[j]*chi(C, 1, i, w)))
        for i in G:
            k[i], exponent[i] = slope, len(exponent)
    c = {i: 16**exponent[i] for i in I}
    rows = {1:(0,0,1), **{i:(s[i], s[i]*k[i], s[i]*c[i]) for i in I}}
    def det(u,v,w):
        return (u[0]*(v[1]*w[2]-v[2]*w[1]) -
                u[1]*(v[0]*w[2]-v[2]*w[0]) +
                u[2]*(v[0]*w[1]-v[1]*w[0]))
    D = {J: sign(det(*(rows[i] for i in J))) for J in C}
    assert all((C[J] == 0) == (D[J] == 0) for J in C)
    assert all(C[J] == D[J] for J in C if 1 in J)

    # Independently read real unbounded topes on the boundary of a square
    # strictly enclosing all finite intersections. No sign word is imported.
    R = (max(k.values())+2)*(max(c.values())+1)
    corners = [(-R,-R),(R,-R),(R,R),(-R,R)]
    U = set()
    for h in range(4):
        x,y = corners[h]
        X,Y = corners[(h+1)%4]
        f = {i: x+k[i]*y+c[i] for i in I}
        F = {i: X+k[i]*Y+c[i] for i in I}
        assert all(f.values()) and all(F.values())
        cuts = [Fraction(0), Fraction(1)]
        cuts += [Fraction(f[i], f[i]-F[i]) for i in I if f[i]*F[i] < 0]
        cuts.sort()
        assert len(set(cuts)) == len(cuts)
        for l,r in zip(cuts, cuts[1:]):
            t = (l+r)/2
            U.add((1,)+tuple(s[i]*sign(f[i]+t*(F[i]-f[i])) for i in I))
    return U, D, groups, [(s[i], k[i], exponent[i]) for i in I]

def mask(p):
    return sum(1 << j for j,v in enumerate(p[1:]) if v == 1)

n = 9
for ext in [None, (2,1), (2,-1), (4,1)]:
    if ext:
        C = extend(C, n, *ext)
        n += 1
    finite, T, U = faces(C, n)
    realU, D, groups, model = straight(C, n)
    diff = set(U) ^ realU
    print("finite labels", n-1, "T,B,U", (len(T),len(T)-len(U),len(U)),
          "U symmetric difference", sorted(map(mask,diff)),
          "maximal infinity face counts by #finite zeros",
          dict(sorted(Counter(d.count(0)-1 for d in U.values()).items())))
    assert not diff

print("final straight coefficients (s,k,e), c=16^e, labels 2..12:", model)
print("class lists in increasing c:", groups)
print("common U, hex masks, bit 0 = label 2, set bit = plus:",
      " ".join(f"{h:03x}" for h in sorted(map(mask,U))))
_, realT, _ = faces(D, n)
print("full tope symmetric difference:", len(T ^ realT))
print("dependent homogenized triples:", [J for J in C if not C[J]])

B = sorted(T-set(U))
closures = [{f for f in finite if below(f,p)} for p in B]
entries = []
for i,p in enumerate(B):
    for j in range(i+1):
        common = closures[i] & closures[j]
        if common:
            d = sum(a != b for a,b in zip(p,B[j]))
            f = Counter(2-x.count(0) for x in common)
            assert d + 2*max(f) <= 4
            entries.append((i,j,d,f[0],f[1],f[2]))

def bareiss(A):
    prev, parity = 1, 1
    for k in range(len(A)-1):
        if not A[k][k]:
            r = next((r for r in range(k+1,len(A)) if A[r][k]), None)
            if r is None:
                return 0
            A[k],A[r] = A[r],A[k]
            parity = -parity
        row = A[k]
        pivot = row[k]
        for i in range(k+1,len(A)):
            u = A[i]
            w = u[k]
            for j in range(k+1,len(A)):
                u[j] = (u[j]*pivot-w*row[j])//prev
        prev = pivot
    return parity*A[-1][-1]

# Rank two: beta(M0) = #directions - 2; for a class of size m>=2,
# beta(M0/K)=1 and mu^+((M0|K)^*)=m-1.
factors = Counter({n-1:len(groups)-2})
for G in groups:
    if len(G)>1:
        factors[n-1-len(G)] += len(G)-1
print("RHS [length]_t exponents:", dict(factors))
bound = 2*len(B)
assert sum((m-1)*v for m,v in factors.items()) <= bound
special = {}
for q in range(bound+1):
    t = q*q
    A = [[0]*len(B) for _ in B]
    for i,j,d,v,e,h in entries:
        A[i][j] = A[j][i] = (-q)**d*(v+e*(t-1)+h*(t-1)**2)
    lhs = bareiss(A)
    rhs = 1
    for m,v in factors.items():
        rhs *= sum(t**a for a in range(m))**v
    assert lhs == rhs, (q,lhs,rhs)
    if q <= 2:
        special[q] = lhs
print("direct face determinant:", bound+1, "distinct square nodes; degree bound in t:",
      bound, "(even in q by tope-parity conjugation); values at q=0,1,2:", special)
```
