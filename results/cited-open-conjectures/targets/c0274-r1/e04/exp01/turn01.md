```python
from itertools import combinations
from functools import cache
from collections import Counter
from fractions import Fraction
from math import prod
import sympy as sp

# Relabel the logged seed 0,...,7, with infinity 0. Lexicographically
# extend by 8=[1+,0+] and then 9=[2+,0+]. Deleting 8,9 recovers the seed.
seed = "++++++++++----++++++-+-++--++++-+--+++++-+-++-++++-++--++----+--+-----"
bases = list(combinations(range(8), 4))
assert len(seed) == len(bases)
ch = dict(zip(bases, [1 if s == "+" else -1 for s in seed]))
E, g = (1 << 10) - 1, 1

@cache
def chi(I):
    if len(set(I)) < 4:
        return 0
    for new, old in ((9, 2), (8, 1)):
        if new in I:
            def sub(e):
                return chi(tuple(e if i == new else i for i in I))
            return sub(old) or sub(0)
    inv = sum(a > b for a, b in combinations(I, 2))
    return (-1)**inv * ch[tuple(sorted(I))]

coc = set()
for I in combinations(range(10), 3):
    signs = [chi(I + (j,)) for j in range(10)]
    p = sum(1 << j for j,s in enumerate(signs) if s > 0)
    n = sum(1 << j for j,s in enumerate(signs) if s < 0)
    if p | n:
        coc.update(((p,n), (n,p)))
cov = {(0,0)}
stack = [(0,0)]
while stack:
    p,n = stack.pop()
    free = E ^ (p | n)
    for a,b in coc:
        y = (p | (a & free), n | (b & free))
        if y not in cov:
            cov.add(y)
            stack.append(y)

L = sorted({E ^ (p|n) for p,n in cov}, key=lambda x:(x.bit_count(),x))
def le(x,y):
    return (x & y) == x
rank = {}
for x in L:
    rank[x] = 1 + max((v for y,v in rank.items() if le(y,x)), default=-1)

@cache
def interval(a,x):
    return tuple(y for y in L if le(a,y) and le(y,x))

@cache
def beta(a,x):
    if a == x:
        return 0
    mu = {a:1}
    for y in interval(a,x)[1:]:
        mu[y] = -sum(v for z,v in mu.items() if le(z,y))
    return (-1)**(rank[x]-rank[a]-1) * sum(v*(rank[x]-rank[y]) for y,v in mu.items())

@cache
def minor(a,x):
    return frozenset((p&x,n&x) for p,n in cov if not ((p|n)&a))

@cache
def top(a,x):
    return tuple(sorted(p for p,n in minor(a,x) if (p|n) == (x^a)))

@cache
def strata(a,x):
    # Value x denotes bounded; otherwise the value is the lifted zero flat.
    assert not (a&g) and (x&g)
    C = minor(a,x)
    inf = [(p,n) for p,n in C if not ((p|n)&g)]
    Z = {}
    for t in top(a,x):
        if not (t&g):
            continue
        neg = (x^a)^t
        support = 0
        for p,n in inf:
            if not ((p&neg) or (n&t)):
                support |= p|n
        assert (support&t,support&neg) in C
        Z[t] = x^support
    return Z

def add(D,k,v):
    D[k] += v
    if D[k] == 0:
        del D[k]

@cache
def target(a,x):
    d = Counter()
    for y in interval(a,x)[1:-1]:
        w = beta(a,y)*beta(y,x)
        add(d, x^y if y&g else y^a, w if y&g else -w)
    return d

tested = lifts = 0
for a in L:
    if a&g:
        continue
    for x in L:
        if not ((x&g) and le(a,x)):
            continue
        Z = strata(a,x)
        assert sum(z == x for z in Z.values()) == beta(a,x)
        ex = Counter()
        for f in interval(a,x)[1:-1]:
            if not (f&g):
                # Divide by det(V): half the central exponent at b_0=0.
                assert len(top(f,x)) % 2 == 0
                add(ex, f^a, -beta(a,f)*(len(top(f,x))//2))
                continue
            local = strata(a,f)
            expected = set()
            for h in top(f,x):
                for s,z in local.items():
                    t = h|s
                    if z == f:
                        expected.add(t)
                    else:
                        assert Z[t] != f and le(Z[t],f)
                    lifts += 1
            assert expected == {t for t,z in Z.items() if z == f}
            for y in interval(f,x)[1:]:
                add(ex, y^f, beta(a,f)*beta(f,y)*len(top(y,x)))
            for k,v in target(a,f).items():
                add(ex, k, -len(top(f,x))*v)
        assert ex == target(a,x), (a,x,ex,target(a,x))
        tested += 1

# Independent integer Gram matrices at b_i=i+1 for i=1,...,9.
mon = [prod(i+1 for i in range(1,10) if m&(1<<i)) for m in range(E+1)]
def mat(P,Q):
    return sp.Matrix(len(P),len(Q),lambda i,j:mon[P[i]^Q[j]])
def det(P):
    h = [[mon[p^q] for q in P] for p in P]
    if not h:
        return 1
    sign = prev = 1
    n = len(h)
    for k in range(n-1):
        if not h[k][k]:
            j = next((j for j in range(k+1,n) if h[j][k]), None)
            if j is None:
                return 0
            h[k],h[j] = h[j],h[k]
            sign = -sign
        row = h[k]
        piv = row[k]
        for i in range(k+1,n):
            u = h[i]
            v = u[k]
            for j in range(k+1,n):
                u[j] = (piv*u[j]-v*row[j])//prev
        prev = piv
    return sign*h[-1][-1]

def labels(m):
    return tuple(i for i in range(10) if m&(1<<i))
Z = strata(0,E)
blocks, order, corrections, info = [], [], [], []
rec = Fraction(1)
for f in sorted(set(Z.values())-{E}, key=lambda f:(rank[f],f)):
    G = top(f,E)
    local = strata(0,f)
    B = sorted(t for t,z in local.items() if z == f)
    U = sorted(t for t,z in local.items() if z != f)
    coeff = mat(B,U)*mat(U,U).inv() if U else sp.zeros(len(B),0)
    S = mat(B,B)-coeff*mat(U,B)
    blocks.append(sp.kronecker_product(mat(G,G),S))
    rec *= det(G)**len(B) * Fraction(det(list(local)),det(U))**len(G)
    for h in G:
        for i,t in enumerate(B):
            order.append(h|t)
            corrections.append([(h|s,coeff[i,j]) for j,s in enumerate(U) if coeff[i,j]])
    info.append((labels(f),len(G),len(B),len(U),str(S.det())))

pos = {t:i for i,t in enumerate(order)}
assert sorted(order) == sorted(t for t,z in Z.items() if z != E)
H = sp.eye(len(order))
for i,row in enumerate(corrections):
    for t,c in row:
        assert pos[t] < i
        H[i,pos[t]] = -c
delta = H*mat(order,order)*H.T - sp.diag(*blocks)
assert delta == sp.zeros(len(order))

pu, pv = det(order), det(sorted(Z))
rhs = prod(Fraction(1-mon[k]**2)**v for k,v in target(0,E).items())
assert pu == rec and pv and Fraction(pu,pv) == rhs
print("affine minor intervals, tested lifts:",tested,lifts)
print("root feasible, unbounded, bounded:",len(Z),len(order),len(Z)-len(order))
print("blocks (F, central topes, local bounded, local unbounded, det Schur):",info)
print("nonzero entries of exact congruence discrepancy:",delta.nnz() if hasattr(delta,"nnz") else sum(v!=0 for v in delta))
print("direct det(U) - recursion:",pu-rec)
print("D, from direct integer determinants:",Fraction(pu,pv))
print("signed exponents on 1-b_J^2:",sorted((labels(k),v) for k,v in target(0,E).items()))
a = 1<<1
inf_atom = min((f for f in L if le(a|g,f)),key=lambda f:rank[f])
Y = strata(a,E)
print("M/1 infinity parallel class:",labels(inf_atom^a),
      "feasible, unbounded, beta:",len(Y),sum(z!=E for z in Y.values()),beta(a,E))
```
