```python
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod
from operator import itemgetter
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form, smith_normal_form

I = np.eye(6, dtype=np.int64)
C = 2*I
for i, j in [(0,2), (2,3), (1,3), (3,4), (4,5)]:
    C[i,j] = C[j,i] = -1
S = [I - np.outer(C[:,i], I[i]) for i in range(6)]

def orbit(v):
    seen = {tuple(v)}
    todo = [v]
    for x in todo:
        for s in S:
            y = s @ x
            if tuple(y) not in seen:
                seen.add(tuple(y))
                todo.append(y)
    return np.array(sorted(seen))

weights = orbit(I[0])
wi = {tuple(v):i for i,v in enumerate(weights)}
roots = orbit(C[:,0])
K = np.array((3*sp.Matrix(C.tolist()).inv()).tolist(), dtype=np.int64)
assert np.array_equal(K @ C, 3*I)
roots = np.array([a for a in roots if min(K @ a) >= 0])
b = roots @ K.T // 3
assert len(weights) == 27 and len(roots) == 36
ri = {tuple(sign*a):i for i,a in enumerate(roots) for sign in (-1,1)}
reflect = [[ri[tuple(v-int(b[i] @ v)*a)] for v in roots]
           for i,a in enumerate(roots)]
edges = []
for i,a in enumerate(roots):
    edges.append([(j,k) for j,v in enumerate(weights)
                  if (k := wi[tuple(v-int(b[i] @ v)*a)]) > j])

gen = [bytes(wi[tuple(s @ v)] for v in weights) for s in S]
tabs = [p + bytes(range(27,256)) for p in gen]
gets = [itemgetter(*p) for p in gen]
one = bytes(range(27))
word = {one:b''}
queue = deque([one])
while queue:
    p = queue.popleft()
    for i,t in enumerate(tabs):
        a = p.translate(t)
        if a not in word:
            word[a] = word[p] + bytes([i])
            queue.append(a)
W = len(word)
assert W == 51840
seen = set()
classes = []
for p in word:
    if p in seen:
        continue
    cl = [p]
    seen.add(p)
    for a in cl:
        for get,t in zip(gets,tabs):
            z = bytes(get(a)).translate(t)
            if z not in seen:
                seen.add(z)
                cl.append(z)
    classes.append((p,len(cl)))
assert len(classes) == 25 and sum(n for p,n in classes) == W

def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u

def horner(coeff, q):
    n = 0
    for a in coeff:
        n = n*q+a
    return n

def class_terms(p):
    M = I.copy()
    for i in word[p]:
        M = S[i] @ M
    assert bytes(wi[tuple(M @ v)] for v in weights) == p
    rp = [ri[tuple(M @ a)] for a in roots]
    orbs = []
    oi = {}
    for j in range(36):
        if j in oi:
            continue
        orb = []
        while j not in oi:
            oi[j] = len(orbs)
            orb.append(j)
            j = rp[j]
        orbs.append(orb)
    k = len(orbs)
    need = [[sum(1 << t for t in {oi[reflect[a][b0]] for a in x for b0 in y})
             for y in orbs] for x in orbs]

    @lru_cache(None)
    def close(m):
        done = 0
        while m:
            u = m & -m
            i = u.bit_length()-1
            done |= u
            m ^= u
            for j in bits(done):
                m |= need[i][j] & ~done
        return done

    masks = [0]
    known = {0}
    for m in masks:
        for j in bits(((1 << k)-1) ^ m):
            t = close(m | (1 << j))
            if t not in known:
                known.add(t)
                masks.append(t)

    def missed(inds):
        parent = list(range(27))
        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for i in inds:
            for a,z in edges[i]:
                parent[find(a)] = find(z)
        return int(all(find(j) != find(p[j]) for j in range(27)))

    MW = sp.Matrix(M.tolist())
    charX = tuple(map(int,MW.charpoly().all_coeffs()))
    cs = []
    terms = Counter()
    for m in sorted(masks, key=int.bit_count):
        inds = [i for j in bits(m) for i in orbs[j]]
        c = missed(inds) - sum(v for a,v in cs if a & m == a)
        if not c:
            continue
        cs.append((m,c))
        if not m:
            terms[((1,), (1,))] += c
            continue
        sub = {tuple(b[i]) for i in inds}
        simple = [i for i in inds if not any(tuple(b[i]-b[j]) in sub for j in inds)]
        A = sp.Matrix(roots[simple].T.tolist())
        r = A.cols
        rows = A.T.rref()[1]
        assert len(rows) == r
        cols = list(range(r))
        U = A.extract(rows,cols).inv() * (MW*A).extract(rows,cols)
        assert A*U == MW*A and all(x.is_Integer for x in U)
        d = tuple(map(int,U.charpoly().all_coeffs()))
        sn = smith_normal_form(A,domain=sp.ZZ)
        e = abs(int(sn[r-1,r-1]))
        tor = [1]*e
        if e > 1:
            for h in range(e):
                q = e+h
                H = hermite_normal_form((q*sp.eye(6)-MW).row_join(A))
                index = prod(int(H[i,i]) for i in range(6))
                tor[h],rem = divmod(index*horner(d,q),horner(charX,q))
                assert rem == 0 and tor[h] > 0
        terms[(d,tuple(tor))] += c
    return terms, charX, len(masks)

def val(terms,q):
    return sum((Fraction(c*t[q % len(t)],horner(d,q))
                for (d,t),c in terms.items()),Fraction())

total = Counter()
rows4 = []
for p,size in classes:
    if any(i == j for i,j in enumerate(p)):
        continue
    terms, charX, nmasks = class_terms(p)
    order4 = horner(charX,4)
    bad4 = order4 * val(terms,4)
    assert bad4.denominator == 1 and 0 <= bad4 <= order4
    rows4.append((tuple(i+1 for i in word[p]),size,int(bad4),order4))
    for key,c in terms.items():
        total[key] += size*c
    print("class: word, size, missed and total in T(4):",rows4[-1],
          "closed sets:",nmasks,flush=True)

total = {k:c for k,c in total.items() if c}
period = lcm(*(len(t) for d,t in total))
weyl = Fraction(sum(n for p,n in classes if all(i != j for i,j in enumerate(p))),W)
print("Weyl limit",weyl,"torsion period",period)
degree = lambda q: (q**9-1)*(q**12-1)//((q-1)*(q**4-1))
target = Fraction(89,325)
for q in [4,7,13,16,19,25,31,37,49,64,256]:
    delta = val(total,q)/W
    group = q**36*prod(q**i-1 for i in [2,5,6,8,9,12])//gcd(q-1,3)
    assert (delta*group).denominator == 1
    print("q, degree, delta, gap:",q,degree(q),delta,delta-target)
    if q == 4 or delta < target:
        print("D, |G|:",int(delta*group),group)

x = sp.symbols("x")
def poly(d):
    return sp.Poly.from_list(list(d),x,domain=sp.ZZ)
D = poly((1,))
for d,t in total:
    D = D.lcm(poly(d))
multipliers = {d:D.exquo(poly(d)) for d,t in total}
delta4 = val(total,4)/W
for h in range(lcm(period,3)):
    if h % 3 != 1:
        continue
    N = sp.Poly(0,x,domain=sp.ZZ)
    for (d,t),c in total.items():
        N += (c*t[h % len(t)])*multipliers[d]
    f,g = sp.fraction(sp.cancel(N.as_expr()/(W*D.as_expr())))
    print("branch",h,"mod",lcm(period,3),"numerator coefficients descending",
          sp.Poly(f,x).all_coeffs(),"denominator",sp.factor(g))
    for base,bound in [(4,target),(7,delta4)]:
        diff = bound.denominator*N-bound.numerator*W*D
        coeff = diff.shift(base).all_coeffs()
        print("shift",base,"bound",bound,"all coefficients positive:",
              all(v>0 for v in coeff),"minimum coefficient",min(coeff),flush=True)
```
