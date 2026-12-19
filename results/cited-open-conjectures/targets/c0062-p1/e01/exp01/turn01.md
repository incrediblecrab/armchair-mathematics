```python
from collections import Counter
from itertools import accumulate, permutations
from math import comb, prod
from sympy import ZZ, factor
from sympy.polys.rings import ring

R, q, t = ring("q,t", ZZ)
zero, one = R.zero, R.one

def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(min(n, cap), 0, -1):
        for rest in partitions(n-i, i):
            yield (i,) + rest

def dominates(a, b):
    return all(sum(a[:r]) >= sum(b[:r]) for r in range(1, len(b)+1))

def cell_product(a):
    return prod((1 - q**(w-j) * t**(1+sum(v >= j for v in a[i+1:]))
                 for i, w in enumerate(a) for j in range(1, w+1)), start=one)

def at_zero(f):
    return R.from_dict({(0,j): c for (i,j), c in f.items() if i == 0})

def at_diagonal(f):
    return sum((c*t**(i+j) for (i,j), c in f.items()), zero)

def quotient(f, k, n):
    a = [0] * (1 + max(k*i+j for i,j in f))
    for (i,j), c in f.items():
        a[k*i+j] += int(c)
    while a and not a[-1]:
        a.pop()
    for _ in range(n):
        if not a:
            break
        a = list(accumulate(a))
        assert a.pop() == 0, ("nonzero division remainder", k)
    return a

def experiment(lam):
    n = sum(lam)
    parts = [a for a in partitions(n,n) if dominates(lam,a)]
    assert parts[0] == lam
    size = len(parts)
    index = {a:i for i,a in enumerate(parts)}
    delta = tuple(range(n-1,-1,-1))
    exp = [sum((q**x * t**y for x,y in zip(a+(0,)*(n-len(a)),delta)), zero)
           for a in parts]
    perms = [(u, (-1)**sum(x < y for i,x in enumerate(u) for y in u[i+1:]))
             for u in permutations(delta)]

    # M[v,h]=[s_v]m_h, D[v,h]=[s_v]D_1 m_h. Multiply by the Vandermonde
    # and extract x^(v+delta); D_1 shifts one variable by q and shifts
    # that same variable by t in the Vandermonde.
    M, D = [], []
    for v,a in enumerate(parts):
        target = tuple(x+y for x,y in zip(a+(0,)*(n-len(a)),delta))
        m, d = [0]*size, [Counter() for _ in parts]
        for u,sgn in perms:
            if any(y > x for x,y in zip(target,u)):
                continue
            alpha = tuple(x-y for x,y in zip(target,u))
            h = index.get(tuple(sorted((x for x in alpha if x), reverse=True)))
            if h is None:
                continue
            m[h] += sgn
            for ij in zip(alpha,u):
                d[h][ij] += sgn
        d = [R.from_dict({ij:c for ij,c in z.items() if c}) for z in d]
        assert m[v] == 1 and d[v] == exp[v]
        assert not any(m[v+1:]) and not any(d[v+1:])
        M.append(m)
        D.append(d)

    # Solve the triangular eigenproblem directly for the integral form,
    # whose leading monomial coefficient is the cell product.
    HL = []
    for h,eta in enumerate(parts):
        c = cell_product(eta)
        row = [zero]*size
        row[h] = c
        for v in range(h+1,size):
            if dominates(eta,parts[v]):
                num = sum((row[j]*(D[v][j]-exp[h]*M[v][j])
                           for j in range(h,v) if row[j]), zero)
                row[v] = num.exquo(exp[h]-exp[v])
        if h == 0:
            J = row
        HL.append([at_zero(x).exquo(at_zero(c)) for x in row])

    def to_HL(row):
        out = []
        for v in range(size):
            assert HL[v][v] == one
            out.append(row[v]-sum((out[j]*HL[j][v] for j in range(v)), zero))
        return out

    A = to_HL(J)
    schur = []
    for v in range(size):
        schur.append((1 if v == 0 else 0)-sum(M[v][j]*schur[j] for j in range(v)))
    K = to_HL([x*one for x in schur])
    assert A[0] == cell_product(lam)
    assert all(not at_zero(f) for f in A[1:])
    assert all(at_diagonal(f) == g*at_diagonal(A[0]) for f,g in zip(A,K))
    assert A[index[(1,)*n]] == q**sum(w*(w-1)//2 for w in lam) * prod(
        (1-t**r for r in range(1,n+1)), start=one)

    Bvals, kvalues, totals = Counter(), set(), Counter()
    min_on_support, max_degree = None, 0
    first_negative = None
    for mu,f in zip(parts[1:],A[1:]):
        if not f:
            totals["identically zero pairs"] += 1
            continue
        B = max(j for i,j in f)
        Bvals[B] += 1
        ks = sorted(set(range(11,33)) | {2*B+11,4*B+13})
        kvalues.update(ks)
        totals["nonzero pairs"] += 1
        totals["pairs with negative numerator terms"] += any(c < 0 for c in f.values())
        for k in ks:
            a = quotient(f,k,n)
            totals["distinct pair-k tests"] += 1
            totals["negative quotient coefficients"] += sum(c < 0 for c in a)
            totals["nonzero quotient coefficients"] += sum(c != 0 for c in a)
            if a:
                lo = next(i for i,c in enumerate(a) if c)
                m = min(a[lo:])
                min_on_support = m if min_on_support is None else min(min_on_support,m)
                max_degree = max(max_degree,len(a)-1)
            if first_negative is None and any(c < 0 for c in a):
                d = next(i for i,c in enumerate(a) if c < 0)
                certificate = sum(int(c)*comb(d-k*i-j+n-1,n-1)
                                  for (i,j),c in f.items() if k*i+j <= d)
                assert certificate == a[d]
                first_negative = (lam,mu,k,d,certificate,
                                  sorted((i,j,int(c)) for (i,j),c in f.items()))
    print("lambda",lam,"strict targets",size-1,"B histogram",sorted(Bvals.items()))
    print("k outside 11..32",sorted(kvalues-set(range(11,33))),
          "min between first and last nonzero",min_on_support,"max degree",max_degree)
    print(dict(totals))
    print("example A for mu =",parts[1],":",factor(A[1].as_expr()))
    if first_negative is not None:
        print("NEGATIVE (lambda,mu,k,d,value,numerator triples)",first_negative)
    print(flush=True)

for lam in [(3,2,1),(4,2,1),(4,3,1)]:
    experiment(lam)
```
