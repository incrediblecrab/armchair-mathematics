```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb

# Polynomials are integer coefficient lists, lowest degree first.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add(p, q):
    a = p[:] + [0] * max(0, len(q) - len(p))
    for i, x in enumerate(q):
        a[i] += x
    return trim(a)

def neg(p):
    return [-x for x in p]

def mul(p, q):
    if not p or not q:
        return []
    a = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        if x:
            for j, y in enumerate(q):
                a[i+j] += x*y
    return trim(a)

def binmul(p, e):
    if not p:
        return []
    a = p[:] + [0]*e
    for i, x in enumerate(p):
        a[i+e] -= x
    return a

def bindiv(p, e):
    if not p:
        return []
    a = p[:]
    assert len(a) > e
    for i in range(len(a)-e):
        a[i+e] += a[i]
    assert not any(a[-e:]), ("nonexact division", e, a[-e:])
    return trim(a[:-e])

def assemble(terms):
    # Sum t^shift * p * product_e (1-t^e)^f[e], then divide exactly.
    den = Counter()
    for shift, p, f in terms:
        for e, v in f.items():
            den[e] = max(den[e], -v)
    ans = []
    for shift, p, f in terms:
        ex = den.copy()
        ex.update(f)
        for e, v in sorted(ex.items()):
            assert v >= 0
            for _ in range(v):
                p = binmul(p, e)
        ans = add(ans, [0]*shift + p)
    for e, v in den.items():
        for _ in range(v):
            ans = bindiv(ans, e)
    return ans

@cache
def compositions(d, length):
    if length == 1:
        return ((d,),)
    return tuple((a,)+b for a in range(d+1)
                 for b in compositions(d-a, length-1))

@cache
def gaussian(a, b):
    if not 0 <= b <= a:
        return []
    if b == 0 or a == b:
        return [1]
    return add(gaussian(a-1, b-1), [0]*b + gaussian(a-1, b))

etas = [(), (1,), (2,), (1,1), (3,), (2,1)]

def pieri_weights(n):
    # Store Hall-Littlewood shapes by their column lengths.
    labels = [(n-sum(eta),)+eta for eta in etas]
    rows = []
    for i, eta in enumerate(etas):
        state = {(n-sum(eta),): [1]}
        for d in eta:
            nxt = {}
            for x, coeff in state.items():
                xp = x+(0,)
                for delta in compositions(d, len(xp)):
                    y = tuple(a+b for a,b in zip(xp, delta))
                    if any(y[h+1] > x[h] for h in range(len(x))):
                        continue
                    v = coeff
                    for h, inc in enumerate(delta):
                        if inc:
                            gap = y[h] - (y[h+1] if h+1 < len(y) else 0)
                            v = mul(v, gaussian(gap, inc))
                    key = tuple(a for a in y if a)
                    nxt[key] = add(nxt.get(key, []), v)
            state = nxt
        assert state[labels[i]] == [1] and set(state) <= set(labels[:i+1])
        rows.append(state)
    rem = {labels[-1]: [1]}
    weights = [[] for _ in labels]
    for i in reversed(range(len(labels))):
        w = rem.get(labels[i], [])
        weights[i] = w
        for key, v in rows[i].items():
            rem[key] = add(rem.get(key, []), neg(mul(w, v)))
    assert not any(rem.values())
    return weights

@cache
def strips(y, d):
    gaps = tuple(a-b for a,b in zip(y, y[1:]+(0,)))
    return tuple(tuple(a-b for a,b in zip(y, delta))
                 for delta in compositions(d, len(y))
                 if all(b <= g for b,g in zip(delta, gaps)))

@cache
def integral_step(y, x, k):
    # (c_y/c_x) psi_{y/x}: in changed rows outside changed columns,
    # b_x/b_y replaces the upper/lower c hooks by c' hooks.
    cols = {j for a,b in zip(y,x) for j in range(b,a)}
    f = Counter()
    def exponent(z, i, j, prime):
        arm = z[i]-j-1
        leg = sum(a > j for a in z[i+1:])
        return k*(arm+int(prime)) + leg + int(not prime)
    for i, a in enumerate(y):
        for j in range(a):
            if y[i] == x[i] and j not in cols:
                continue
            prime = j not in cols
            f[exponent(y, i, j, prime)] += 1
            if j < x[i]:
                f[exponent(x, i, j, prime)] -= 1
    return {e:v for e,v in f.items() if v}

def monomial_pair(lam, alpha, k):
    terms = []
    def visit(y, i, f):
        if i == len(alpha):
            shift = k*sum(a*(a-1)//2 for a in y)
            terms.append((shift, [1], f))
            return
        for x in strips(y, alpha[i]):
            g = f.copy()
            g.update(integral_step(y, x, k))
            visit(x, i+1, g)
    visit(lam, 0, Counter())
    return assemble(terms)

# Each entry is (monomial shape, sign, t-shift, denominator exponents).
# These evaluate omega(m_alpha)[Z/(1-t)] at the coefficient of Z^eta.
E = {
    (): [((),1,0,())],
    (1,): [((1,),1,0,(1,))],
    (2,): [((2,),-1,0,(2,)), ((1,1),1,0,(1,2))],
    (1,1): [((1,1),1,0,(1,1))],
    (3,): [((3,),1,0,(3,)), ((2,1),-1,0,(1,2)),
           ((2,1),-1,0,(3,)), ((1,1,1),1,0,(1,2,3))],
    (2,1): [((2,1),-1,0,(1,2)), ((1,1,1),1,0,(1,1,2))]
}
# Independent specialization check: m_alpha[1/(1-t)], without omega.
H = [
    E[()], E[(1,)],
    [((2,),1,0,(2,)), ((1,1),1,1,(1,2))],
    [((3,),1,0,(3,)), ((2,1),1,0,(1,2)), ((2,1),-1,0,(3,)),
     ((1,1,1),1,3,(1,2,3))]
]

def project(M, spec):
    return assemble([(shift, M[a] if sign == 1 else neg(M[a]),
                      {e:-v for e,v in Counter(ds).items()})
                     for a,sign,shift,ds in spec])

def run(r, k, weights, fac):
    lam = (r+2,r+2,r,r,2,1)
    n = sum(lam)
    cells = [(i,j) for i,a in enumerate(lam) for j in range(a)]
    A = sum(j for i,j in cells)
    M = {a:monomial_pair(lam, a, k)
         for a in ((),(1,),(2,),(1,1),(3,),(2,1),(1,1,1))}
    assert M[(2,1)] == monomial_pair(lam, (1,2), k)
    # Match the four highest powers of u in section 2.6's product
    # J_lambda[(1-u)/(1-t)] = product_(i,j) (t^i - t^(kj)*u).
    for j in range(4):
        expected = Counter(k*A + sum(i-k*c for i,c in S)
                           for S in combinations(cells, j))
        assert project(M, H[j]) == [expected[d] for d in range(max(expected)+1)]
    parts = [mul(w, project(M, E[eta])) for w,eta in zip(weights, etas)]
    S = []
    for p in parts:
        S = add(S, p)
    reduced = bindiv(bindiv(bindiv(S, 1), 1), 1)
    C = mul(fac, reduced)
    supp = [d for d,x in enumerate(C) if x]
    lo, hi = supp[0], supp[-1]
    bad = [d for d in supp if C[d] < 0]
    print("r,k,n", (r,k,n), "support", (lo,hi), "endpoints", (C[lo],C[hi]),
          "positive", sum(x > 0 for x in C), "gaps", hi-lo+1-len(supp),
          "negative", len(bad), "reduced_negative", sum(x<0 for x in reduced),
          "C(1)/(n-5)!", sum(reduced), flush=True)
    if bad:
        d = bad[0]
        vals = [sum(x*comb(d-i+2,2) for i,x in enumerate(mul(fac,p)[:d+1]))
                for p in parts]
        assert sum(vals) == C[d]
        print("COUNTEREXAMPLE", lam, (3,2)+(1,)*(n-5), k, d, C[d],
              "six contributions in eta order", vals, flush=True)

for r in (4,6,8):
    n = 4*r+7
    weights = pieri_weights(n)
    fac = [1]
    for i in range(1,n-4):
        fac = mul(fac, [1]*i)
    for k in (2,r,r+1):
        run(r, k, weights, fac)
```
