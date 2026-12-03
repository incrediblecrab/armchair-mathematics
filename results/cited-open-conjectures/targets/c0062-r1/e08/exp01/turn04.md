```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product, accumulate, zip_longest
from math import comb, factorial, prod

def dom(w, a):
    return sum(w) == sum(a) and all(
        x >= y for x, y in zip_longest(accumulate(w), accumulate(a), fillvalue=sum(w))
    )

@cache
def hooks(w):
    return {(i, j): (v-j-1, sum(u > j for u in w[i+1:]))
            for i, v in enumerate(w) for j in range(v)}

@cache
def branches(w, r):
    # Horizontal-strip branching for P, independent of the vertical Pieri recursion.
    out = []
    for padded in product(*(range(v, u+1) for u, v in zip(w, w[1:]+(0,)))):
        if sum(w)-sum(padded) != r:
            continue
        p = tuple(u for u in padded if u)
        rows = {i for i in range(len(w)) if w[i] != padded[i]}
        cols = {j for i in rows for j in range(padded[i], w[i])}
        f = Counter()
        for (i, j), (a, l) in hooks(p).items():
            if i in rows and j not in cols:
                A, L = hooks(w)[i, j]
                f.update([(a,l+1), (A+1,L)])
                f.subtract([(a+1,l), (A,L+1)])
        out.append((p, tuple(sorted((a,l,e) for (a,l),e in f.items() if e))))
    return out

def projection_weights(w, mu, t):
    # Reverse the transfers in [z^mu] Delta_t(z) J_w(z), from (4.2).
    # Process donors right-to-left: by the time j is processed it has
    # already received all the units that could come from a later index.
    table = {mu:1}
    for j in reversed(range(1, len(mu))):
        for i in range(j):
            nxt = defaultdict(int)
            for a, c in table.items():
                nxt[a] += c
                v = list(a)
                m = (t-1)*c
                for _ in range(a[j]):
                    v[i] += 1
                    v[j] -= 1
                    nxt[tuple(v)] += m
                    m *= t
            table = nxt
    weights = Counter()
    for a,c in table.items():
        p = tuple(sorted((x for x in a if x), reverse=True))
        if dom(w,p):
            weights[p] += c
    return weights

def evaluate(w, weights, q, t):
    @cache
    def factor(a,l):
        return 1-q**a*t**l

    @cache
    def edge(f):
        return Fraction(prod(factor(a,l)**e for a,l,e in f if e>0),
                        prod(factor(a,l)**(-e) for a,l,e in f if e<0))

    @cache
    def mono(v,a):
        if len(v)>len(a) or not dom(v,a):
            return 0
        if len(a)<=1:
            return 1
        return sum(edge(f)*mono(p,a[:-1]) for p,f in branches(v,a[-1]))

    c = prod(factor(a,l+1) for a,l in hooks(w).values())
    value = Fraction(c*sum(m*mono(w,p) for p,m in weights.items()))
    assert value.denominator == 1
    mono.cache_clear()
    return value.numerator

def interpolate(vals):
    # Integer polynomial from values at 2,3,... in the ordinary power basis.
    out, falling = [0]*len(vals), [1]
    for j in range(len(vals)):
        v,r = divmod(vals[0], factorial(j))
        assert not r
        for i,c in enumerate(falling):
            out[i] += v*c
        falling = [a-(2+j)*b for a,b in zip([0]+falling,falling+[0])]
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return out

def verify(w,mu,expected_L,expected_vec,expected_value):
    n = sum(w)
    # B is polynomial (integral form and unitriangular HL conversion).
    # Each horizontal branching ratio b_p(s)/b_v(s) has degree zero
    # at either q=infinity or t=infinity with the other parameter generic.
    # c_w contributes at most sum arm in q, sum(leg+1) in t.
    # Delta_t contributes at most n(mu) in t, by the total transfer distance.
    Q = sum(a for a,l in hooks(w).values())
    T = sum(l+1 for a,l in hooks(w).values()) + sum(i*x for i,x in enumerate(mu))
    grid = []
    for t in range(2,T+3):
        weights = projection_weights(w,mu,t)
        grid.append(interpolate([evaluate(w,weights,q,t) for q in range(2,Q+3)]))
    M = { (i,j):c for i in range(Q+1)
          for j,c in enumerate(interpolate([r[i] for r in grid])) if c }
    L = max(j for i,j in M)
    assert L == expected_L
    q,t = Q+5,T+7
    assert sum(c*q**i*t**j for (i,j),c in M.items()) == evaluate(w,projection_weights(w,mu,t),q,t)

    def boundary(k):
        return sum(c*comb(n-1+(5-i)*k-j,n-1) for (i,j),c in M.items() if (5-i)*k>=j)

    vals = [boundary(L+1+s) for s in range(n)]
    vec = []
    while vals:
        vec.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    assert tuple(vec) == expected_vec+(0,)*(n-len(expected_vec))
    value = boundary(1009)
    assert value == expected_value
    print("Independent (4.2) projection:",w,mu,"deg_q",max(i for i,j in M),
          "deg_t",L,"nonzero numerator terms",len(M),"h=5 r=0 Newton",vec,
          "[t^5045] at k=1009",value,flush=True)

verify((5,3,2,1),(3,3,2,2,1),28,
       (150165913,26526187,3622298,358902,22960,712),6243628771018025)
verify((5,4,2,1),(4,3,2,2,1),29,
       (1817606264,368448517,60183211,7612629,699787,41594,1200),1781417460459503681)
```
