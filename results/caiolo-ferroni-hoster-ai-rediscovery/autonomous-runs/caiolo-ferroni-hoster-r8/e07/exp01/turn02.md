```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod
import sympy as sp

Q = sp.Symbol("q")
X = sp.Symbol("z")

# A model lists the dimensions at each of the three distinct marks.
from itertools import combinations_with_replacement
models = [((a,), (b,), (c,)) for a,b,c in combinations_with_replacement((1,2,3),3)]
models += [((1,1),(1,),(1,)), ((1,1),(1,1),(1,)),
           ((1,1),(1,1),(1,1)), ((1,)*5,(1,),(1,)),
           ((2,2),(2,),(2,)), ((3,3),(3,),(3,)), ((3,3),(1,1),(2,))]

@cache
def gb(q,n,k):
    if k < 0 or n < k:
        return 0
    if k == 0 or n == k:
        return 1
    return gb(q,n-1,k-1) + q**k * gb(q,n-1,k)

@cache
def trace(q,C,l,v,k,j):
    # Of k still relevant distinct marks containing L, exactly a specified j
    # are to contain L'. Invert the inclusive counts on the Boolean lattice.
    def dim(t):
        return 3 - (min(t,2) if C else t)
    return sum((-1)**(t-j)*comb(k-j,t-j)*gb(q,dim(t)-l,v-l)
               for t in range(j,k+1))

weight_ids = {}
nodes = []

@cache
def node(C,l,inactive,groups):
    if C and len(groups) < 3:
        return node(False,l,inactive,groups)
    k = len(groups)
    n = inactive + sum(groups,())
    owner = (-1,)*len(inactive) + tuple(i for i,A in enumerate(groups) for _ in A)
    corank = 3-l+sum(n)
    assert corank > 0
    terms = Counter()
    for v in range(l,4):
        for mask in range(1<<k):
            j = mask.bit_count()
            # Trace counts have degree at most two, so this skips only identities.
            if all(trace(q,C,l,v,k,j) == 0 for q in (3,5,7)):
                continue
            fresh = tuple(i >= 0 and bool(mask & (1<<i)) for i in owner)
            for b in product(*(range(d+1) for d in n)):
                d = v-l+sum(b)
                if d == 0 or d == corank:
                    continue
                free, marked = [], [[] for _ in groups]
                factors = []
                for ni,bi,fi,i in zip(n,b,fresh,owner):
                    if bi:
                        factors.append((ni,bi,fi))
                    if ni != bi:
                        if fi and bi == 0:
                            marked[i].append(ni)
                        else:
                            free.append(ni-bi)
                target = node(C,v,tuple(sorted(free)),
                              tuple(sorted(tuple(sorted(a)) for a in marked if a)))
                spec = (C,l,v,k,j,tuple(sorted(factors)))
                w = weight_ids.setdefault(spec,len(weight_ids))
                terms[d,target,w] += 1
    idx = len(nodes)
    nodes.append((corank, tuple((d,i,w,t) for (d,i,w),t in terms.items())))
    return idx

roots = {(s,C):node(C,0,(),tuple(sorted(s))) for s in models for C in (True,False)}
specs = sorted(weight_ids,key=weight_ids.get)
print("recurrence states, transition weights:",len(nodes),len(specs),flush=True)

def dimensions(s):
    return sum(s,())

def bound(s):
    # On a chain, successive projected Gaussian choices cost at most
    # sum binom(n_i,2) in q-degree, trace choices cost <= binom(3,2),
    # and graph extensions cost <= 3 sum n_i.
    return 3+sum(3*n+comb(n,2) for n in dimensions(s))

def gammas(q):
    weights = []
    for C,l,v,k,j,factors in specs:
        m = 3-v
        w = trace(q,C,l,v,k,j)
        for ni,bi,restricted in factors:
            w *= gb(q,ni,bi)*(q**(m*bi) -
                             (q**((m-1)*bi) if restricted else 0))
        weights.append(w)
    rmax = max(3+sum(dimensions(s)) for s in models)
    points = q*q+q+1 + max(sum(q*q*(q**n-1) for n in dimensions(s)) for s in models)
    # Each gamma coefficient counts a subset of maximal labelled flags.
    bits = 1+rmax*points.bit_length()
    Z = 1<<bits
    U = [1,1]
    for i in range(2,rmax+1):
        U.append(U[-1]-Z*U[-2])
    signed = [(-1)**(d+1)*u for d,u in enumerate(U)]
    vals = []
    for c,row in nodes:
        by_d = [0]*c
        for d,i,w,t in row:
            by_d[d] += vals[i]*(weights[w]*t)
        # [d+1]_x/(1+x)^d = U_d(x/(1+x)^2).
        # Combine R_{s,top} with the top summand of BH*=R separately.
        vals.append((-1)**(c+1)*U[c-1] + sum(signed[d]*by_d[d] for d in range(1,c)))
    ans = {}
    for key,i in roots.items():
        degree = (nodes[i][0]-1)//2
        value = vals[i]
        assert 0 < value < Z**(degree+1)
        ans[key] = tuple((value>>(bits*j)) & (Z-1) for j in range(degree+1))
        assert min(ans[key]) > 0
    return ans

Dmax = max(map(bound,models))
primes = list(sp.primerange(2,1000))[:Dmax+2]
samples = [gammas(q) for q in primes]
print("prime specializations finished:",len(primes),flush=True)

def interpolate(xs,ys):
    vals = list(ys)
    coefs = [vals[0]]
    for d in range(1,len(xs)):
        nums = [b-a for a,b in zip(vals,vals[1:])]
        den = [b-a for a,b in zip(xs,xs[d:])]
        assert all(n%h == 0 for n,h in zip(nums,den))
        vals = [n//h for n,h in zip(nums,den)]
        coefs.append(vals[0])
    p = sp.Poly(0,Q,domain=sp.ZZ)
    for t,b in reversed(list(zip(xs,coefs))):
        p = p*sp.Poly(Q-t,Q) + b
    return p

def leading_bezout(p):
    m = len(p)-1
    deriv = [(i+1)*p[i+1] for i in range(m)] + [0]
    A = [[0]*m for _ in range(m)]
    # Coefficient matrix of (p(z)p'(w)-p(w)p'(z))/(z-w).
    for i in range(1,m+1):
        for j in range(i):
            c = p[i]*deriv[j]-p[j]*deriv[i]
            for t in range(i-j):
                A[i-1-t][j+t] += c
    orig = [r[:] for r in A]
    prev = 1
    minors = []
    for k in range(m):
        pivot = A[k][k]
        minors.append(pivot)
        if not pivot:
            B = sp.Matrix(orig)
            return [int(B[:j,:j].det()) for j in range(1,m+1)]
        for i in range(k+1,m):
            for j in range(i,m):
                A[i][j] = (pivot*A[i][j]-A[k][i]*A[k][j])//prev
        prev = pivot
    return minors

def horner(a,t):
    v = 0
    for b in a:
        v = v*t+b
    return v

def diff_signs(vals):
    first = []
    while vals:
        first.append(vals[0])
        vals = [b-a for a,b in zip(vals,vals[1:])]
    return min(first),sum(c>0 for c in first),sum(c<0 for c in first)

certs = []
small = {}
for (s,C),_ in roots.items():
    D = bound(s)
    cols = list(zip(*(v[s,C] for v in samples)))
    raw = [interpolate(primes[:D+1],col[:D+1]) for col in cols]
    assert all(f.eval(primes[-1]) == col[-1] for f,col in zip(raw,cols))
    if s == ((1,),(1,),(1,)):
        small[C] = raw
    common = raw[0]
    for p in raw[1:]:
        common = sp.gcd(common,p)
    polys = [p.exquo(common) for p in raw]
    coefs = [list(map(int,p.all_coeffs())) for p in polys]
    m = len(coefs)-1
    e = max(p.degree() for p in polys)
    # The kth leading minor is a polynomial of degree at most 2*k*e.
    # Positive initial value and nonnegative forward differences at q0
    # certify positivity at EVERY integer q>=q0, in the binomial basis.
    rows = [leading_bezout([horner(a,t) for a in coefs])
            for t in range(2,21+2*m*e)]
    result = []
    for k in range(1,m+1):
        degree = 2*k*e
        cert = None
        for start in (2,3,5,10,20):
            values = [row[k-1] for row in rows[start-2:start-2+degree+1]]
            if values[0] <= 0 or any(row[k-1]<=0 for row in rows[:start-2]):
                continue
            mn,pos,neg = diff_signs(values)
            if neg == 0:
                cert = (start,pos)
                break
        result.append(cert)
    certs.append((s,C,result))
    print("model",s,"concurrent",C,"reduced degree in q",e,
          "Bezout minors (shift,#positive differences)",result,flush=True)

print("all-integer-field-size certificates",sum(all(v) for _,_,v in certs),
      "of",len(certs))
print("one-dimensional triple, exact gamma_ind-gamma_con:",
      [sp.factor((b-a).as_expr()) for a,b in zip(small[True],small[False])])
for C in (True,False):
    print("one-dimensional triple",C,"gamma:",
          [sp.factor(p.as_expr()) for p in small[C]])
```
