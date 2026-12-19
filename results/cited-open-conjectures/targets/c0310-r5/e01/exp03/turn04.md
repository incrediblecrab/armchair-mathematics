```python
from math import comb, factorial, prod
from time import monotonic
from sympy.external.gmpy import MPZ

# Test higher orders, including every coefficient around the targeted T-1.
# Use the same signed last-column cofactors, computed in O(r^2) at each node.
gaps = (2, 3, 8, 32, 96, 256)
start = monotonic()

def dot(c, m, n):
    return sum(x*y for x,y in zip(c, m[n:n+len(c)]))

def cofactor_vectors(m, r):
    # C = coefficients of H_k times the kth monic orthogonal polynomial.
    # H_k is the leading k-by-k determinant. E skips row k instead
    # of row k+1; it has zero x^k coefficient and the same orthogonality.
    old, C = [], [MPZ(1)]
    H, U = MPZ(1), MPZ(0)
    for k in range(r):
        Hnew = dot(C,m,k)
        Unew = dot(C,m,k+1)
        pad = C+[0]
        E = [0]+C
        for i in range(k+1):
            v = U*C[i] - (Hnew*old[i] if i<k else 0)
            q,rem = divmod(v,H)
            assert rem == 0
            E[i] += q
        assert E[k] == 0 and E[-1] == H
        if k == r-1:
            return C,E
        nxt = []
        for x,y in zip(E,pad):
            q,rem = divmod(Hnew*x-Unew*y,H)
            assert rem == 0
            nxt.append(q)
        old,C,H,U = C,nxt,Hnew,Unew
        if H == 0:
            return None

def bareiss(a):
    sign, prev = 1, MPZ(1)
    for k in range(len(a)-1):
        p = next((i for i in range(k,len(a)) if a[i][k]),None)
        if p is None:
            return 0
        if p!=k:
            a[k],a[p] = a[p],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,len(a)):
            u = a[i][k]
            for j in range(k+1,len(a)):
                a[i][j] = (pivot*a[i][j]-u*a[k][j])//prev
        prev = pivot
    return sign*a[-1][-1]

def direct(m,r,e,g):
    I = [*range(r-1),r-1+e]
    J = [*range(r-1),r-1+g]
    return bareiss([[m[i+j] for j in J] for i in I])

def interpolate(v):
    c = []
    f = MPZ(1)
    while v:
        q,rem = divmod(v[0],f)
        assert rem == 0
        c.append(q)
        f *= len(c)
        v = [y-x for x,y in zip(v,v[1:])]
    p = [c[-1]]
    for j in range(len(c)-2,-1,-1):
        p = [c[j]-j*p[0]]+[x-j*y for x,y in zip(p,p[1:])]+[p[-1]]
    return p

def run(r):
    cases = {(e,g):r*(r-1)+e+g for e in (0,1) for g in gaps}
    N = 2*r-1+max(gaps)
    factors = [[(h*(n+1-h),(n+1-2*h)**2) for h in range(1,n//2+1)]
               for n in range(N+1)]
    samples = {key:[] for key in cases}
    for z in range(max(cases.values())//2+1):
        m = [MPZ(((n+1)//2 if n%2 else 1)*prod(a+b*z for a,b in f))
             for n,f in enumerate(factors)]
        co = cofactor_vectors(m,r)
        for (e,g),D in cases.items():
            if 2*z<=D:
                v = dot(co[e],m,r-1+g) if co is not None else direct(m,r,e,g)
                samples[e,g].append(v)
                if z==1 and g==3:
                    assert v==direct(m,r,e,g)
    ones = [MPZ((n+1)**n) for n in range(N+1)]
    co1 = cofactor_vectors(ones,r)
    negative_gamma = zero_gamma = ordinary_zeros = 0
    for (e,g),D in cases.items():
        p = interpolate(samples[e,g])
        assert sum(x*2**(D-2*j) for j,x in enumerate(p))==dot(co1[e],ones,r-1+g)
        negative_gamma += sum(x<0 for x in p)
        zero_gamma += p.count(0)
        if min(p)<0 or p[0]<=0:
            for k in range(D//2+1):
                c = sum(p[j]*comb(D-2*j,k-j) for j in range(k+1))
                if c<0:
                    print("NEGATIVE",dict(r=r,e=e,g=g,I=[*range(r-1),r-1+e],
                          J=[*range(r-1),r-1+g],a_degree=D-k,b_degree=k,
                          coefficient=int(c)),flush=True)
                    raise SystemExit
                ordinary_zeros += (1 if 2*k==D else 2)*int(c==0)
    print("r",r,"minors",len(cases),"ordinary coeffs",sum(d+1 for d in cases.values()),
          "negative gamma coeffs",negative_gamma,"zero gamma coeffs",zero_gamma,
          "ordinary zeros",ordinary_zeros,"elapsed_seconds",int(monotonic()-start),flush=True)

for r in (17,20,24,28,32):
    tick = monotonic()
    run(r)
    if monotonic()-start + 2.8*(monotonic()-tick)>285:
        break
```
