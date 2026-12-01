```python
from math import comb
from functools import cache
from itertools import product

def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0

def add(terms, d):
    a = [0]*(d+1)
    for s,f in terms:
        for i,v in enumerate(f):
            if v:
                assert i <= d
                a[i] += s*v
    return tuple(a)

@cache
def refined(n):
    # A: first descent forbidden; D: first descent required; Q: unrestricted.
    # All descent sets must be stable. Index i means first letter i+1.
    if n == 1:
        return [(1,)], [(0,)], [(1,)]
    a,_,q = refined(n-1)
    d = n//2
    A = [add(((1,f) for f in q[i:]),d) for i in range(n)]
    D = [add(((1,(0,)+f) for f in a[:i]),d) for i in range(n)]
    Q = [add([(1,x),(1,y)],d) for x,y in zip(A,D)]
    return A,D,Q

def cone_formula(k,p,q,h):
    A,D,Q = refined(k)
    P = refined(k+1)[0]
    # Remove q*k*h copies of P[0] = sum Q at level k.
    # The coefficient at P[0] before removal is C(p+q-1,k)-C(p-1,k).
    terms = []
    for i in range(k):
        w = C(p+q-1-i,k-i)-C(p-1-i,k-i)-(q*k*h if i==0 else 0)
        assert w >= 0
        terms.append((w,P[i]))
    for i in range(k):
        terms.extend([(q*h*(k-1-i),Q[i]),(q*h,D[i])])
    return add(terms,k//2)

def flags(k,p,q,h):
    # Literal descent through types of product flats. For a fixed upper flat
    # enumerate lower flats; equality in either component is permitted.
    def lower_N(u):
        if u == k+1:  # N top
            return [(k+1,1),(k,h),(k-1,C(p,k-1)-k*h)] + [
                    (a,C(p,a)) for a in range(k-1)]
        if u == k:    # marked hyperplane
            return [(u,1)] + [(a,C(k,a)) for a in range(k-1)]
        return [(a,C(u,a)) for a in range(u+1)]
    def rank(u):
        return min(u,k-1) if u<=k else k
    @cache
    def below(u,b,mask):
        if not mask:
            return 1
        r = mask.bit_length()
        return sum(m*C(b,r-rank(v))*below(v,r-rank(v), mask^(1<<(r-1)))
                   for v,m in lower_N(u) if m and 0<=r-rank(v)<=b)
    f = [below(k+1,q,s) for s in range(1<<k)]
    for i in range(k):
        for s in range(1<<k):
            if s & (1<<i):
                f[s] -= f[s^(1<<i)]
    g = [0]*(1+k//2)
    for s in range(1<<(k-1)):
        if not s & (s<<1):
            g[s.bit_count()] += f[((1<<k)-1)^s]
    return tuple(g)

cases=0
for k,p,q in product(range(5,11),(17,19),(2,5,21)):
    H = C(p,k)//p
    for h in sorted({1,H//2,H}):
        f = flags(k,p,q,h)
        g = cone_formula(k,p,q,h)
        assert f==g,(k,p,q,h,f,g)
        cases+=1
        if p==17 and q==2 and h==H:
            print("full packing k,p,q,h",k,p,q,h,"gamma",g)
print("independent flag-vector/cone identities:",cases)
for k in range(5,61):
    A,D,Q=refined(k)
    P=refined(k+1)[0]
    assert add(((1,f) for f in Q),k//2)==add([(1,P[0])],k//2)
    # D[k,i] is the z-weighted prefix of A[k-1,j]. Sum of D[k,i]
    # supplies the exceptional chains whose first letter is the coloop.
    S=add([(k-1-i,f) for i,f in enumerate(Q)]+[(1,f) for f in D],k//2)
    assert S[0]==k-1 and all(v>0 for v in S)
print("first-descent decomposition checked through k=60")
```
