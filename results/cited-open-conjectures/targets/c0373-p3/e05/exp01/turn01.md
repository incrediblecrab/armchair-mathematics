```python
from math import comb, factorial, prod
from fractions import Fraction as F
from functools import cache
from collections import Counter

@cache
def fac(n):
    return factorial(n)

@cache
def occupation(n, k):
    # n! times the stated alternating sum; T is its unsigned summand.
    T = comb(n, k) * (fac(n) // fac(k))
    S = T
    for s in range(k, n):
        T, rem = divmod(T * (n-s) * (2*s) * (2*s+1),
                        (s+1)**2 * (s+1-k) * (s+k))
        assert rem == 0
        S += -T if (s+1-k) % 2 else T
    return S

def error(n, k):
    t = 2*k+2
    if t > n:
        return 0
    return (fac(n)//fac(t)) * comb(n, t) * (comb(2*t, t)//(t+1))

def parts(n, cap):
    if n == 0:
        yield ()
    else:
        for j in range(min(n, cap), 0, -1):
            for tail in parts(n-j, j):
                yield (j,) + tail

checks = excesses = 0
for n in range(1, 19):
    P, U = [0]*(n+1), [0]*(n+1)
    for p in parts(n, n):
        hooks = prod(p[i]-j + sum(v > j for v in p[i+1:])
                     for i in range(len(p)) for j in range(p[i]))
        f, rem = divmod(fac(n), hooks)
        assert rem == 0
        P[p[0]] += f*f
        for i, v in enumerate(p):
            k = v-i
            if k >= 1:
                U[k] += f*f
    assert sum(P) == fac(n)
    for k in range(1, n+1):
        assert occupation(n,k) == U[k]
        assert 0 <= U[k]-P[k] <= error(n,k)
        checks += 1
        excesses += U[k] > P[k]
print("hook checks (n<=18), strict excesses:", checks, excesses, flush=True)

# [l*2**e, u*2**e], with outward integer rounding. Counts instead
# of probabilities merely scale every depth h by (n!)**(2**h).
BITS = 384
Z = (0,0,0)
def box(l, u, e):
    assert l <= u
    if l == u == 0:
        return Z
    s = max(0, max(abs(l),abs(u)).bit_length()-BITS)
    return (l >> s, -((-u) >> s), e+s)

def square(a):
    l,u,e = a
    return box(0 if l <= 0 <= u else min(l*l,u*u), max(l*l,u*u), 2*e)

def mul(a,b):
    if a == Z or b == Z:
        return Z
    l,u,e = a
    v,w,f = b
    z = (l*v,l*w,u*v,u*w)
    return box(min(z),max(z),e+f)

def sub(a,b):
    if b == Z:
        return a
    if a == Z:
        return (-b[1],-b[0],b[2])
    l,u,e = a
    v,w,f = b
    g = min(e,f)
    return box((l << (e-g))-(w << (f-g)), (u << (e-g))-(v << (f-g)), g)

def rat(x,y,e):
    return F(x << max(e,0), y << max(-e,0))

def protected(q):
    x,y = q.numerator,q.denominator
    return x >= 2*y and x*x-3*x*y+y*y >= 0

def floor_scaled(q, digits):
    return q.numerator * 10**digits // q.denominator

records, issues = {}, []
for m in (1,2,4,8,16,32,64):
    n = m*m

    @cache
    def A(h,j):
        if not 1 <= j <= n:
            return Z
        if h == 0:
            u = occupation(n,j)
            assert 1 <= u <= fac(n)
            return box(max(1, u-error(n,j)), u, 0)
        return sub(square(A(h-1,j)), mul(A(h-1,j-1), A(h-1,j+1)))

    @cache
    def ratio(h,j):
        a,b,c = (A(h,i) for i in (j-1,j,j+1))
        if min(a[0],b[0],c[0]) <= 0:
            return None
        x,y = square(b),mul(a,c)
        e = x[2]-y[2]
        return rat(x[0],y[1],e), rat(x[1],y[0],e)

    @cache
    def run(j):
        if j in (1,n):
            return 0
        for h in range(17):
            q = ratio(h,j)
            if q is None or q[0] <= 1:
                issues.append((m,j,h,"entry or ratio sign",None if q is None else
                               tuple(floor_scaled(v,6) for v in q)))
                return -1
            if protected(q[0]):
                return h
            if protected(q[1]):
                issues.append((m,j,h,"protection ambiguous"))
                return -1
            v = ratio(h+1,j)
            if v is None or v[0] <= 1:
                issues.append((m,j,h+1,"next entry or ratio sign",None if v is None else
                               tuple(floor_scaled(z,6) for z in v)))
                return -1
            g = ((v[0]-1)/(q[1]-1), (v[1]-1)/(q[0]-1))
            records[n,j,h] = (g,q,v)
        issues.append((m,j,17,"depth cap"))
        return -1

    for c in (7,8,10):
        js = [j for j in range(1,n+1) if abs(2*j-c*m) <= 4]
        depths = Counter(run(j) for j in js)
        keys = [key for key in records if key[0]==n and key[1] in js]
        best = min(keys,key=lambda key: records[key][0][0]) if keys else None
        print("m,2c,k-range,protection-depth histogram,steps,min-site,"
              "floors(1e12 Glo,Ghi):",m,c,(js[0],js[-1]) if js else None,
              dict(sorted(depths.items())),len(keys),best,
              tuple(floor_scaled(v,12) for v in records[best][0]) if best else None,
              flush=True)
    A.cache_clear()
    ratio.cache_clear()
    run.cache_clear()

print("unresolved:",issues)
if records:
    order = sorted(records,key=lambda key: records[key][0][0])
    key = order[0]
    g,q,v = records[key]
    print("unique site-steps, certified >=3/2:", len(records),
          sum(2*rec[0][0] >= 3 for rec in records.values()))
    print("minimum lower bound at (n,k,h):",key,
          "isolated true minimizer:",all(g[1] < records[z][0][0] for z in order[1:]))
    for name,pair in (("G",g),("R",q),("Rnext",v)):
        print(name,"endpoint floors x 10^30:",*(floor_scaled(z,30) for z in pair))
    print("second smallest lower bound, floor x 10^12:",
          order[1],floor_scaled(records[order[1]][0][0],12))
```
