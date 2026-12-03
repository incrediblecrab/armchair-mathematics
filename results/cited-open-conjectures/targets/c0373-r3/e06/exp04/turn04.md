```python
from math import comb, factorial
from functools import lru_cache

# Resolve the next stopping transition, without expanding degree-16000 polynomials.
D = range(63, 67)
R = 7
lo, hi = min(D)-R, max(D)+R
N = 2*hi
m, S = 14, 1 << 180

def lin(p,a,b):
    return [a*p[0]]+[a*p[j]+b*p[j-1] for j in range(1,len(p))]+[b*p[-1]]

def base(e):
    # Coefficients in ordinary n of e! P_{n,n-e}.
    p = [0]*(2*e+1)
    sq = [1]
    for t in range(e+1):
        a = sq
        for j in range(e-t):
            a = lin(a,-2*t-1-j,2)
        c = (-1)**(e-t)*comb(e,t)
        for j,v in enumerate(a):
            p[j] += c*v
        sq = lin(lin(sq,-t,1),-t,1)
    assert p[-1] == 1
    return p

P = {e:base(e) for e in range(lo,hi+1)}

def evalp(p,n):
    a = 0
    for v in reversed(p): a = a*n+v
    return a

def exact_probe(n):
    if n is None:
        a = {e:factorial(hi)//factorial(e) for e in P}
    else:
        a = {}
        for e,p in P.items():
            v,b = divmod(evalp(p,n),factorial(e))
            assert not b
            a[e] = v
    for j in range(R):
        nxt = {}
        for e in range(min(a)+1,max(a)):
            A,B = a[e]**2,a[e-1]*a[e+1]
            nxt[e] = A-B
            if n is None or n>=2*(e+j+1):
                assert a[e]>0 and nxt[e]>0
                if j==R-1:
                    yield e,A,B
        a = nxt

limit = {e:(A,B) for e,A,B in exact_probe(None)}
want = {e for e,(A,B) in limit.items() if 8*A>=21*B}
print("limiting depth-6 ratios floor(10^9*rho):",
      [(e,10**9*A//B) for e,(A,B) in limit.items()],
      "21/8 targets",sorted(want),flush=True)

# A Taylor model (c,E) encloses sum c_i*x^i/S with uniform error E/S,
# 0<=x<=1. All error bounds below use integer arithmetic rounded outward.
def ceil(a,b): return -((-a)//b)
def norm(c): return sum(map(abs,c))
def lower(p): return p[0][0]+sum(min(0,v) for v in p[0][1:])-p[1]
def upper(p): return p[0][0]+sum(max(0,v) for v in p[0][1:])+p[1]
def comp(p): return ([S-p[0][0]]+[-v for v in p[0][1:]],p[1])

def conv(a,b):
    c = [0]*(2*m+1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j] += x*y
    return c

def times(p,q):
    a,h = p
    b,k = q
    v = conv(a,b)
    err = norm(a)*k+norm(b)*h+h*k+norm(v[m+1:])+sum(x%S for x in v[:m+1])
    return ([x//S for x in v[:m+1]],ceil(err,S))

class Refine(Exception): pass

def divide(p,q):
    a,h = p
    b,k = q
    lb = lower(q)
    if lb<=0: raise Refine
    c = []
    for i in range(m+1):
        c.append((S*a[i]-sum(b[j]*c[i-j] for j in range(1,i+1)))//b[0])
    v = conv(b,c)
    residual = sum(abs(S*x-y) for x,y in zip(a,v))+norm(v[m+1:])
    return c,ceil(h*S+k*norm(c)+residual,lb)

def scale(p,u,v):
    a,h = p
    return [u*x//v for x in a],ceil(u*h+sum((u*x)%v for x in a),v)

@lru_cache(None)
def transformed(b,e):
    K = N << b
    # (i+x)^{2e} (e! P)(K/(i+x)), as a polynomial in i+x.
    return tuple(c*K**j for j,c in enumerate(P[e]))[::-1]

def base_model(b,i,e):
    c = [0]*(m+2)
    for h in reversed(transformed(b,e)):
        for j in range(m+1,0,-1):
            c[j] = i*c[j]+c[j-1]
        c[0] = i*c[0]+h
    z = c[0]
    # By the hook product this polynomial is a positive sum of products
    # of K-root*(i+x), with 0<=root<2e. Thus its derivatives alternate
    # on [0,1], and the first omitted Taylor term bounds the remainder.
    assert z>0 and all((-1)**j*v>=0 for j,v in enumerate(c))
    return z,([S*v//z for v in c[:-1]],
              ceil(S*abs(c[-1])+sum((S*v)%z for v in c[:-1]),z))

def cell(b,i):
    g = {e:base_model(b,i,e) for e in P}
    v = {}
    for e in range(lo+1,hi):
        z,p = g[e]
        zl,pl = g[e-1]
        zr,pr = g[e+1]
        v[e] = scale(divide(times(pl,pr),times(p,p)),e*zl*zr,(e+1)*z*z)
    for j in range(R):
        w = {e:comp(p) for e,p in v.items()}
        if min(map(lower,w.values()))<=0: raise Refine
        if j==R-1:
            bounds = {e:upper(v[e]) for e in D}
            if b<11 and any(21*bounds[e]>8*S for e in want): raise Refine
            return bounds
        # v=B/A. After L it is (v/(1-v))^2(1-v_left)(1-v_right).
        nxt = {}
        for e in range(min(v)+1,max(v)):
            h = divide(v[e],w[e])
            nxt[e] = times(times(h,h),times(w[e-1],w[e+1]))
        v = nxt

stack = [(5,i) for i in reversed(range(32))]
maxv = dict.fromkeys(D,0)
hist = {}
while stack:
    b,i = stack.pop()
    try:
        ans = cell(b,i)
    except Refine:
        if b>=13:
            raise RuntimeError(("unresolved dyadic cell",b,i))
        stack.extend([(b+1,2*i+1),(b+1,2*i)])
        continue
    hist[b] = hist.get(b,0)+1
    for e in D: maxv[e] = max(maxv[e],ans[e])
    if sum(hist.values())%128==0:
        print("certified through N/n =",i+1,"/",1<<b,flush=True)

assert sum(count*(1<<(max(hist)-b)) for b,count in hist.items())==1<<max(hist)
print("certified dyadic cover for all real n>= ",N,":",hist,flush=True)
finite = 0
for n in range(2*(min(D)+R),N):
    for e,A,B in exact_probe(n):
        maxv[e] = max(maxv[e],ceil(S*B,A))
        finite += 1
print("additional admissible integer pairs below common threshold:",finite)
print("d, rigorous depth-6 lower bound floor(10^9*S/maxv), 21/8 certified:",
      [(e,10**9*S//maxv[e],21*maxv[e]<=8*S) for e in D],flush=True)
```
