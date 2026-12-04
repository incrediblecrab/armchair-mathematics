```python
from itertools import combinations
from math import comb, gcd, prod
import numpy as np

gaps = (4, 118, 18, 8, 28)
s = (0,) + tuple(sum(gaps[:i]) for i in range(1, 6))
W = s[-1]
eps = tuple((-1)**(i+k) for i, k in enumerate(s))
J = tuple((-1)**k * abs(prod(k-t for t in s if t != k)) for k in s)
print("Outstanding span, nodes, signs:", W, s, eps, flush=True)

def rank_roots(p):
    # At (a,b)=(A,N-A), the rows constrain the intercept and slope of
    # a primitive integral affine function. No binomial residue is inverted.
    z = np.arange(p, dtype=np.int64)
    u = np.zeros((p,p), dtype=np.int64)
    v = np.zeros_like(u)
    ok = np.ones_like(u, dtype=bool)
    for i, (l,r) in enumerate(zip(s,s[1:])):
        d = np.ones(p, dtype=np.int64)
        h = np.ones_like(d)
        for k in range(l,r):
            d = d*(z+k+1) % p
            h = h*(z-k) % p
        x = (J[i] % p)*d[:,None] % p
        y = (J[i+1] % p)*h[None,:] % p
        U, V = (x-y) % p, (r*x-l*y) % p
        ok &= (u*V-v*U) % p == 0
        empty = (u == 0) & (v == 0)
        u[empty], v[empty] = U[empty], V[empty]
    return tuple(zip(*[list(map(int, a)) for a in np.nonzero(ok)]))

residues = []
for p in (179,181,191,193,197):
    roots = rank_roots(p)
    residues.append((p, roots))
    print("p", p, "rank<=1 classes", len(roots), "first", roots[:5], flush=True)

# Each row represents eps_i times a test of degree at most three.
# The additional tests remove three weights apiece; they sharpen interval
# bounds without changing the common zero set.
tests = [tuple(e*k**j for e,k in zip(eps,s)) for j in range(4)]
for nodes in combinations(s,3):
    co = tuple(e*prod(k-t for t in nodes) for e,k in zip(eps,s))
    d = gcd(*co)
    tests.append(tuple(c//d for c in co))

def mul(I,J):
    a,b = I
    c,d = J
    if a >= 0 and c >= 0:
        return a*c, b*d
    t = (a*c,a*d,b*c,b*d)
    return min(t), max(t)

def excludes(L,lo,hi):
    # For 0<=u<=1/L, lo/L<=v<=hi/L, enclose L^W times
    # prod_{k<s_i}(1-v-ku) prod_{k=s_i+1}^W(v+ku).
    pref = [(1,1)]
    for k in range(W):
        pref.append(mul(pref[-1], (L-hi-k,L-lo)))
    suff = [(1,1)]*(W+1)
    for k in range(W,0,-1):
        suff[k-1] = mul(suff[k], (lo,hi+k))
    weights = [mul(pref[k],suff[k]) for k in s]
    for j,c in enumerate(tests):
        lower = sum(x*(a if x>=0 else b) for x,(a,b) in zip(c,weights))
        upper = sum(x*(b if x>=0 else a) for x,(a,b) in zip(c,weights))
        if lower > 0 or upper < 0:
            return j
    return None

L = 256
while True:
    stack = [(0,L)]
    certified = []
    while stack:
        lo,hi = stack.pop()
        j = excludes(L,lo,hi)
        if j is not None:
            certified.append((lo,hi,j))
        elif hi-lo == 1:
            break
        else:
            mid = (lo+hi)//2
            stack.extend(((mid,hi),(lo,mid)))
    else:
        assert certified[0][0] == 0 and certified[-1][1] == L
        assert all(x[1] == y[0] for x,y in zip(certified,certified[1:]))
        print("Certified strip 0<=u<=1/%d, all 0<=v<=1;" % L,
              len(certified), "dyadic leaves; minimum leaf width",
              min(hi-lo for lo,hi,j in certified), "/", L, flush=True)
        break
    L *= 2

# CRT representatives are least nonnegative. Descendants can only increase
# either coordinate, so dropping pairs with a+b>=L is safe.
m = 1
classes = [(0,0)]
for p, roots in sorted(residues, key=lambda x:len(x[1])):
    inv = pow(m,-1,p)
    nxt = []
    for a,b in classes:
        for x,y in roots:
            aa = a + m*((x-a)*inv % p)
            bb = b + m*((y-b)*inv % p)
            if aa+bb < L:
                nxt.append((aa,bb))
    classes, m = nxt, m*p
    print("CRT prime",p,"modulus",m,"classes below cutoff",len(classes),flush=True)

margins = hits = 0
for x,y in classes:
    for a in range(x,L,m):
        b0 = y + max(0,(W-y+m-1)//m)*m
        for b in range(b0,L-a,m):
            N = a+b
            margins += 1
            w = tuple(e*prod(b-k for k in range(t))*
                      prod(a+k for k in range(t+1,W+1)) for e,t in zip(eps,s))
            cut = tuple(sum(z*t**j for z,t in zip(w,s)) for j in range(4))
            if margins <= 5:
                print("Exact finite margin",a,b,"first failing cut moment",
                      next((j for j,q in enumerate(cut) if q),None))
            if any(cut):
                continue
            n = N+1
            support = [k for k in range(n+1) if sum(a+t<k for t in s)%2]
            M = tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in support)
                      for j in range(4))
            assert M == (0,0,0,0)
            hits += 1
            print("HIT n",n,"cuts",tuple(a+t for t in s),"support",support,
                  "full integer moments",M,flush=True)
print("Exact finite margins",margins,"hits",hits)
if not hits:
    count = sum(((5*comb((w-1)//2,4) if w%2 else comb(w//2-1,4))
                 + comb((w-1)//4,2))//2 for w in range(9,185))
    print("All dimensions exhausted through W=184; reversal classes",count)
```
