```python
from collections import Counter
from functools import cache
from itertools import zip_longest
from math import comb, factorial, prod
import sympy as sp

mu = (4, 3, 3, 2, 2, 1, 1)
sources = [(7, 5, 4), (7, 6, 3), (8, 5, 3)]
n = sum(mu)
def stat(a):
    return sum(i*r for i, r in enumerate(a))

# Exact Kronecker packing: t=U, q=U^T. For these numerators deg_t < T.
# J=t^n(lambda) Htilde[(1-t)X;q,1/t], so deg_q <= sum binom(lambda_i,2)
# and deg_t B <= n(lambda)+n+n(mu), using the Kostka-Foulkes degree bound.
T = 1 + max(stat(a)+n+stat(mu) for a in sources)
Q = max(sum(comb(r, 2) for r in a) for a in sources)
W = 72
U = 1 << W
N = W*T*(Q+1)
M = 1 << N
mask = M-1
# The coefficient l1 norm is <= 2^n n!: modified Schur coefficients are
# positive and specialize at (1,1) to f^eta. For s_eta[(1-t)X], the
# absolute Schur expansion at t^j, weighted by f^gamma, sums by the LR
# rule to binom(n,j) f^eta. Finally K_{gamma,mu}(1) <= f^gamma.
assert 2**n * factorial(n) < U//2

@cache
def parts(n, h):
    if n == 0:
        return ((),)
    return tuple((r,)+p for r in range(min(n,h), 0, -1)
                 for p in parts(n-r, r))

def dom(a, b):
    s = 0
    for i, j in zip_longest(a, b, fillvalue=0):
        s += i-j
        if s < 0:
            return False
    return True

def vs(lo, hi):
    return all(y-x in (0,1) for x,y in zip_longest(lo,hi,fillvalue=0))

@cache
def succ(lo,r):
    a = sum(lo)+r
    return tuple(p for p in parts(a,a) if vs(lo,p))

@cache
def pred(hi,r):
    a = sum(hi)-r
    return tuple(p for p in parts(a,a) if vs(p,hi))

@cache
def cells(a):
    return {(i,j):(r-j-1, sum(s>j for s in a[i+1:]))
            for i,r in enumerate(a) for j in range(r)}

def weight(lo,hi,hl):
    # Vertical Pieri: product of b_hi(s)/b_lo(s) over changed columns
    # minus changed rows. A factor 1-q^a t^b encodes as 1-2^shift.
    rows = {i for i,r in enumerate(hi) if r != (lo[i] if i<len(lo) else 0)}
    cols = {hi[i]-1 for i in rows}
    f = Counter()
    for (i,j),(a,l) in cells(lo).items():
        if i in rows or j not in cols:
            continue
        for (arm,leg),sgn in ((cells(hi)[i,j],1), ((a,l),-1)):
            for x,y,e in ((arm,leg+1,sgn), (arm+1,leg,-sgn)):
                if not hl or x == 0:
                    f[W*(T*x+y)] += e
    return tuple((s,e) for s,e in sorted(f.items()) if e)

weight = cache(weight)

def mul(z, factors):
    if not z:
        return 0
    for shift,e in factors:
        assert shift > 0
        if e > 0:
            for _ in range(e):
                z = (z-(z<<shift)) & mask
        else:
            for _ in range(-e):
                s = shift
                while s < N:
                    z = (z+(z<<s)) & mask
                    s *= 2
    return z

@cache
def transition(a,b):
    # [P_b(t)] P_a(q,t). The top vertical-strip successor of lo is a
    # and has coefficient 1, since every row of a changed.
    if a == b:
        return 1
    if not dom(a,b):
        return 0
    r = len(a)
    lo = tuple(x-1 for x in a if x>1)
    z = 0
    for c in pred(b,r):
        if dom(lo,c):
            z += mul(transition(lo,c), weight(c,b,True))
    for eta in succ(lo,r):
        if eta != a and dom(eta,b):
            z -= mul(transition(eta,b), weight(lo,eta,False))
    return z & mask

@cache
def kostka(a,b):
    if not b:
        return int(not a)
    s = sum(a)-b[-1]
    return sum(kostka(p,b[:-1]) for p in parts(s,s)
               if len(p)<=len(a) and all(
                   r >= (p[i] if i<len(p) else 0) >= (a+(0,))[i+1]
                   for i,r in enumerate(a)))

x = sp.Symbol("x")
for a in sources:
    c = Counter(W*(T*arm+leg+1) for arm,leg in cells(a).values())
    z = mul(transition(a,mu), tuple(c.items()))
    if z >= M//2:
        z -= M
    B = {}
    for i in range(Q+1):
        for j in range(T):
            b = ((z+U//2) % U)-U//2
            if b:
                B[i,j] = b
            z = (z-b) >> W
    assert z == 0 and sum(map(abs,B.values())) <= 2**n*factorial(n)
    assert not any(i==0 for i,j in B)
    # Independent q=t check at t=1 after normalization.
    diag = lambda h: sum(b*comb(i+j,h) for (i,j),b in B.items() if i+j>=h)
    assert all(diag(h)==0 for h in range(n))
    k1 = kostka(a,mu)*prod(arm+leg+1 for arm,leg in cells(a).values())
    assert (-1)**n*diag(n) == k1
    for v in range(T):
        g = [sum((-1)**v*b*comb(j,v) for (p,j),b in B.items()
                 if p==i and j>=v) for i in range(Q+1)]
        if any(g):
            break
    lo = next(i for i,c in enumerate(g) if c)
    hi = max(i for i,c in enumerate(g) if c)
    m = n-v
    print("lambda",a,"B terms",len(B),"bidegree",
          (max(i for i,j in B), max(j for i,j in B)),
          "k=1 limit",k1,"v,m", (v,m), flush=True)
    print("G ascending from q^%d:"%lo,g[lo:hi+1])
    assert m>1
    positive,zero,negative,roots = [],[],[],[]
    for h in range(hi+1):
        p = sp.Poly.from_list([
            comb(m-1,s)*sum(g[i]*(h-i)**(m-1-s) for i in range(h+1))
            for s in reversed(range(m))],x,domain=sp.QQ)
        if p.is_zero:
            zero.append(h)
            continue
        reduced = p
        for edge in (0,1):
            linear = sp.Poly(x-edge,x,domain=sp.QQ)
            while reduced.eval(edge)==0:
                reduced = reduced.exquo(linear)
        iso = reduced.intervals(inf=0,sup=1,eps=sp.Rational(1,10**8))
        if iso:
            roots.append((h,iso))
        mid = p.eval(sp.Rational(1,2))
        (positive if mid>0 else negative).append(h)
    assert hi in zero  # fully activated polynomial is identically zero
    print("unit intervals by left endpoint: positive midpoint",positive,
          "identically zero",zero,"nonpositive midpoint",negative,
          "isolated interior roots",roots,flush=True)
```
