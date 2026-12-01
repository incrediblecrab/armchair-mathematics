```python
from math import prod, gcd
from functools import reduce
from itertools import accumulate
from collections import defaultdict, Counter

def mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i+j] += u*v
    return out

def combine(*terms):
    out = [0] * max(len(p) for k, p in terms)
    for k, p in terms:
        for i, v in enumerate(p):
            out[i] += k*v
    return out

def ev(p, x):
    v = 0
    for a in reversed(p):
        v = v*x + a
    return v

def disc(a, b, c, d):
    u, v = mul(b,c), mul(a,d)
    return combine((1,mul(u,u)), (18,mul(u,v)), (-27,mul(v,v)),
                   (-4,mul(mul(a,c),mul(c,c))), (-4,mul(mul(b,d),mul(b,b))))

stable = [S for S in range(32) if not S & (S << 1)]
weight = [[sum((-1)**(6-j-T.bit_count()) for S in stable
               if S.bit_count() == j and not S & T) for j in range(4)]
          for T in range(64)]

def prepare(q):
    D = [1] + list(accumulate((q**i-1 for i in range(1,7)), int.__mul__))
    L = q**15 * D[6]
    W = defaultdict(lambda: [0]*4)
    for T in range(1,64):
        ranks = [i for i in range(1,7) if T & (1 << (i-1))]
        i, m = ranks[0], ranks[-1]
        den = q**(m*(m-1)//2)*prod(D[b-a] for a,b in zip([0]+ranks,ranks))
        h, rem = divmod(L,den)
        assert not rem
        for j in range(4):
            W[i,m][j] += h*weight[T][j]
    return L,W

def cubics(q, c, L, W):
    n0 = max(7,c+1)
    X0, Y0 = q**n0, q**(n0-c)
    # X=X0(1+y), q^s=Y0(1+y); coefficients below are scaled by L.
    def p(B,i,m):
        return reduce(mul, ([B-q**k,B] for k in range(i,m)), [1])
    g = [[L*weight[0][j]] + [0]*6 for j in range(4)]
    for i in range(1,7):
        first = combine((1,p(X0,0,i)),(-1,p(Y0,0,i)))
        for m in range(i,7):
            f = mul(first,p(X0,i,m))
            for j,h in enumerate(W[i,m]):
                for k,v in enumerate(f):
                    g[j][k] += h*v
    return g

def translated(p, y):
    from math import comb
    return [sum(comb(j,i)*p[j]*y**(j-i) for j in range(i,len(p)))
            for i in range(len(p))]

def show(q,n,s,C):
    scale = reduce(gcd,C)
    primitive = [w//scale for w in C]
    print("(q,n,s) =", (q,n,s), "G ascending =", C,
          "content =",scale,"primitive disc =",disc(*([v] for v in primitive))[0],
          flush=True)

qs = [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64,81,97]
cs = [*range(1,17),24,32]
stats = Counter()
grid = range(1,161)
common_neg, common_pos = set(grid), set(grid)
for q in qs:
    L,W = prepare(q)
    neg,pos = set(grid),set(grid)
    for c in cs:
        n0 = max(7,c+1)
        g = cubics(q,c,L,W)
        delta = disc(*g)
        assert len(delta)==25
        if q==2 and c in (1,3,6):
            assert all(p[0]%L==0 for p in g)
            show(q,n0,n0-c,[p[0]//L for p in g])
        k = 0
        while True:
            y = q**k-1
            if ev(delta,y) < 0:
                C = [ev(p,y)//L for p in g]
                print("COUNTEREXAMPLE")
                show(q,n0+k,n0+k-c,C)
                print("raw discriminant =",disc(*([v] for v in C))[0])
                raise SystemExit
            shifted = delta if k==0 else translated(delta,y)
            if shifted[0]>0 and min(shifted)>=0:
                break
            k += 1
            if k>100:
                raise RuntimeError(("unresolved tail",q,c))
        stats[k] += 1
        # Look for rational separators useful for certifying more than fixed c.
        for pool,sign in ((neg,-1),(pos,1)):
            for h in tuple(pool):
                val = combine(*((32**(3-j)*(-q*h)**j,g[j]) for j in range(4)))
                if val[0]*sign<=0 or any(v*sign<0 for v in val):
                    pool.remove(h)
    common_neg &= neg
    common_pos &= pos
    if q in (2,3,4,5,8,16,32,97):
        print("q =",q,"separator numerators h for t=-q*h/32:",
              "negative then positive pairs",
              next(((h,k) for h in sorted(neg) for k in sorted(pos) if h<k),None),
              flush=True)
print("Infinite (q,c) slices by number of initial powers before coefficient-positive tail:",dict(stats))
print("Universal separator pairs on these slices:",
      [(h,k) for h in sorted(common_neg) for k in sorted(common_pos) if h<k][:20])
```
