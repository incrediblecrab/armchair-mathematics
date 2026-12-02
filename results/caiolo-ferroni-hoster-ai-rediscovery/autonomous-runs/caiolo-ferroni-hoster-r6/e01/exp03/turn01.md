```python
from functools import cache
from math import comb, gcd
from sympy import primerange

@cache
def G(q, a, k):
    if k < 0 or k > a:
        return 0
    if k == 0:
        return 1
    return G(q, a, k-1) * (q**(a-k+1)-1) // (q**k-1)

def gamma(h):
    d = len(h)-1
    assert h == h[::-1]
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(v*comb(d-2*i, k-i) for i,v in enumerate(g)))
    return g

def weights(q, n, r):
    # B=(zeta^rev)^sgn, C=zeta^sgn, K=B^-1 C.
    # Definition 2.4 gives ((x B-C)/(x-1)) H* = B.
    # Compute its top column, keeping the bottom row linear in N_j.
    h = {}
    for i in reversed(range(r)):
        d = r-i
        base = [(-1)**(d+1)]*d
        rows = [gamma(base)] if i == 0 else None
        for j in range(i+1, r):
            gap = j-i
            v = [(-1)**(gap+1)*sum(h[j][max(0,k-gap):k+1])
                 for k in range(d)]
            if i:
                m = G(q, n-i, gap)
                base = [a+m*b for a,b in zip(base,v)]
            else:
                rows.append(gamma(v))
        if i == 0:
            return rows
        h[i] = base

def evaluate(W, N):
    return tuple(sum(a*b for a,b in zip(N,col)) for col in zip(*W))

def flat(q,n,r,s):
    return [1]+[G(q,n,j)-G(q,s,j) for j in range(1,r)]

def pencil(q,n,r,t):
    return [1]+[G(q,n,j)-t*G(q,n-1,j)+(t-1)*G(q,n-2,j)
                for j in range(1,r)]

def flag_gamma(q,n,r,N):
    full = (1 << (r-1))-1
    f = [1]
    for mask in range(1,full+1):
        ranks = [j for j in range(1,r) if mask & (1<<(j-1))]
        v = N[ranks[0]]
        for a,b in zip(ranks,ranks[1:]):
            v *= G(q,n-a,b-a)
        f.append(v)
    for i in range(r-1):
        bit = 1<<i
        for mask in range(full+1):
            if mask & bit:
                f[mask] -= f[mask^bit]
    g = [0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            g[s.bit_count()] += f[full^s]
    return tuple(g)

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return p
    c = gcd(*p)
    return [a//c for a in p]

def variations(values):
    v = [a > 0 for a in values if a]
    return sum(a != b for a,b in zip(v,v[1:]))

def sturm_negative(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a,b]
    while b:
        u = a[:]
        while len(u) >= len(b):
            shift = len(u)-len(b)
            c, m = abs(b[-1]), u[-1]*(1 if b[-1]>0 else -1)
            u = [c*v for v in u]
            for i,v in enumerate(b):
                u[shift+i] -= m*v
            u = primitive(u)
        a,b = b,[-v for v in u]
        if b:
            seq.append(b)
    vminus = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    vzero = variations([p[0] for p in seq])
    return vminus-vzero, len(g)-len(seq[-1])

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def check(g, label):
    assert min(g)>0, (label,g)
    if len(g) <= 4:
        cert = disc(g)
        ok = cert >= 0
    else:
        cert = sturm_negative(g)
        ok = cert[0] == cert[1]
    if not ok:
        print("COUNTEREXAMPLE:", label, "gamma ascending:", g,
              "discriminant or (negative, total distinct):", cert, flush=True)
        raise SystemExit

for q,n,r,N in [(2,8,7,flat(2,8,7,5)),(5,8,8,pencil(5,8,8,3))]:
    g = evaluate(weights(q,n,r),N)
    assert g == flag_gamma(q,n,r,N)
    print("independent flag check", (q,n,r), g)

orders = [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31]
primes = set(primerange(2,32))
count = [0,0,0]
for q in orders:
    for n in range(5,15):
        W = weights(q,n,n)
        for s in range(1,n):
            check(evaluate(W,flat(q,n,n,s)), ("flat",q,n,n,s))
            count[0] += 1
        if q in primes and n >= 7:
            for t in range(2,q):
                check(evaluate(W,pencil(q,n,n,t)), ("pencil",q,n,n,t))
                count[1] += 1
    for n in [*range(8,81),128,256]:
        W = weights(q,n,7)
        for s in range(1,n):
            check(evaluate(W,flat(q,n,7,s)), ("flat",q,n,7,s))
            count[2] += 1
print("passed (full-rank flat, full-rank pencil t>=2 n>=7, rank-7 truncated flat):",
      count, flush=True)

sizes = fields = evaluations = interior_min = 0
for q in primerange(2,20001):
    W = weights(q,6,6)
    first = evaluate(W,pencil(q,6,6,1))
    # Parameter u=t-1; the affine extension to u=1 gives its slope even for q=2.
    slope = tuple(b-a for a,b in zip(first,evaluate(W,pencil(q,6,6,2))))
    def at(u):
        return tuple(a+u*b for a,b in zip(first,slope))
    hi = q-2
    assert min(first)>0 and min(at(hi))>0
    A = disc(slope)
    B = disc(at(1))-disc(first)-A
    test = {0,hi}
    if A>0 and 0 < -B < 2*A*hi:
        u = (-B)//(2*A)
        test.update((u,u+1))
        interior_min += 1
    m,u = min((disc(at(u)),u) for u in test)
    check(at(u), ("pencil",q,6,6,u+1))
    if q in (2,3,5,31,19997):
        print("rank 6 (q, minimizing t, gamma, minimum discriminant):",
              (q,u+1,at(u),m))
    fields += 1
    sizes += q-1
    evaluations += len(test)
print("rank-6 pencil: fields, admissible sizes, minimization probes, interior vertices:",
      fields,sizes,evaluations,interior_min)
```
