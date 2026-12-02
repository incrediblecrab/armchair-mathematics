```python
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import gcd, prod

@cache
def Q(n, k):
    if not 0 <= k <= n:
        return 0
    k = min(k, n-k)
    return prod((1 << (n-i))-1 for i in range(k)) // prod((1 << (k-i))-1 for i in range(k))

@cache
def weights(r):
    d = r-1
    N = 1 << d
    out = []
    for j in range(d//2+1):
        w = [0]*N
        for S in range(N//2):
            if S.bit_count() == j and not S & (S << 1):
                w[N-1-S] = 1
        for bit in range(d):
            b = 1 << bit
            for T in range(N):
                if not T & b:
                    w[T] -= w[T+b]
        normal, split = {}, {}
        for T in range(1, N):
            if not w[T]:
                continue
            R = [i+1 for i in range(d) if T >> i & 1]
            k, h = R[0], R[-1]
            inner = prod(Q(h-i, l-i) for i,l in zip(R,R[1:]))
            normal[k,h] = normal.get((k,h),0) + w[T]*inner
            if T & 2:
                tail = [i for i in R if i >= 2]
                inner2 = prod(Q(h-i,l-i) for i,l in zip(tail,tail[1:]))
                split[h] = split.get(h,0) + w[T]*inner2
        out.append((w[0],normal,split))
    return out

def gamma(a,b,r):
    n = a+b
    points = ((1<<a)-1)*((1<<b)-1)
    return tuple(c + sum(w*(Q(n,k)-Q(a,k)-Q(b,k))*Q(n-k,h-k) for (k,h),w in normal.items())
                 - points*sum(w*Q(n-2,h-2) for h,w in split.items())
                 for c,normal,split in weights(r))

def hermite_signs(g):
    # Reversed Bezoutian of (P,P'): its k-th leading minor is
    # lc(P)^(2k) times the k-th leading power-sum Hermite minor.
    m = len(g)-1
    dp = [i*g[i] for i in range(1,m+1)] + [0]
    B = [[0]*m for _ in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            v = g[i]*dp[j]-g[j]*dp[i]
            for s in range(i-j):
                B[m-i+s][m-1-j-s] += v
    prev = 1
    signs = []
    for k in range(m):
        pivot = B[k][k]
        signs.append((pivot > 0)-(pivot < 0))
        if pivot <= 0:
            break
        for i in range(k+1,m):
            for j in range(i,m):
                B[i][j] = B[j][i] = (pivot*B[i][j]-B[i][k]*B[k][j])//prev
        prev = pivot
    return signs

def badminor(g):
    import sympy as sp
    m, c = len(g)-1, g[-1]
    h = [sp.Integer(m)]
    for k in range(1,2*m-1):
        v = sum(g[-1-i]*h[k-i] for i in range(1,min(k-1,m)+1))
        if k <= m:
            v += k*g[-1-k]
        h.append(-sp.Rational(v,c))
    for k in range(1,m+1):
        for I in combinations(range(m),k):
            det = sp.Matrix([[h[i+j] for j in I] for i in I]).det()
            if det < 0:
                return I,det
    return None

def evalsign(g,p,q):
    # Sign at -p/q.
    v, power = g[-1], 1
    for c in reversed(g[:-1]):
        power *= q
        v = -p*v+c*power
    return (v>0)-(v<0)

probes = sorted({Fraction(p,q) for p in range(1,65) for q in range(1,33)},reverse=True)
pairs = {(a,n-a) for n in range(5,33) for a in range(1,n//2+1)}
pairs.update((a,b) for a in (1,2,3,4,6,8,12,16,32) for b in (32,48,64,100,128) if a<=b)
for r in range(5,14):
    cases = sorted((a,b) for a,b in pairs if a+b >= r)
    common = {}
    m = (r-1)//2
    for i,(a,b) in enumerate(cases):
        g = gamma(a,b,r)
        assert len(g)==m+1 and min(g)>0, (a,b,r,g)
        s = hermite_signs(g)
        if s != [1]*m:
            print("HERMITE EXCEPTION",a,b,r,g,s,badminor(g),flush=True)
            raise SystemExit
        if not i:
            common = {f:evalsign(g,f.numerator,f.denominator) for f in probes}
        else:
            common = {f:v for f,v in common.items() if v and evalsign(g,f.numerator,f.denominator)==v}
    # Find a simple common separating sequence, in order from -infinity.
    seq = {0: (0,())}
    for f in probes:
        if f not in common:
            continue
        for k in range(m-2,-1,-1):
            if k not in seq or common[f] != (-1)**(m-k-1):
                continue
            cost, old = seq[k]
            new = (cost+f.numerator+f.denominator, old+(f,))
            if k+1 not in seq or new < seq[k+1]:
                seq[k+1] = new
    print("r, cases, untruncated, positive leading minors, common probes:",
          r,len(cases),sum(a+b==r for a,b in cases),len(cases)*m,
          [str(-f) for f in seq[m-1][1]] if m-1 in seq else None,flush=True)
    if r in (5,9,13):
        for a in (1,r//2):
            print("sample", (a,r-a,r),gamma(a,r-a,r),flush=True)
```
