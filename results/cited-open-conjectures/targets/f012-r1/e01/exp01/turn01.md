```python
from collections import Counter
from functools import cache
from math import comb, factorial, prod

def factor(p, length, sign=1):
    # Multiply by 1 - sign*t^length.
    z = p + [0]*length
    for i, a in enumerate(p):
        z[i+length] -= sign*a
    return z

def numerator(det, counts):
    return [sum(det[j]*counts[m-j] for j in range(min(m+1, len(det))))
            for m in range(len(counts))]

def cycles(p):
    seen, ans = set(), []
    for i in range(len(p)):
        if i not in seen:
            orbit = []
            while i not in seen:
                orbit.append(i)
                seen.add(i)
                i = p[i]
            ans.append(orbit)
    return ans

# P_n: sum x_i=n/2, 0<=x_i<=1, 1<=x_i+x_{i+1}+x_{i+2}<=2 cyclically.
# G = <rotation R, reflection i -> -i, complement C> of order 4n.
def triple_id(n, m):
    total = 0
    for a in range(m+1):
        for b in range(m+1):
            @cache
            def ways(k, u, v, left):
                if k == 1:
                    return int(0 <= left <= m and
                               m <= u+v+left <= 2*m and
                               m <= v+left+a <= 2*m and
                               m <= left+a+b <= 2*m)
                lo = max(0, m-u-v, left-(k-1)*m)
                hi = min(m, 2*m-u-v, left)
                return sum(ways(k-1, v, w, left-w) for w in range(lo, hi+1))
            total += ways(n-2, a, b, n*m//2-a-b)
            ways.cache_clear()
    return total

def triple_fixed(n, m, orbits, c):
    if not c and len(orbits) == n:
        return triple_id(n, m)
    x, stage, free = [0]*n, [0]*n, []
    target = n*m//2
    for orbit in sorted(orbits, key=len, reverse=True):
        if c and len(orbit)%2:
            if m%2:
                return 0
            for i in orbit:
                x[i] = m//2
            target -= len(orbit)*(m//2)
        else:
            free.append(orbit)
            for i in orbit:
                stage[i] = len(free)
    checks = [[] for _ in range(len(free)+1)]
    for i in range(n):
        tri = (i, (i+1)%n, (i+2)%n)
        checks[max(stage[j] for j in tri)].append(tri)
    remaining = [0]*(len(free)+1)
    for k in reversed(range(len(free))):
        remaining[k] = remaining[k+1] + len(free[k])*m

    def rec(k, left):
        if not 0 <= left <= remaining[k]:
            return 0
        if any(not m <= x[i]+x[j]+x[l] <= 2*m for i,j,l in checks[k]):
            return 0
        if k == len(free):
            return int(left == 0)
        orbit = free[k]
        ans = 0
        for a in range(m+1):
            for j, i in enumerate(orbit):
                x[i] = m-a if c and j%2 else a
            ans += rec(k+1, left-(len(orbit)*m//2 if c else len(orbit)*a))
        return ans
    return rec(0, target)

for n in (4, 6, 8, 10):
    classes = Counter((f, k%2 if f else min(k,n-k), c)
                      for f in (0,1) for k in range(n) for c in (0,1))
    traces = {}
    for f,k,c in classes:
        orbits = cycles([((-i if f else i)+k)%n for i in range(n)])
        # Extended module = 1 + signed coordinate permutation minus signed 1.
        sign = (-1)**c
        det = [1,-1]
        for orbit in orbits:
            det = factor(det, len(orbit), sign**len(orbit))
        quotient = [det[0]]
        for a in det[1:-1]:
            quotient.append(a+sign*quotient[-1])
        assert det[-1] == -sign*quotient[-1]
        L = [triple_fixed(n, m, orbits, c) for m in range(n+1)]
        traces[f,k,c] = numerator(quotient, L)
    sums = [sum(w*traces[g][m] for g,w in classes.items()) for m in range(n+1)]
    assert all(v%(4*n) == 0 for v in sums)
    identity = traces[0,0,0]
    print("triple", n, "id", identity, "CR^2", traces[0,2,1],
          "trivial", [v//(4*n) for v in sums],
          "missing", [m for m,v in enumerate(sums) if identity[m]>0 and v==0],
          flush=True)

# Product of n copies of conv(e_1,...,e_{2r}) in the row lattice
# Z^{2r} + Z*(1^r,-1^r)/q, sliced at row sum 1.
# Use the full row permutation group S_n times simultaneous column reversal.
def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def compositions(s, k):
    return comb(s+k-1,k-1) if s>=0 else 0

def product_test(n, r, q):
    k, N = 2*r, (n-1)*(2*r-1)
    d = n*(k-1)
    row = [compositions(m,k)+(q-1)*compositions(m-r,k) for m in range(d+2)]
    fixedrow = [(compositions(m//2,r) if m%2==0 else 0) +
                (compositions((m-r)//2,r) if q%2==0 and (m-r)%2==0 else 0)
                for m in range(d+2)]
    sums = [0]*(d+2)
    for part in partitions(n):
        weight = factorial(n)//prod(l**b*factorial(b) for l,b in Counter(part).items())
        for rev in (0,1):
            det = [1,-1]
            for l in part:
                twisted = rev and l%2
                for _ in range(r-1 if twisted else k-1):
                    det = factor(det,l)
                if twisted:
                    for _ in range(r):
                        det = factor(det,l,-1)
            L = [prod(fixedrow[m] if rev and l%2 else row[m] for l in part)
                 for m in range(d+2)]
            tr = numerator(det,L)
            if part == (1,)*n and not rev:
                identity = tr
            for j,v in enumerate(tr):
                sums[j] += weight*v
    order = 2*factorial(n)
    assert all(v%order==0 for v in sums)
    inv = [v//order for v in sums]
    lower = [int(j<=N)+(q//2)*int(r<=j<=r+N) for j in range(d+2)]
    return identity, inv, lower

fail, cnt = [], 0
for n in range(2,6):
    for r in range(1,5):
        for q in range(2,7):
            identity, inv, lower = product_test(n,r,q)
            N = (n-1)*(2*r-1)
            cnt += 1
            if (max(j for j,v in enumerate(identity) if v) != r+N or
                any(a<b for a,b in zip(inv,lower)) or
                any(v>0 and inv[j]==0 for j,v in enumerate(identity))):
                fail.append((n,r,q,identity,inv,lower))
            if (n,r,q) in ((2,2,3),(3,2,4)):
                print("product", (n,r,q), "id", identity, "trivial", inv,
                      "orbit lower bound", lower)
print("product parameter triples",cnt,"failures",fail)

# Fixed interior point control: dilates of the nonregular C5 example 3.23.
# Use its stated ordinary numerator to recover the identity lattice counts.
# Each nonidentity element fixes just the origin at every dilation.
base = [1,6,11,6,1]
for scale in (1,2,3):
    L = [sum(v*compositions(scale*m-i,5) for i,v in enumerate(base)) for m in range(6)]
    tr = numerator([1,-5,10,-10,5,-1], L)
    other = numerator([1,0,0,0,0,-1], [1]*6)
    sums = [a+4*b for a,b in zip(tr,other)]
    assert all(v%5==0 for v in sums)
    print("fixed interior, scale",scale,"id",tr,"nonid",other,"trivial",[v//5 for v in sums])
```
