```python
from math import comb, gcd, prod
from collections import Counter

def dowling_gammas(m, R):
    W, H = [1], [[1]]
    for r in range(1, R + 1):
        W = [a + (1 + m*k)*b
             for k, (a, b) in enumerate(zip([0] + W, W + [0]))]
        # Props. 4.6-4.7: (F*)^{-1} H* = (zeta^rev)^sgn.
        # Accumulate multiples of (1+x+...+x^d) by range addition.
        delta = [0]*(r+2)
        for k, h in enumerate(H):
            d = r-k
            c = (-1 if d % 2 == 0 else 1)*W[k]
            for i, v in enumerate(h):
                delta[i] += c*v
                delta[i+d+1] -= c*v
        h, acc = [], 0
        for v in delta[:r+1]:
            acc += v
            h.append(acc)
        h[r] += (-1)**r
        assert h.pop() == 0 and h == h[::-1]
        assert h[0] == prod(1+i*m for i in range(r))
        H.append(h)
        n = r-1
        g = []
        for i in range(n//2+1):
            g.append(h[i] - sum(a*comb(n-2*j, i-j) for j,a in enumerate(g)))
        yield r, g

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return p
    c = gcd(*p)
    return [v//c for v in p]

def negrem(a, b):
    # Positive scaling at every pseudo-division step preserves Sturm signs.
    while len(a) >= len(b):
        k = len(a)-len(b)
        g = gcd(a[-1], b[-1])
        u = abs(b[-1])//g
        v = (1 if b[-1] > 0 else -1)*a[-1]//g
        a = primitive([u*x - (v*b[i-k] if i >= k else 0)
                       for i,x in enumerate(a)])
    return [-x for x in a]

def variations(values):
    s = [x > 0 for x in values if x]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    a = primitive(g[:])
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        a,b = b,negrem(a,b) if len(b)>1 else []
    vminus = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    vzero = variations([p[0] for p in seq])
    sqdeg = len(seq[0])-len(seq[-1])
    return vminus, vzero, sqdeg

orders = [1, *range(3,33), 64, 256, 65536, 10**9]
R = 25
counts = Counter()
for m in orders:
    for r,g in dowling_gammas(m,R):
        if (m,r) == (1,7):
            assert g == [5040,147518,416724,85680]
        if r < (8 if m == 1 else 6):
            continue
        assert min(g) > 0
        vm,vz,sq = sturm(g)
        if vm-vz != sq:
            print("COUNTEREXAMPLE: r,m =",r,m,"Gamma ascending =",g,
                  "V(-inf),V(0),square-free degree =",vm,vz,sq,flush=True)
            raise SystemExit
        counts[r] += 1
        if (r,m) in [(6,3),(8,1),(9,3),(25,1),(25,10**9)]:
            print("r,m =",r,m,"V(-inf),V(0),square-free degree =",vm,vz,sq,
                  "Gamma ascending =" if r<10 else "",g if r<10 else "",flush=True)
print("All passed:",sum(counts.values()),"cases; ranks and case counts:",sorted(counts.items()))
```
