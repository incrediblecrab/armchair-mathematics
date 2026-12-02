```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, factorial, prod

@cache
def S(n, k):
    if k == 0 or k > n:
        return int(n == k)
    return S(n-1, k-1) + k*S(n-1, k)

def gamma(f, r):
    h = f[:]
    for i in range(r-1):
        bit = 1 << i
        for T in range(len(h)):
            if T & bit:
                h[T] -= h[T ^ bit]
    g = [0]*((r-1)//2+1)
    for U in range(1 << (r-2)):
        if not (U & (U << 1)):
            g[U.bit_count()] += h[(len(h)-1) ^ U]
    return tuple(g)

def flag_rows(n):
    r = n-2
    ranks = [[i for i in range(1,r) if mask & (1 << (i-1))]
             for mask in range(1 << (r-1))]
    base = gamma([prod(S(n-i,n-j) for i,j in zip([0]+T,T)) for T in ranks], r)
    rows = []
    for a in range(1, n//2+1):
        delta = []
        for T in ranks:
            if not T or T[-1] != r-1:
                delta.append(0)
                continue
            states = {(a,n-a): 1}
            for k in T[:-1]:
                nxt = defaultdict(int)
                for (i,j), v in states.items():
                    for u in range(max(1,n-k-j), min(i,n-k-1)+1):
                        w = n-k-u
                        nxt[u,w] += v*S(i,u)*S(j,w)
                states = nxt
            delta.append(sum(v*(1-S(i,2)-S(j,2)) for (i,j),v in states.items()))
        row = gamma(delta,r)
        assert row[0] == -factorial(a-1)*factorial(n-a-1)
        rows.append(row)
    return base, rows

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c - 4*d*b**3 - 4*a*c**3 - 27*a*a*d*d + 18*a*b*c*d

def packing(n):
    capacities = {}
    inc = []
    for a in range(1,n//2+1):
        col = Counter()
        for s,b in ((a,n-a),(n-a,a)):
            for u in range(1,s//2+1):
                shape = tuple(sorted((u,s-u,b)))
                col[shape] += comb(s,u)//(1+int(2*u==s))
                capacities[shape] = factorial(n)//(
                    prod(factorial(k) for k in shape)*
                    prod(factorial(k) for k in Counter(shape).values()))
        inc.append(col)
    return [(v,tuple(col[s] for col in inc)) for s,v in capacities.items()]

for n,limit in ((8,35),(9,56)):
    base, rows = flag_rows(n)
    print("n =", n, "G0 =",base,"split increments =",rows)
    caps = packing(n)
    stats = {k:Counter() for k in ("Milner","size","packing")}
    minima, samples = {}, defaultdict(list)
    def screen(m):
        g = tuple(b+sum(x*row[i] for x,row in zip(m,rows)) for i,b in enumerate(base))
        D = disc(g)
        size_ok = all(m[a-1] <= comb(n-1,a-1) for a in range(2,n//2+1))
        pack_ok = size_ok and all(sum(x*y for x,y in zip(m,col)) <= cap for cap,col in caps)
        for k,ok in (("Milner",True),("size",size_ok),("packing",pack_ok)):
            if ok:
                stats[k]["tested"] += 1
                stats[k]["D<0"] += D<0
                stats[k]["D=0"] += D==0
                stats[k]["nonpositive coefficient"] += min(g)<=0
                if k not in minima or D<minima[k][0]:
                    minima[k] = (D,m,g)
                if (D<0 or min(g)<=0) and len(samples[k])<3:
                    samples[k].append((m,g,D))
    screen((1,0,0,0))
    for j in range(limit+1):
        for k in range(limit-j+1):
            for l in range(limit-j-k+1):
                screen((0,j,k,l))
    for stage in stats:
        print(stage,dict(stats[stage]),"minimum (disc,counts,gamma) =",minima[stage],
              "first flagged =",samples[stage])
```
