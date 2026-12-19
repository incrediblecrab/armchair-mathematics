```python
from math import gcd, isqrt, prod
from itertools import product
from bisect import bisect_left, bisect_right
from collections import Counter
from sympy import factorint

Ns = (222, 100, 57)
H = max(Ns) - 1
bench = [0]
for j in range(H+1):
    b = 1+24*j
    bench.append(bench[-1] + (isqrt(b)**2 == b))

def mul(z, w):
    a,b = z
    c,d = w
    return a*c-b*d, a*d+b*c

primes = (5,13,17,29,37,41,53)
gauss = ((2,1),(3,2),(4,1),(5,2),(6,1),(5,4),(7,2))
choices = []
for p,z in zip(primes, gauss):
    c = (z[0], -z[1])
    choices.append((((1,0),), (z,c), (mul(z,z),(p,0),mul(c,c))))

raw_pairs, raw_scaled = Counter(), Counter()
shortest = {}
circles = pair_count = 0
for es in product(range(3), repeat=len(primes)):
    C = 2*prod(p**e for p,e in zip(primes,es))
    zs = [(1,1)]
    for i,e in enumerate(es):
        if e:
            zs = [mul(z,w) for z in zs for w in choices[i][e]]
    reps = {tuple(sorted((abs(x),abs(y)))) for x,y in zs}
    assert all(x*x+y*y == C for x,y in reps)
    small = sorted(x*x for x,y in reps if x<y)
    assert len(small) == prod(e+1 for e in es)//2
    circles += 1
    pair_count += len(small)*(len(small)-1)//2
    if C == 1802:
        print("control", C, sorted(reps))
        assert small == [121,841] and gcd(841-121, 961-121) == 120
    for i,s0 in enumerate(small):
        span = C-2*s0
        for ii in range(i+1, len(small)):
            s1 = small[ii]
            # s2=C-s1, s3=C-s0; the two gcd formulas are equal.
            G = gcd(s1-s0, span)
            w0 = span//G
            if w0 > H:
                continue
            assert G == gcd(s1-s0, C-s1-s0)
            for N in Ns:
                if w0 < N:
                    raw_pairs[N] += 1
                    raw_scaled[N] += (N-1)//w0
            for k in range(1, H//w0+1):
                w = k*w0
                A,q = k*k*s0, k*G
                g = gcd(A,q)
                key = (q//g, A//g)
                if key not in shortest or w < shortest[key][0]:
                    shortest[key] = (w,A,q,C,s0,s1,G,k)

def square(n):
    return n >= 0 and isqrt(n)**2 == n

distinct, best, wins = Counter(), {}, []
tested = 0
for (s,t),seed in shortest.items():
    w,A,q,C,s0,s1,G,k = seed
    d = k*(s1-s0)//G
    assert 0 < d < w-d and all(square(A+j*q) for j in (0,d,w-d,w))
    hits = [j for j in range(max(w-H, -(A//q)), H+1) if square(A+j*q)]
    split = bisect_right(hits,0)
    end0 = bisect_left(hits,w)
    benchmark_family = s == 24 and square(t) and gcd(t,6) == 1
    for i in range(split):
        start = hits[i]
        for z in range(end0, bisect_right(hits,start+H)):
            n = max(6, hits[z]-start+1)
            count = z-i+1
            tested += 1
            if count > bench[n]:
                wins.append((n,A+start*q,q,count,bench[n],seed))
        for N in Ns:
            if w-start >= N:
                continue
            count = bisect_right(hits,start+N-1)-i
            for label in (("all",) if benchmark_family else ("all","other")):
                if count > best.get((N,label),(0,))[0]:
                    best[N,label] = (count,start,seed)
    for N in Ns:
        distinct[N] += w < N

print("circles, distinct-representation pairs, deduplicated anchored slopes:",
      circles, pair_count, len(shortest))
print("containing hit-endpoint intervals checked for any winning N=6..222:",
      tested, "wins:", len(wins))
for win in wins[:5]:
    print("WIN",win)
for N in Ns:
    print("N, benchmark, qualifying representation pairs, scaled seeds, distinct slopes:",
          N, bench[N], raw_pairs[N], raw_scaled[N], distinct[N])
    for label in ("all","other"):
        count,start,(w,A,q,C,s0,s1,G,k) = best[N,label]
        f = prod(int(p)**(int(e)//2) for p,e in factorint(gcd(A,q)).items())
        a,step = (A+start*q)//(f*f), q//(f*f)
        cert = [(j,isqrt(a+j*step)) for j in range(N) if square(a+j*step)]
        assert len(cert) == count
        print(label, count, "(C,s0,s1,G,k,w,start)", (C,s0,s1,G,k,w,start),
              "(a,q)", (a,step), "(index,root)", cert)
```
