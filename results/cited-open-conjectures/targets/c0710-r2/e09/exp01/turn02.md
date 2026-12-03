```python
from collections import defaultdict, Counter
from functools import lru_cache
from math import gcd, isqrt
from sympy import divisors, factorint

@lru_cache(None)
def divs(v):
    return tuple(map(int, divisors(v)))

@lru_cache(None)
def powers(v):
    return tuple(int(p**e) for p, e in factorint(v).items())

def search(H, target):
    cnt = Counter()
    best, witness = 0, None

    # w = w1, A = W_E, C = P/(w*A), k = b^2*P/q (1 or 2).
    # D = n*b*w*C is the positive difference, z = m*b*w*A the folded one.
    # z*D <= 2Hq gives L = k*m*n*w <= 2H.
    # If g,h are the respective index gaps for z,D, the larger roots are
    # x=(z+gq/z)/2 and u=(D+hq/D)/2. Multiply both by 2kmn/b:
    #   X = k*m^2*n*w*A + n*g*C,  U = k*m*n^2*w*C + m*h*A.
    # X^2 = U^2 mod AC; gcd(A,C)=1. Thus A | n^2*(g^2-L^2)
    # and C | m^2*(h^2-L^2). At g=L or h=L one root pair has both
    # sum and difference divisible by b*w, contradicting primitivity.
    for w in range(19, 2*H + 1):
        if len(powers(w)) != 1:
            continue
        for k in (1, 2):
            cap = 2*H//(k*w)
            if k == 2 and w % 2 == 0:
                continue
            for m in range(1, cap+1):
                for n in range(1, cap//m+1):
                    L = k*m*n*w
                    def groups(scale, maxr):
                        out = [defaultdict(list) for _ in range(maxr+1)]
                        for gap in range(1, H+1):
                            if gap == L:
                                continue
                            for d in divs(scale**2 * abs(gap**2-L**2)):
                                pp = powers(d)
                                r = len(pp)
                                if (r <= maxr and gcd(d,w) == 1
                                    and (not pp or max(pp) <= w)
                                    and (k == 1 or d % 2)):
                                    out[r][d].append(gap)
                        return out
                    As, Cs = groups(n, 4), groups(m, 7)
                    for r, aa in enumerate(As):
                        # With a unit 2-weight there are six nonunit suffix
                        # coordinates; otherwise seven. A unit can go in C.
                        for unit in (False, True):
                            if not unit and k == 2:
                                continue
                            s = 7-int(unit)-r
                            for A, gs in aa.items():
                                for C, hs in Cs[s].items():
                                    if gcd(A,C) != 1:
                                        continue
                                    P = w*A*C
                                    if unit and P % 2 == 0:
                                        continue
                                    b = 2 if unit or P % 2 == 0 else 1
                                    q = b*b*P//k
                                    D, z = n*b*w*C, m*b*w*A
                                    if D*D >= H*q:
                                        continue
                                    cnt["factor_splits"] += 1
                                    zpairs = []
                                    for g in gs:
                                        t, rem = divmod(g*q,z)
                                        if rem or (t-z) % 2 or t == z:
                                            continue
                                        x, y = (t+z)//2, abs(t-z)//2
                                        if gcd(x,q) == 1:
                                            zpairs.append((y*y,x*x))
                                    if not zpairs:
                                        continue
                                    for h in hs:
                                        S, rem = divmod(h*q,D)
                                        if rem or S <= D or (S-D) % 2:
                                            continue
                                        u, v = (S+D)//2, (S-D)//2
                                        if gcd(u,q) != 1:
                                            continue
                                        v2, u2 = v*v, u*u
                                        for y2, x2 in zpairs:
                                            if (x2-u2) % q:
                                                continue
                                            lo, hi = min(y2,v2), max(x2,u2)
                                            span = (hi-lo)//q
                                            if span > H:
                                                continue
                                            cnt["joint_seed_occurrences"] += 1
                                            hits = []
                                            for i in range(span-H,H+1):
                                                val = lo+i*q
                                                if val >= 0 and isqrt(val)**2 == val:
                                                    hits.append(i)
                                            left = 0
                                            for right, i in enumerate(hits):
                                                while i-hits[left] > H:
                                                    left += 1
                                                num = right-left+1
                                                if num > best:
                                                    start = min(0,hits[left])
                                                    best = num
                                                    witness = (lo+start*q,q,
                                                               [j-start for j in hits
                                                                if start <= j <= start+H])
                                            if best >= target:
                                                print("WIN",H,witness,flush=True)
                                                return
    bench = [i for i in range(H+1) if isqrt(1+24*i)**2 == 1+24*i]
    print("H, benchmark, split occurrences, joint seeds, best joint-window, witness:",
          H, bench, cnt["factor_splits"], cnt["joint_seed_occurrences"],
          best, witness, flush=True)

search(56,13)
search(69,14)
```
