```python
from collections import Counter
from functools import cache
from math import isqrt

D = 10**24

@cache
def weight(q):
    lo = isqrt(D*D // q)
    return lo, lo + (lo*lo*q != D*D)

def jumps(w, s):
    p = len(w)
    def reach(i, sign):
        j, cost = i + sign, 1
        while cost + w[j % p] <= s:
            cost += w[j % p]
            j += sign
        return j - i
    return ([reach(i, 1) for i in range(p)],
            [reach(i, -1) for i in range(p)])

def tables(f, levels):
    p, out = len(f), [f]
    for _ in range(1, levels):
        g = out[-1]
        out.append([x + g[(i+x) % p] for i, x in enumerate(g)])
    return out

def advance(X, f):
    p = len(f)
    return [x + f[x % p] for x in X]

def span(F, B, t):
    x = y = list(range(len(F[0])))
    for bit in range(t.bit_length()):
        if t >> bit & 1:
            x, y = advance(x, F[bit]), advance(y, B[bit])
    return max(a-b+1 for a, b in zip(x, y))

def radius(F, B, M):
    x = y = list(range(len(F[0])))
    t = 0
    for bit in reversed(range(len(F))):
        xx, yy = advance(x, F[bit]), advance(y, B[bit])
        if max(a-b+1 for a, b in zip(xx, yy)) < M:
            t += 1 << bit
            x, y = xx, yy
    return t+1

def search():
    words = base_cases = chorded = 0
    best_gap = best_slope = None
    for s in range(2, 13):
        seen = set()
        for a in range(1, 9):
            for b in range(9):
                for c in range(9):
                    for u in range(1, s+1):
                        w = (s,)*a + (1,)*b + (u,)*c
                        if w in seen:
                            continue
                        seen.add(w)
                        words += 1
                        p = len(w)
                        f, g = jumps(w, s)
                        d = [x-y for x, y in zip(f, g)]
                        Q = Counter(d[i]*d[(i+j) % p]
                                    for i in range(p) for j in range(1, f[i]+1))
                        lo = sum(n*weight(q)[0] for q, n in Q.items())
                        hi = sum(n*weight(q)[1] for q, n in Q.items())

                        # A step cannot skip a block of size s, in either direction.
                        h = v = 0
                        while v < p:
                            v += f[v % p]
                            h += 1
                        assert v == p
                        v = 0
                        for _ in range(h):
                            v += g[v % p]
                        assert v == -p

                        kmin = max(10, 2*s)//p + 1
                        last = max(5, kmin)+1
                        F = tables(f, (last*p).bit_length())
                        B = tables(g, (last*p).bit_length())
                        # By time h every forward trajectory has hit a barrier,
                        # and likewise backward. Subsequently h steps add +/-p.
                        assert span(F, B, h) < 5*p
                        I = list(range(p))
                        for T, delta in ((F, p), (B, -p)):
                            X = I
                            for bit in range(h.bit_length()):
                                if h >> bit & 1:
                                    X = advance(X, T[bit])
                            Y = X
                            for bit in range(h.bit_length()):
                                if h >> bit & 1:
                                    Y = advance(Y, T[bit])
                            assert all(y-x == delta for x, y in zip(X, Y))

                        # Thus rad(k+2)=rad(k)+h for k>=5. Check both
                        # parity bases and the exact sign of the gap increment.
                        params = (s, a, b, u, c)
                        extra = max(f) > 1
                        if extra:
                            chorded += 1
                            item = (2*lo-h*D, params, h, sorted(Q.items()))
                            if best_slope is None or item[0] < best_slope[0]:
                                best_slope = item
                        for k in range(kmin, last+1):
                            base_cases += 1
                            r = radius(F, B, k*p)
                            lower, upper = k*lo-r*D, k*hi-r*D
                            if upper < 0:
                                print("COUNTEREXAMPLE (s,a,b,u,c), k, p, radius, product counts per period, spans at r-1,r:",
                                      params, k, p, r, sorted(Q.items()),
                                      span(F,B,r-1), span(F,B,r))
                                return
                            assert lower >= 0, ("unresolved sign", params, k, r, Q)
                            if extra:
                                item = (lower, upper, params, k, p, h, r, sorted(Q.items()),
                                        span(F,B,r-1), span(F,B,r))
                                if best_gap is None or lower < best_gap[0]:
                                    best_gap = item
                            if k == last and 2*hi < h*D:
                                j = upper//(h*D-2*hi)+1
                                K = k+2*j
                                FF = tables(f, (K*p).bit_length())
                                BB = tables(g, (K*p).bit_length())
                                rr = radius(FF, BB, K*p)
                                assert rr == r+j*h and K*hi < rr*D
                                print("COUNTEREXAMPLE", params, K, p, rr, sorted(Q.items()),
                                      span(FF,BB,rr-1), span(FF,BB,rr))
                                return
                        assert 2*lo >= h*D, ("unresolved slope", params, Q)
    print("All admissible k certified. Distinct (s,w), chorded words, finite parity/base cases:",
          words, chorded, base_cases)
    print("D =", D, "; params = (s,a,b,u,c); Q = (degree product, forward edge count per period)")
    print("Smallest chorded lower gap certificate (scaled lower,upper,params,k,p,h,rad,Q,B(r-1),B(r)):", best_gap)
    print("Smallest chorded two-period gain certificate (scaled lower,params,h,Q):", best_slope)

search()
```
