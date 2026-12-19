```python
from functools import lru_cache
from itertools import product

def experiment(q):
    M, K = q - 1, 5*q
    branches = []
    for Y in sorted(range(K + 1), key=lambda y: abs(2*y - K)):
        r = (2*Y, 2*Y, -Y, -Y, -Y, -3*Y)
        choices = [tuple(z for z in (v % q, v % q - q) if -M <= z <= M) for v in r]
        for d in product(*choices):
            if sum(d) == K - 2*Y:
                lo = tuple(max(0, -z) for z in d)
                if sum(lo) <= Y:
                    branches.append((Y, d, lo))

    def witness(c):
        A, B = c[:6], c[6:]
        for Y, d, lo in branches:
            hi = tuple(min(b, a-z) for a,b,z in zip(A,B,d))
            if min(h-l for h,l in zip(hi,lo)) < 0 or sum(hi) < Y:
                continue
            y = list(lo)
            left = Y - sum(y)
            for i in range(6):
                t = min(left, hi[i]-y[i])
                y[i] += t
                left -= t
            x = tuple(z+t for z,t in zip(d,y))
            w = x + tuple(y)
            assert sum(w) == K and all(0 <= t <= b for t,b in zip(w,c))
            assert all((Y+d[i]+(d[5] if i < 2 else 0)) % q == 0 for i in range(5))
            return w
        return None

    def canon(c):
        def order(a,b):
            p = list(zip(a,b))
            p = sorted(p[:2], reverse=True) + sorted(p[2:5], reverse=True) + p[5:]
            return tuple(x for x,y in p) + tuple(y for x,y in p)
        return max(order(c[:6],c[6:]), order(c[6:],c[:6]))

    for L in (10*q-5, 10*q-11):
        bad = set()
        @lru_cache(None)
        def visit(c):
            w = witness(c)
            if w is None:
                bad.add(c)
                return
            # Find a witness that survives a large uniform reduction of the caps.
            low, high = 0, M
            while low+1 < high:
                h = (low+high)//2
                t = witness(tuple(max(0,z-h) for z in c))
                if t is None:
                    high = h
                else:
                    low, w = h, t
            # Any profile not containing w must violate at least one of its counts.
            for i,t in enumerate(w):
                if t and sum(c)-c[i]+t-1 >= L:
                    visit(canon(c[:i]+(t-1,)+c[i+1:]))
        visit((M,)*12)
        top = max(map(sum,bad), default=None)
        print("q,L,boxes,bad_boxes,max_bad_length:", q,L,visit.cache_info().currsize,len(bad),top)
        if bad:
            for c in sorted(z for z in bad if sum(z)==top)[:12]:
                print("  maximal-length bad caps A,B:",c[:6],c[6:])
        else:
            c = [M]*12
            remaining = 12*M-L
            for i in (5,11,0,6,1,7,2,8,3,9,4,10):
                t = min(c[i],remaining)
                c[i] -= t
                remaining -= t
            w = witness(tuple(c))
            print("  concentrated-deficit example A,B,x,y:",tuple(c[:6]),tuple(c[6:]),w[:6],w[6:])
        visit.cache_clear()

for q in (8,9):
    experiment(q)
```
