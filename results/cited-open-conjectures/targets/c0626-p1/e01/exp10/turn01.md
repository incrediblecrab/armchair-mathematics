```python
from itertools import product
from functools import lru_cache
from time import monotonic
import numpy as np

def experiment(q, seconds):
    start = monotonic()
    # Column order: 0,e1,e2,e3,e4,e5,u. The first seven caps are A.
    d = (q, q, q, q//2, q//2)
    need = 5*q
    L = 10*q-6
    patterns = []
    for t in range(2*q-1):
        for xi in product(*(range((-t) % n, 2*q-1, n) for n in d)):
            x0 = need-t-sum(xi)
            if 0 <= x0 < 2*q-1:
                patterns.append((x0, *xi, t))
    X = np.array(patterns, dtype=np.int32)
    residue = (X[:, -1] % 2)*(q//2)
    stats = dict(boxes=0, cuts=0, pruned=0, roots=0)

    def witness(c):
        a,b = np.array(c[:7]), np.array(c[7:])
        ix = np.flatnonzero((X <= a+b).all(axis=1))
        if not len(ix):
            return None
        x = X[ix]
        lo = np.maximum(0, x-a)
        hi = np.minimum(x, b)
        left = lo.sum(axis=1)
        target = left + (residue[ix]-left) % q
        good = np.flatnonzero(target <= hi.sum(axis=1))
        if not len(good):
            return None
        # Prefer a witness supported on fewer columns.
        k = good[np.argmin(np.count_nonzero(x[good], axis=1))]
        y = lo[k].copy()
        rem = int(target[k]-left[k])
        for i in np.argsort(-(hi[k]-y)):
            z = min(rem, int(hi[k,i]-y[i]))
            y[i] += z
            rem -= z
        w = tuple(map(int, np.r_[x[k]-y, y]))
        assert sum(w)==need and all(0<=v<=u for v,u in zip(w,c))
        assert all((w[i]+w[i+7]+w[6]+w[13])%d[i-1]==0 for i in range(1,6))
        assert (sum(w[7:])+(q//2)*(w[6]+w[13]))%q==0
        return w

    def canon(c):
        def normal(a,b):
            p = [0, *sorted((1,2,3), key=lambda i:(a[i],b[i])),
                 *sorted((4,5), key=lambda i:(a[i],b[i])), 6]
            return tuple(a[i] for i in p)+tuple(b[i] for i in p)
        return min(normal(c[:7],c[7:]),normal(c[7:],c[:7]))

    @lru_cache(None)
    def visit(c):
        if monotonic()-start > seconds:
            raise TimeoutError
        stats['boxes'] += 1
        w = witness(c)
        if w is None:
            a = list(c)
            excess = sum(a)-L
            for i in range(14):
                r = min(a[i],excess)
                a[i] -= r
                excess -= r
            assert sum(a)==L and witness(a) is None
            return tuple(a)
        # Find a witness well inside this box, so each child is smaller.
        s, e = 0, max(c)+1
        while e-s>1:
            m=(s+e)//2
            inner=tuple(max(0,v-m) for v in c)
            z=witness(inner) if sum(inner)>=need else None
            if z is None:
                e=m
            else:
                s,w=m,z
        stats['cuts'] += 1
        for i,v in enumerate(w):
            if not v:
                continue
            if sum(c)-c[i]+v-1 < L:
                stats['pruned'] += 1
                continue
            ans=visit(canon(c[:i]+(v-1,)+c[i+1:]))
            if ans is not None:
                return ans
        return None

    # A counterexample cannot contain a q-zero. Here is why:
    # Two disjoint q-zeros give available padding lengths 0,q,2q. With
    # padding 0,...,b (in units q), b=2,3,4, Olson in G+C_q finds a
    # j-block, 1<=j<=5, in 6q-6 remaining terms. Either j+b>=5 or
    # j<=b+1 and the padding interval grows. Thus two q-zeros suffice.
    # If exactly one q-zero exists, remove it. Olson in G+C_(4q)
    # gives a 4q- or 8q-zero in the remaining 9q-6 terms. In the 8q
    # case a 3q-zero has a 5q-zero complement. If neither 4q nor 5q
    # is achievable as required, applying Olson in G+C_q twice inside
    # the 8q-zero gives two disjoint 2q-zeros (q,3q,4q,5q excluded).
    # Hence only q-zero-free tables need examination.
    #
    # Each cap is then <q. In each color at most one of 0,e4,e5
    # can have cap >=q/2: two such half-blocks form a q-zero.
    def layer(i):
        return tuple(q//2-1 if j in (0,4,5) and i!=j else q-1
                     for j in range(7))
    roots=sorted({canon(layer(i)+layer(j)) for i,j in product((0,4,5),repeat=2)})
    print("q",q,"quotient patterns",len(X),"canonical roots",len(roots),flush=True)
    try:
        for root in roots:
            ans=visit(root)
            if ans is not None:
                print("COUNTEREXAMPLE q,A,B:",q,ans[:7],ans[7:],flush=True)
                return True
            stats['roots'] += 1
        print("EXHAUSTED",q,stats,flush=True)
    except TimeoutError:
        print("PARTIAL",q,stats,flush=True)
    finally:
        visit.cache_clear()
    return False

if not experiment(8,95):
    experiment(16,155)
```
