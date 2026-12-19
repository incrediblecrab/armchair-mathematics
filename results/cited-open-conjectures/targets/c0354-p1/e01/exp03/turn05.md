```python
from functools import cache
from math import comb
from time import monotonic

# Change (p,q,n), including the original p=q=2 case and asymmetric cases.
# For each completed triple maximize over ALL private splits and ALL
# profiles, excluding only the case where both credits are identically zero.
start = monotonic()
off = (0, 0, ())

@cache
def T(d, k):
    return sum(comb(d, j) for j in range(max(0, k), d+1))

def kat(d, t):
    if d < t:
        return 0
    z = (d-t) % 2
    return (1 << z)*T(d-z, (d-z+t)//2)

def profile(m, hs):
    return tuple(sum((k >= h)-(m-k >= h) for h in hs) for k in range(m+1))

def direct(a, b, P, Q, f, g):
    D, zx, hs = f
    A, zy, js = g
    F, G = profile(D+zx, hs), profile(A+zy, js)
    return sum(comb(A,i)*comb(D,j)*T(a-A,P-i-F[j+zx*e])
               * T(b-D,Q-D+j-G[A-i+zy*(1-e)])
               for e in (0,1) for i in range(A+1) for j in range(D+1))

def widths(v):
    return [(0,0)]+[(d,z) for d in range(v,-1,-1) for z in (1,0) if d+z >= 2]

def num(w):
    return (1 << (sum(w)//2))-1 if w != (0,0) else 1

class Win(Exception):
    pass

def experiment(p, q, R):
    n = p+q+2*R+1
    B = max(kat(d,p)*kat(n-d,q) for d in range(n+1))
    splits = []
    for r in range(R+1):
        s = R-r
        a, b, P, Q = p+2*r, q+2*s, p+r, q+s
        if p == q and a < b:
            continue
        if a < b:
            a,b,P,Q = b,a,Q,P
        splits.append((a,b,P,Q))
    B0 = lambda a,b,P,Q: 2*T(a,P)*T(b,Q)
    assert B == max(B0(*sp) for sp in splits)
    splits.sort(key=lambda sp:B0(*sp), reverse=True)

    # A full opposing gate with its sole step at the last input loses
    # precisely one private boundary layer in one z slice.
    seeds = []
    for a,b,P,Q in splits:
        base = B0(a,b,P,Q)
        seeds += [(base-comb(a,P), (a,b,P,Q,(b,1,(b+1,)),off)),
                  (base-comb(b,Q), (a,b,P,Q,off,(a,1,(a+1,))))]
    best,witness = max(seeds)
    assert direct(*witness) == best
    covered = 0
    W,offset,mask = n+2,1 << n,(1 << (n+2))-1

    def solve_split(a,b,P,Q):
        nonlocal best,witness,covered
        wx,wy = widths(b),widths(a)
        before = covered
        mult = 2 if p == q and a != b else 1

        @cache
        def marked(d,y):
            return tuple((k,comb(d,k)*comb(b-d,y-d+k))
                         for k in range(d+1) if 0 <= y-d+k <= b-d)

        @cache
        def packed(A,z,e,u):
            m = A+z
            c = [0]
            for k in range(A+1):
                c.append(c[-1]+comb(A,k)*T(a-A,P-u-A+k))
            shift = z*(1-e)
            pos = neg = 0
            for h in range(m,(m+1)//2,-1):
                pos = (pos << W)+c[-1]-c[min(A+1,max(0,h-shift))]
                neg = (neg << W)+c[min(A+1,max(0,m-h-shift+1))]
            return pos,neg

        def distribution(d,z,F):
            rows,base = [],0
            for e in (0,1):
                for y in range(b+1):
                    by = {}
                    for k,c in marked(d,y):
                        u = F[k+z*e]
                        by[u] = by.get(u,0)+c
                    rows.append(tuple(by.items()))
                    if y >= Q:
                        base += sum(c*T(a,P-u) for u,c in by.items())
            return rows,base

        def response(w,data,trace=False):
            rows,base = data
            A,z = w
            m = A+z
            K = m//2
            if not K:
                return (base,()) if trace else base
            init = offset*((1 << (W*K))-1)//mask
            prev = [0]*(K+1)
            paths = [()]*(K+1) if trace else None
            opt = -1
            for i in range(1,min(K,Q)+1):
                # Beyond cap Q there is no further positive Y layer to add.
                v = init
                for e in (0,1):
                    idx = e*(b+1)+Q
                    v += sum(c*packed(A,z,e,u)[0] for u,c in rows[idx-i])
                    if Q+i-1 <= b:
                        v -= sum(c*packed(A,z,e,u)[1] for u,c in rows[idx+i-1])
                v >>= W*(i-1)
                cur = [0]*(K+1)
                if trace:
                    new = [()]*(K+1)
                for t in range(i,K+1):
                    h = (m+1)//2+t
                    score = prev[t-1]+(v & mask)-offset
                    v >>= W
                    if t == i or score > cur[t-1]:
                        cur[t] = score
                        if trace:
                            new[t] = paths[t-1]+(h,)
                    else:
                        cur[t] = cur[t-1]
                        if trace:
                            new[t] = new[t-1]
                prev = cur
                if trace:
                    paths = new
                if base+cur[K] > opt:
                    opt = base+cur[K]
                    if trace:
                        js = paths[K]
            return (opt,js) if trace else opt

        def tree(d,z,hs,active):
            nonlocal covered,best,witness
            if monotonic()-start > 267:
                raise TimeoutError
            m = d+z
            last = hs[-1] if hs else (m+1)//2
            need = int(not hs and (d,z)!=(0,0))
            ways = (1 << (m-last))-need
            F = profile(m,hs)
            U = tuple(u+max(0,k-last)-max(0,need-k) for k,u in enumerate(F))
            upper = distribution(d,z,U)
            live = []
            for w in active:
                if response(w,upper) <= best:
                    covered += mult*ways*num(w)
                else:
                    live.append(w)
            if not live:
                return
            if not need:
                exact = upper if U == F else distribution(d,z,F)
                for w in live:
                    N = response(w,exact)
                    if N > best:
                        val,js = response(w,exact,True)
                        witness = (a,b,P,Q,(d,z,hs),(*w,js))
                        assert N == val == direct(*witness)
                        best = N
                        if best > B:
                            print("COUNTEREXAMPLE (n,p,q), B, N, witness:",
                                  (n,p,q),B,best,witness,flush=True)
                            raise Win
                    covered += mult*num(w)
            for h in range(m,last,-1):
                tree(d,z,hs+(h,),live)

        for d,z in wx:
            tree(d,z,(),wy if d+z else wy[1:])
        assert covered-before == mult*(sum(map(num,wx))*sum(map(num,wy))-1)
        marked.cache_clear()
        packed.cache_clear()

    for sp in splits:
        solve_split(*sp)
    assert direct(*witness) == best
    print("EXHAUSTIVE (n,p,q)",(n,p,q),"nonzero ordered representations",covered,
          "B",B,"best N-B",best-B,"(a,b,P,Q,X gate,Y gate)",witness,flush=True)

try:
    for p,q,R in [(2,2,12),(2,9,10),(5,11,8),(2,16,8),(4,7,12),
                  (8,8,10),(3,18,12),(2,2,24),(2,32,8),(3,5,20),
                  (6,16,20),(12,13,16),(2,16,32),(8,24,24)]:
        experiment(p,q,R)
except TimeoutError:
    print("Time limit in (p,q,R)",(p,q,R),"; only EXHAUSTIVE lines certify a full triple.")
except Win:
    pass
```
