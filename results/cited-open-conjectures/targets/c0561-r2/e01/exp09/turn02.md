```python
from bisect import bisect_left
from functools import lru_cache
from math import comb, gcd

# Tilted cuts: give each ordered pair in state 00,10,01,11
# score 0,u,v,w, respectively, and each selected tail point score t.
# F consists of ALL inclusion-maximal sets of score <= c.
def tilted(m):
    H = [(m-l-r-f,l,r,f) for f in range(m+1)
         for l in range(m-f+1) for r in range(m-f-l+1)]
    N = len(H)
    idx = {h:i for i,h in enumerate(H)}
    wt = [comb(m,e)*comb(m-e,l)*comb(m-e-l,r) for e,l,r,f in H]
    assert sum(wt) == 4**m

    @lru_cache(None)
    def ext(e,l,r,f,A,B,C,D,U):
        if U:
            return (ext(e,l,r,f,A,B,C+1,D,U-1) |
                    ext(e,l,r,f,A,B,C,D+1,U-1))
        if A:
            return ext(e+1,l,r,f,A-1,B,C,D,0) | ext(e,l,r+1,f,A-1,B,C,D,0)
        if B:
            return ext(e,l+1,r,f,0,B-1,C,D,0) | ext(e,l,r,f+1,0,B-1,C,D,0)
        if C:
            return ext(e+1,l,r,f,0,0,C-1,D,0) | ext(e,l+1,r,f,0,0,C-1,D,0)
        if D:
            return ext(e,l,r+1,f,0,0,0,D-1,0) | ext(e,l,r,f+1,0,0,0,D-1,0)
        return 1 << idx[e,l,r,f]

    @lru_cache(None)
    def pair_refs(b,L,R):
        out = []
        for e in range(b+1):
            for l in range(b-e+1):
                for r in range(b-e-l+1):
                    f = b-e-l-r
                    for x in range(L+1):
                        for y in range(R+1):
                            v = (e,l,r,f,L-x,x,R-y,y,m-b-L-R)
                            out.append((ext(*v),v))
        return out

    for s in (0,1,3,6):
        n = 2*m+s
        bounds = [comb(n,d) for d in range(n//2+1)]
        T = [comb(s,j) for j in range(s+1)]
        bits = [[1 << (i+j*N) for j in range(s+1)] for i in range(N)]

        @lru_cache(None)
        def shapes(K):
            a = [(b,L,K-k-2*b-L,k) for k in range(min(s,K)+1)
                 for b in range((K-k)//2+1) if K-k-b <= m
                 for L in range(K-k-2*b+1)]
            return sorted(a,key=lambda z:(z[0],abs(z[3]*n-s*K),
                                          abs(z[1]-z[2]),z[1]))

        @lru_cache(None)
        def tests(b,L,R,k):
            # Replicate a pair mask across exactly the compatible tail ranks.
            return [(sum(M << (j*N) for j in range(x,x+s-k+1)),v,x)
                    for M,v in pair_refs(b,L,R) for x in range(k+1)]

        weights = allcuts = eligible = first = 0
        hardest = None
        for w in range(3,10):
            for u in range(1,w-1):
                for v in range(u+1,w):
                    for t in (range(1,5) if s else (0,)):
                        if gcd(gcd(u,v),gcd(w,t)) != 1:
                            continue
                        weights += 1
                        last = m*w+s*t
                        allcuts += last+1
                        flips = [0]*(last+2)
                        delta = [0]*(last+2)
                        for i,(e,l,r,f) in enumerate(H):
                            q = u*l+v*r+w*f
                            inc = min(u if e else last+1,
                                      w-u if l else last+1,
                                      w-v if r else last+1)
                            for j in range(s+1):
                                a = q+j*t
                                # Monotonicity makes a one-point extension
                                # necessary and sufficient for nonmaximality.
                                z = min(a+min(inc,t) if j<s else a+inc,last+1)
                                bit = bits[i][j]
                                count = wt[i]*T[j]
                                flips[a] ^= bit
                                flips[z] ^= bit
                                delta[a] += count
                                delta[z] -= count
                        events = [c for c in range(last+2) if flips[c]]
                        fam = size = 0
                        for c,cn in zip(events,events[1:]):
                            fam ^= flips[c]
                            size += delta[c]
                            d = bisect_left(bounds,size)-1
                            if d < 4:
                                continue
                            gap = cn-c
                            eligible += gap
                            failures = []
                            for sh in shapes(d+1):
                                missing = next(((word,x) for mask,word,x in tests(*sh)
                                                if not (mask & fam)), None)
                                if missing is None:
                                    if not failures:
                                        first += gap
                                    rec = (len(failures),size-bounds[d],d,
                                           (u,v,w,t,c),size,sh,1 << (d+1))
                                    if hardest is None or rec[:2] > hardest[:2]:
                                        hardest = rec
                                    break
                                failures.append((sh,missing))
                            else:
                                print("COUNTEREXAMPLE m,s,u,v,w,t,c,d,size,bound",
                                      m,s,u,v,w,t,c,d,size,bounds[d])
                                print("For each (both,left,right,tail), missing",
                                      "(nine-word vector,tail ones):",failures,flush=True)
                                return True
                        assert (fam ^ flips[events[-1]]) == 0
                        assert size + delta[events[-1]] == 0
        print("m,s",m,s,"weight tuples,cutoffs,size-eligible,first-probe rejects",
              (weights,allcuts,eligible,first),
              "hardest (prior misses,surplus,d,(u,v,w,t,c),size,shattered shape,traces)",
              hardest,flush=True)
        tests.cache_clear()
        shapes.cache_clear()
    pair_refs.cache_clear()
    ext.cache_clear()
    return False

for m in range(4,15):
    if tilted(m):
        break
```
