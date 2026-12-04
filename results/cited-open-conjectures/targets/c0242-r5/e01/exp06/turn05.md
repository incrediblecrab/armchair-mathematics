```python
from functools import lru_cache
from itertools import combinations
from math import comb, prod
from time import monotonic
import numpy as np

# Close the finite gaps left by the unbounded-q tail test. Each completed
# span below covers every even starting radius a and every admissible m.
start = monotonic()
S = 1 << 60
M0 = 4097
signs = (1, -1, -1, 1, 1)
completed = []
hits = []
progress = {}

def clock():
    if monotonic() - start > 264:
        raise TimeoutError

def run(w):
    shapes = [(b,c,d) for b,c in combinations(range(1,w,2),2)
              for d in range(c+1,w,2)]
    assert len(shapes) == comb(w//2, 3)
    counts = dict(sieved_q=0, exact_crossings_tested=0, integer_H_zeros=0)
    progress.clear()
    progress.update(span=w, stage="unbounded tails")

    @lru_cache(maxsize=1536)
    def box(lo, hi, k, v):
        # q=a/2 in [lo,hi], hi=0 denotes infinity; u=(m-a)/(m+a+1).
        # Bound R_j=B_(a+j)/B_a and j*(1+(j-1)/(4q+1))*R_j.
        D = 1 << k
        t = 4*lo+1
        T = 4*hi+1
        L,U,JL,JU = [S],[S],[0],[0]
        for j in range(1,w+1):
            i = j-1
            g = (D-v)*i
            l = L[-1]*max(0,v*t-g)//(D*t+g)
            if hi:
                h = (D-v-1)*i
                den = D*T+h
                n = max(0,(v+1)*T-h)
                u = (U[-1]*n+den-1)//den
                jl = j*(T+i)*l//T
            else:
                u = (U[-1]*(v+1)+D-1)//D
                jl = j*l
            L.append(l)
            U.append(u)
            JL.append(jl)
            JU.append((j*(t+i)*u+t-1)//t)
        return L,U,JL,JU

    def possible(J,lo,hi,depth):
        b,c,d = J
        todo = [(1,1)]  # u<=1/2 already contradicts R_b+R_c>=1.
        while todo:
            k,v = todo.pop()
            if hi and (v+1)*(M0+2*hi+1) < (1<<k)*(M0-2*hi):
                continue
            L,U,JL,JU = box(lo,hi,k,v)
            if (S+L[d]+L[w] > U[b]+U[c] or S+U[d]+U[w] < L[b]+L[c]
                or JL[d]+JL[w] > JU[b]+JU[c] or JU[d]+JU[w] < JL[b]+JL[c]):
                continue
            if k == depth:
                return True
            todo.extend(((k+1,2*v), (k+1,2*v+1)))
        return False

    thresholds = ((1,12),(16,12),(256,13),(4096,14),(65536,16),
                  (1000001,18),(16000001,21),(1<<30,24),(1<<36,32))
    tail = {}
    for i,J in enumerate(shapes):
        if i%128 == 0:
            clock()
        for cutoff,depth in thresholds:
            if not possible(J,cutoff,0,depth):
                tail[J] = cutoff
                break
        else:
            print("Unresolved tail:",w,J,flush=True)
            return False
    box.cache_clear()

    @lru_cache(maxsize=None)
    def modtable(p):
        x = np.arange(p,dtype=np.int32)
        z = (x[None,:]+4*x[:,None]+1)%p
        fall = [np.ones(p,dtype=np.int32)]
        for j in range(w):
            fall.append(fall[-1]*(x-j)%p)
        W = [None]*(w+1)
        suf = np.ones_like(z)
        for j in range(w,-1,-1):
            W[j] = (suf*fall[j]%p).astype(np.int16)
            if j:
                suf = suf*(z+j-1)%p
        return W,W[0]+W[w]

    def exact(J,q):
        a = 2*q
        gaps = (0,*J,w)
        r = tuple(a+j for j in gaps)
        t = 4*q+1
        co = tuple(s*(i*i-a*a) for s,i in zip(signs,r))
        def weights(m):
            x = m-a
            return [prod(range(x-j+1,x+1))*prod(range(x+t+j,x+t+w))
                    for j in gaps]
        def h(m):
            return sum(c*y for c,y in zip(co,weights(m)))
        lo = max(M0,r[-1])
        hi = r[-1]*(r[-1]-1)-a*a
        counts["exact_crossings_tested"] += 1
        if hi < lo or h(lo)>0:
            return
        while lo < hi:
            mid = (lo+hi)//2
            if h(mid)>=0:
                hi = mid
            else:
                lo = mid+1
        W = weights(lo)
        if sum(c*y for c,y in zip(co,W)):
            return
        counts["integer_H_zeros"] += 1
        A = sum(s*y for s,y in zip(signs,W))
        T = sum(s*i*i*y for s,i,y in zip(signs,r,W))
        assert T == a*a*A
        if not A:
            Q4 = sum(s*i**4*y for s,i,y in zip(signs,r,W))
            assert Q4 > 0
            hit = dict(n=2*lo, radii=r, scaled_binomials=W,
                       scaled_centered_moments=(A,0,T,0,Q4), deficit=4)
            hits.append(hit)
            print("CERTIFICATE:",hit,flush=True)

    def sieve(J,lo,hi):
        b,c,d = J
        qs = np.arange(lo,hi+1,dtype=np.int64)
        counts["sieved_q"] += len(qs)
        # x=m-a. P(x,t) is the signed sum of the five cleared products.
        # Both P(x,t) and P(x-1,t) must vanish, also at m=e.
        for p in (257,347,433):
            W,E = modtable(p)
            h = qs%p
            val = E[h]+W[d][h]-W[b][h]-W[c][h]
            zero = (val==0)|(val==p)|(val==-p)|(val==2*p)
            ok = ((zero[:,1:] & zero[:,:-1]).any(axis=1)
                  | (zero[:,0] & zero[:,-1]))
            qs = qs[ok]
            if not len(qs):
                return
        for q in qs:
            exact(J,int(q))

    def finite(lo,hi,Js):
        clock()
        if (4*w-2)*hi+w*(w-1) < M0:
            return
        depth = min(40,10+lo.bit_length())
        keep = []
        for i,J in enumerate(Js):
            if i%128==0:
                clock()
            if possible(J,lo,hi,depth):
                keep.append(J)
        if not keep:
            return
        if hi-lo<64:
            for i,J in enumerate(keep):
                if i%32==0:
                    clock()
                sieve(J,lo,hi)
        else:
            mid = (lo+hi)//2
            finite(lo,mid,keep)
            finite(mid+1,hi,keep)

    progress.update(stage="finite q intervals",max_tail=max(tail.values()))
    lo = 1
    while lo < max(tail.values()):
        progress["current_q_bin_start"] = lo
        finite(lo,2*lo-1,[J for J in shapes if tail[J]>lo])
        lo *= 2
    box.cache_clear()
    modtable.cache_clear()
    completed.append((w,len(shapes)))
    print("CLOSED span",w,"all q,m; shapes",len(shapes),"largest tail cutoff",
          max(tail.values()),counts,"total hits",len(hits),
          "seconds",round(monotonic()-start,1),flush=True)
    return True

try:
    for w in range(48,129,2):
        if not run(w):
            break
except TimeoutError:
    print("Time cutoff:",progress,flush=True)
print("Fully closed new spans and shape counts:",completed)
print("New shapes closed:",sum(k for _,k in completed),"certificates:",hits)
```
