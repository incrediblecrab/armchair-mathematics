```python
from math import comb
from itertools import product
from functools import lru_cache
from random import Random
from time import monotonic
import numpy as np

@lru_cache(maxsize=1024)
def binrow(n):
    return np.array([comb(n,i) for i in range(n+1)], dtype=object)

@lru_cache(maxsize=4096)
def interior(a,c,l,h):
    # k long labels active at this source must occur at both adjacent sinks.
    p = np.array([comb(c,k)*comb(a-k,l-k) for k in range(min(c,l)+1)],dtype=object)
    return np.convolve(p,binrow(h))

def components(kind,a,b,l,c,r):
    # u,v: the sink bits of [2,5]; h,g: sink counts of the other short block.
    pieces = []
    for u,v in product((0,1),repeat=2):
        ll = l-u
        if not 0 <= ll <= a: continue
        for g in (range(2) if kind=="Z" else range(1)):
            rr = r-g
            if not 0 <= rr <= a: continue
            for h in range(max(0,c-v-a),min(b,c-v)+1):
                cc = c-v-h
                pieces.append((comb(a,cc)*comb(b,h),binrow(ll),
                               interior(a,cc,ll,u*v+h),
                               interior(a,cc,rr,v+(h*g if kind=="Z" else 0)),
                               binrow(rr)))
    return pieces

def pair(A,B,s):
    lo,hi = max(0,s-len(B)+1),min(len(A)-1,s)
    if lo>hi: return lo,None
    return lo,A[lo:hi+1]*B[s-hi:s-lo+1][::-1]

def row(pieces,j,other,D):
    ans = np.zeros(D+1,dtype=object)
    for k,E,L,R,F in pieces:
        if j==1:
            i,P = pair(L,E,other[0])
            h,Q = pair(R,F,other[1])
            if P is None or Q is None: continue
            off = i+h
            part = np.convolve(P,Q)
        else:
            if j==2:
                E,L,R,F = F,R,L,E
                w,v = other
            else:
                v,w = other
            # y is the source count adjacent to E; the next two are v-y,w-v+y.
            lo,hi = max(0,v-len(R)+1,v-w),min(len(L)-1,v,v-w+len(F)-1)
            if lo>hi: continue
            Q = L[lo:hi+1]*R[v-hi:v-lo+1][::-1]*F[w-v+lo:w-v+hi+1]
            off = lo
            part = np.convolve(E,Q)
        ans[off:off+len(part)] += k*part
    return ans.tolist()

def trial(kind,a,b):
    rng = Random(20261203 + 97*a + 3*b + (kind=="N"))
    d = (a,a+1,a+1+b,a+1+b,a+1+(kind=="Z"),a+(kind=="Z"),a)
    caps = d[1::2]
    D = [d[i]+d[i+2] for i in (0,2,4)]
    profiles = set(product(*[(0,n//2,n) for n in caps]))
    profiles.update(product(*[(max(0,n-1),n) for n in caps]))
    profiles.update(tuple(rng.randint(0,n) for n in caps) for _ in range(20))
    nrows = nt = 0
    best = [None,None]  # maximal-sink profile versus all other sampled profiles
    for prof in sorted(profiles):
        pcs = components(kind,a,b,*prof)
        assert pcs
        keys = set()
        for i in range(20):
            _,*P = rng.choice(pcs)
            ends = [len(p)-1 for p in P]
            if i==0: ks = [h//2 for h in ends]
            elif i==1: ks = [(h+1)//2 for h in ends]
            elif i<6: ks = [rng.choice((0,h)) for h in ends]
            elif i<10: ks = [rng.choice((min(1,h),max(0,h-1))) for h in ends]
            else: ks = [rng.randint(0,h) for h in ends]
            sums = tuple(x+y for x,y in zip(ks,ks[1:]))
            for j in range(3): keys.add((j,sums[:j]+sums[j+1:]))
        for j,other in sorted(keys):
            rr = row(pcs,j,other,D[j])
            lo = next(i for i,x in enumerate(rr) if x)
            hi = len(rr)-1-next(i for i,x in enumerate(reversed(rr)) if x)
            nrows += 1
            if not all(rr[lo:hi+1]):
                print("GAP",kind,a,b,d,prof,2*j+2,other,rr,flush=True)
                return False
            t = int(prof!=caps)
            for i in range(lo+1,hi):
                A,B,C = rr[i-1:i+2]
                n,m = B*B,A*C
                nt += 1
                if n<m:
                    print("LC FAIL",kind,a,b,d,prof,2*j+2,other,i-caps[j],(A,B,C),flush=True)
                    return False
                if best[t] is None or n*best[t][1]<m*best[t][0]:
                    best[t] = n,m,(prof,2*j+2,other,i-caps[j],(A,B,C))
    print(kind,a,b,"profiles",len(profiles),"complete sampled rows",nrows,
          "positive interior triples",nt,"min floor(1000 B^2/AC) full/other",
          [1000*x[0]//x[1] for x in best],flush=True)
    if (kind,a,b) in [("Z",24,1),("N",12,48)]:
        print("nonmaximal-sink witness: sinks, direction, other pair sums, center q, ABC",
              best[1][2],flush=True)
    return True

def main():
    # Confirm the factored count against previously computed exact entries.
    assert row(components("Z",9,1,10,11,10),0,(11,10),20)[9:12] == [
        7221797154,8385128180,7221797154]
    assert row(components("N",5,8,6,14,5),0,(9,5),19)[8:11] == [
        10201620,12363208,9212060]
    t = monotonic()
    for a in (12,24,48):
        if not trial("Z",a,1): return
    for a,b in [(1,64),(2,128),(6,24),(12,2),(12,12),(12,48),(20,20),(32,64),(32,256)]:
        if monotonic()-t>215: break
        if not trial("N",a,b): return
main()
```
