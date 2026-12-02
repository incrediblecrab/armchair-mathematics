```python
from functools import cache
from itertools import accumulate, combinations_with_replacement
from math import comb, exp, factorial, floor, log, log2
from fractions import Fraction
from time import monotonic
import os
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
import numpy as np

start = monotonic()

def run(r):
    L = r-1
    k = L//2
    # Block-internal orders are suppressed; prefix counts are <= (L+3)!.
    # The largest Vandermonde weight multiplier sum is <= 2^(L+5).
    W = factorial(L+3).bit_length()+L+7
    mask = (1<<W)-1

    @cache
    def insertion(v,d):
        return tuple(comb(q+d-1,d-1) for q in range(v+1))

    def step(A,B,d):
        a,b = [0]*d,[0]*d
        sa = sab = 0
        total = sum(A)
        for x,y,h in zip(A,B,insertion(len(A)-1,d)):
            sa += x
            sab += x+y
            a.append(h*sab)
            b.append((h*(total-sa))<<W)
        return a,b

    @cache
    def choose(v,j):
        return tuple(comb(q+1,j+1) for q in range(j,v+1))

    def weights(A,B,indices):
        # t=2+u is the final block size. The exact final numerator is
        # sum_q C_q binom(t+q-1,q) = sum_j binom(u,j) Y_j.
        # Unlike the previous tail cone, this keeps all binomial smoothing.
        C = list(accumulate(a+b for a,b in zip(A,B)))
        v = len(C)-1
        for j in indices:
            Y = sum(a*b for a,b in zip(C[j:],choose(v,j)))
            g = tuple((Y>>(i*W)) & mask for i in range(k+1))
            assert Y>>(W*(k+1))==0 and g[0]>0 and g[-1]>0
            yield g

    def approximate_gaps():
        hi,lo = [0.0]*k,[float("inf")]*k
        grid = sorted(set([0,L-1]+[round((L-1)*i/6) for i in range(7)]))
        for e in range(4):
            for pos in combinations_with_replacement(grid,e):
                ds = [1]*L
                for i in pos: ds[i]+=1
                A,B = [1],[0]
                for d in ds: A,B=step(A,B,d)
                v = len(A)-1
                for g in weights(A,B,sorted({0,1,v//4,v//2,3*v//4,v-1,v})):
                    roots=np.roots([float(x/g[-1]) for x in reversed(g)])
                    if any(x.real>=0 or abs(x.imag)>1e-6*abs(x.real) for x in roots):
                        return None
                    for j,x in enumerate(sorted(-x.real for x in roots)):
                        hi[j]=max(hi[j],x)
                        lo[j]=min(lo[j],x)
        return list(zip(hi[:-1],lo[1:]))

    gaps=approximate_gaps()
    if gaps is None or any(a>=b for a,b in gaps):
        print("sampled separator proposal inconclusive",r,gaps,flush=True)
        return False

    candidates=[]
    positions=[]
    for j,(a,b) in enumerate(gaps,1):
        ss=[]
        for i in (8,6,10,4,12,2,14,7,9,5,11,3,13,1,15):
            mid=exp((log(a)*(16-i)+log(b)*i)/16)
            den=1<<max(0,12-floor(log2(mid)))
            s=Fraction(round(mid*den),den)
            if a<float(s)<b and s not in ss: ss.append(s)
        ids=[]
        for s in ss:
            ids.append(len(candidates))
            candidates.append((s,tuple((-1)**(j+i)*s.numerator**i*s.denominator**(k-i)
                                        for i in range(k+1))))
        if not ids: return False
        positions.append(ids)

    # Keep several candidate separators per gap rather than abandoning a
    # rank when one midpoint fails. Only exact integer checks eliminate or
    # certify a candidate. The int64 screen has a rigorous error bound.
    alive=set(range(len(candidates)))
    batch=[]
    counts=[0,0,0]
    err=(k+1)*((1<<28)+1)
    def check_batch():
        if not batch: return True
        if monotonic()-start>266: raise TimeoutError
        ids=sorted(alive)
        normalized=[tuple(x>>s for x in g) for g,s in batch]
        shift=[max(0,max(col).bit_length()-27) for col in zip(*normalized)]
        m=np.array([[x>>p for x,p in zip(g,shift)] for g in normalized],dtype=np.int64)
        w=[]
        for ix in ids:
            t=[a<<p for a,p in zip(candidates[ix][1],shift)]
            q=max(0,max(abs(x).bit_length() for x in t)-27)
            w.append([(abs(x)>>q)*(1 if x>=0 else -1) for x in t])
        scores=m@np.array(w,dtype=np.int64).T.copy()
        # True scaled factors have magnitude <2^27; replacing them by
        # their 27-bit floors changes the signed dot product by <err.
        assert (k+1)*(1<<54)<1<<63
        mins=scores.min(axis=0)
        for h in np.flatnonzero(mins<=err):
            ix=ids[h]
            if mins[h]<-err:
                alive.remove(ix)
                continue
            t=candidates[ix][1]
            for i in np.flatnonzero(scores[:,h]<=err):
                counts[2]+=1
                if sum(x*y for x,y in zip(batch[i][0],t))<=0:
                    alive.remove(ix)
                    break
        counts[1]+=len(batch)
        batch.clear()
        return all(any(ix in alive for ix in group) for group in positions)

    def visit(A,B,i,e):
        if i==L:
            counts[0]+=1
            v=len(A)-1
            for j,g in enumerate(weights(A,B,range(v+1))):
                # Divide out a rough row scale before the fixed-point
                # filter; all original g are retained for exact fallback.
                batch.append((g,comb(v+2,j+2).bit_length()-1))
            return len(batch)<768 or check_batch()
        for d in range(1,5-e):
            a,b=step(A,B,d)
            if not visit(a,b,i+1,e+d-1): return False
        return True

    if not visit([1],[0],0,0) or not check_batch():
        print("grid exhausted (NOT a counterexample)",r,"profiles inspected",counts[0],
              "gaps",[j for j,group in enumerate(positions,1) if not alive.intersection(group)],
              flush=True)
        return False
    assert counts[0]==comb(r+2,3)
    seps=[str(candidates[next(ix for ix in group if ix in alive)][0]) for group in positions]
    print("CERTIFIED",r,"prefix profiles, binomial weights, bigint fallback signs",counts,
          "negative separator magnitudes",",".join(seps),"elapsed",round(monotonic()-start,1),
          flush=True)
    return True

try:
    for r in range(22,51):
        if not run(r): break
except TimeoutError:
    print("time budget; only complete CERTIFIED ranks count",flush=True)
```
