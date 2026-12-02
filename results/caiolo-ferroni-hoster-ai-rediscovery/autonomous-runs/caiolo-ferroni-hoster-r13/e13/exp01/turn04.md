```python
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial
from time import monotonic
import numpy as np

# Count orders of block maxima (reverse the element labels, so maxima
# replace minima). Mark descents by z, forbid consecutive descents,
# and require the last comparison to be an ascent.
start = monotonic()

def experiment(r):
    L = r-1
    k = L//2
    W = factorial(r+4).bit_length()+3
    mask = (1<<W)-1

    def unpack(x):
        return tuple((x>>(i*W)) & mask for i in range(k+1))

    @cache
    def mult(v,d):
        return tuple(comb(q+d-1,d-1) for q in range(v+1))

    def advance(A,B,d):
        # A_j,B_j count orders ending with maximum of the newest block
        # at position j, with last comparison ascent/descent respectively.
        # If the new block maximum is q+d, exactly q old elements precede it.
        sa, sab, total = 0,0,sum(A)
        aa,bb = [0]*d,[0]*d
        for a,b,h in zip(A,B,mult(len(A)-1,d)):
            sa += a
            sab += a+b
            aa.append(h*sab)
            bb.append((h*(total-sa))<<W)
        return aa,bb

    def tails(A,B):
        # For last block size t>=2 the exact unnormalized answer is
        # sum_q binom(t+q-1,q) C_q, where C_q=sum_{j<=q}(A_j+B_j).
        # binom(t+q-1,q)/(q+1) is nondecreasing in q, so this is a
        # nonnegative combination of T_l=sum_{q>=l}(q+1) C_q.
        c = list(accumulate(a+b for a,b in zip(A,B)))
        val = 0
        out = []
        for q in range(len(c)-1,-1,-1):
            val += (q+1)*c[q]
            out.append(val)
        return out

    def one(ds):
        A,B = [1],[0]
        for d in ds: A,B = advance(A,B,d)
        return tails(A,B)

    ones = [1]*L
    unit = unpack(one(ones)[0]//(L+1))
    # Propose common separators; floating point plays no role in certification.
    lo,hi = [float("inf")]*k,[0.0]*k
    sample = {(),(0,),(L-1,), (0,0,0),(L-1,)*3,(L//2,)*3,
              (0,L//2,L-1),(0,0,L-1),(0,L-1,L-1),
              (0,1,2),(L-3,L-2,L-1),(L//4,L//2,3*L//4)}
    for pos in sample:
        ds=ones.copy()
        for i in pos: ds[i]+=1
        T=one(ds)
        for h in (T[0],T[len(T)//4],T[len(T)//2],T[3*len(T)//4],T[-1]):
            g=unpack(h)
            roots=np.roots([float(v/g[-1]) for v in reversed(g)])
            if any(x.real>=0 or abs(x.imag)>1e-6*max(1e-10,abs(x.real)) for x in roots):
                print("inconclusive separator proposal",r,pos,flush=True)
                return False
            for j,x in enumerate(sorted(-x.real for x in roots)):
                lo[j]=min(lo[j],x)
                hi[j]=max(hi[j],x)
    sep=[]
    for j in range(k-1):
        a,b=hi[j],lo[j+1]
        if a>=b:
            print("no common sampled tail gap",r,j+1,a,b,flush=True)
            return False
        mid=(a*b)**0.5
        den=2**max(0,7-int(np.floor(np.log2(mid))))
        sep.append(Fraction(round(mid*den),den))
    tt=[tuple((-1)**(j+i)*s.numerator**i*s.denominator**(k-i)
              for i in range(k+1)) for j,s in enumerate(sep,1)]

    # A fast exact lower bound on dot products. Round both NONNEGATIVE
    # magnitudes down to 27-bit integers after power-of-two scaling.
    # Any ambiguous sign is recomputed with arbitrary-precision integers.
    @cache
    def constants(e):
        v=L+e
        # Delete all extra copies, retaining the block maxima: at most
        # v!/L! preimages per order of the L maxima.
        lim=[z*(factorial(v)//factorial(L))*comb(v+2,2) for z in unit]
        shift=[max(0,z.bit_length()-27) for z in lim]
        weights=[]
        for t in tt:
            true=[a<<p for a,p in zip(t,shift)]
            q=max(0,max(abs(x).bit_length() for x in true)-27)
            weights.append([(abs(x)>>q)*(1 if x>=0 else -1) for x in true])
        return tuple(shift),np.array(weights,dtype=np.int64).T.copy()

    stats=[0,0,0]
    def check(A,B,e):
        T=tails(A,B)
        shift,weights=constants(e)
        mant=np.array([[((x>>(i*W)) & mask)>>p for i,p in enumerate(shift)]
                       for x in T],dtype=np.int64)
        assert mant.max()<1<<27
        # |xy-floor(x)floor(y)| < 2^28+1 for x,y<2^27.
        # (k+1)*2^54 < 2^63 in these runs.
        scores=mant@weights
        near=np.argwhere(scores<=(k+1)*((1<<28)+1))
        for l,j in near:
            g=unpack(T[int(l)])
            exact=sum(x*y for x,y in zip(g,tt[int(j)]))
            if exact<=0:
                return int(l),int(j)+1,exact
        stats[0]+=1
        stats[1]+=len(T)
        stats[2]+=len(near)
        return None

    def visit(A,B,ds,e):
        if len(ds)==L:
            if stats[0]%256==0 and monotonic()-start>265:
                raise TimeoutError
            fail=check(A,B,e)
            if fail is not None:
                print("inconclusive auxiliary tail",r,ds,fail,
                      "separator",sep[fail[1]-1],flush=True)
                return False
            return True
        for d in range(1,5-e):
            a,b=advance(A,B,d)
            if not visit(a,b,ds+(d,),e+d-1): return False
        return True
    if not visit([1],[0],(),0): return False
    assert stats[0]==comb(r+2,3)
    print("CERTIFIED",r,"prefix profiles, tails, bigint fallback signs",stats,
          "negative separator magnitudes",",".join(map(str,sep)),
          "sec",round(monotonic()-start,1),flush=True)
    return True

try:
    for r in (5,6,21,*range(22,51)):
        if not experiment(r): break
except TimeoutError:
    print("time budget; only complete CERTIFIED ranks count",flush=True)
```
