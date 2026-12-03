```python
from collections import defaultdict
from functools import lru_cache
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

a,b,c,d,h,e,f = X = sp.symbols("a b c d h e f")
T = dict(zip([(0,2),(2,5),(5,7),(0,7),(0,5),(2,4),(7,9)], X))
K = a*c+b*d
F = (h+b)*(h+d)+a*c
U = e*(h+b)+a*(1+b)
V = (1+b)*(b*h+K)+c*e*h
def prime(z):
    return z.xreplace({a:c,c:a,b:d,d:b,e:f,f:e})

@lru_cache(None)
def p(i,j):
    if i>j:
        return p(j,i)
    if j-i in (1,9):
        return sp.Integer(1)
    if (i,j) in T:
        return T[i,j]
    for (u,v),x in T.items():
        if i<u<j<v or u<i<v<j:
            return sp.cancel((p(i,u)*p(j,v)+p(i,v)*p(j,u))/x)
    raise AssertionError((i,j))

arcs = [(1,6),(1,3),(3,6),(6,8),(1,8)]
rot = {tuple(sorted(((i+1)%10,(j+1)%10))) for i,j in T}
assert set(arcs) <= rot
for ij,z in zip(arcs,[F/(a*c*h),U/(a*b*e),V/(b*c*e*h),
                      prime(U/(a*b*e)),prime(V/(b*c*e*h))]):
    assert sp.cancel(p(*ij)-z)==0, ij

W = sp.Poly(U*V*prime(U)*prime(V),*X)
groups = defaultdict(list)
for (A,B,C,D,H,E,J),v in W.terms():
    t=A+B+C+D+H+E+J-6
    assert 0<=t<=4 and A-C+E-J==0
    groups[E,J].append((A,B,D,t,int(v)))
print("Ptolemy identities verified. W terms:",len(W.terms()),
      "groups:",{g:len(v) for g,v in sorted(groups.items())},flush=True)

def audit(N):
    R=N+12
    mats=[]
    for k in range(N+1):
        row=np.array([comb(N-k,i) for i in range(N-k+1)],dtype=object)
        mats.append(comb(N,k)*np.outer(row,row))
    counts=[0,0,0,0]   # nonempty lines, internal gaps, non-LC, non-unimodal
    worst=[None,None]
    samples={}
    for (E,J),terms in groups.items():
        for A in range(min(v[0] for v in terms),N+max(v[0] for v in terms)+1):
            C=A+E-J
            for z,axis in enumerate(("h","b")):  # d follows by the half-turn
                P=np.zeros((5,R,R),dtype=object)
                for u,v,w,t,mult in terms:
                    k=A-u
                    if 0<=k<=N:
                        n=N-k+1
                        s=v+(4-t if axis=="b" else 0)
                        P[t,s:s+n,w:w+n]+=mult*mats[k]
                pos=P>0
                counts[0]+=int(np.any(pos,axis=0).sum())
                gap=np.any(np.logical_or.accumulate(pos,axis=0) &
                           np.logical_or.accumulate(pos[::-1],axis=0)[::-1] & ~pos,axis=0)
                dec=P[1:]<P[:-1]
                uni=np.any(np.logical_or.accumulate(dec,axis=0) & (P[1:]>P[:-1]),axis=0)
                lr=P[:-2]*P[2:]
                sq=P[1:-1]*P[1:-1]
                lc=np.any(sq<lr,axis=0)
                def witness(s,r):
                    B=int(s)-(4 if axis=="b" else 0)
                    D=int(r)
                    H=2*N+6-A-B-C-D-E-J
                    alpha=(A-N-2,B-2,C-N-2,D-2,H-N-2,E-2,J-2)
                    return (N,axis,alpha,tuple(map(int,P[:,s,r])))
                for i,(tag,mask) in enumerate((("gap",gap),("LC",lc),("unimodal",uni)),1):
                    counts[i]+=int(mask.sum())
                    if tag not in samples and mask.any():
                        s,r=np.argwhere(mask)[0]
                        samples[tag]=witness(s,r)
                for t in range(3):
                    ss,rr=np.nonzero(lr[t]>0)
                    for s,r,num,den in zip(ss,rr,sq[t,ss,rr],lr[t,ss,rr]):
                        best=worst[z]
                        if best is None or num*best[1]<den*best[0]:
                            worst[z]=(num,den,t+1,witness(s,r))
    return counts,[(str(Fraction(v[0],v[1])),v[2],v[3]) if v else None for v in worst],samples

for N in [*range(13),16,24,36]:
    counts,worst,samples=audit(N)
    print("N",N,"counts(h,b)",counts,"min ratios(h,b)",[v[0] if v else None for v in worst],
          "failures",samples,flush=True)
    if N in (0,12,24,36) or samples:
        print("extremizers: (ratio, middle offset, (N,axis,Laurent exponent at offset 0,five coefficients))",
              worst,flush=True)
    if "LC" in samples and "unimodal" in samples:
        break
```
