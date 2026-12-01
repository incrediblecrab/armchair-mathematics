```python
from pathlib import Path
import os, sys
print("cwd", os.getcwd(), "files", os.listdir(".")[:20])
p=Path("dual_search.py")
if p.is_file():
    exec(p.read_text())
else:
    import itertools, random, math
    import numpy as np
    from math import comb
    from functools import lru_cache
    def gauss(n,k,q):
        if q==1:return comb(n,k)
        return math.prod(q**(n-i)-1 for i in range(k))//math.prod(q**(k-i)-1 for i in range(k))
    def geom(r,q=1):
        return tuple(range(r+1)),[{j:gauss(i,j,q) for j in range(i+1)} for i in range(r+1)]
    def trunc(P,r):
        R,C=P
        ix=[i for i in range(len(R)) if R[i]<r]+[len(R)-1];d={i:k for k,i in enumerate(ix)}
        return tuple(min(r,R[i]) for i in ix),[{d[j]:v for j,v in C[i].items() if j in d} for i in ix]
    def prod(P,Q,cap=None):
        R,C=P;S,D=Q;r=min(cap or 1000,R[-1]+S[-1])
        ij=[(i,j) for i,a in enumerate(R) for j,b in enumerate(S) if a+b<r]+[(len(R)-1,len(S)-1)];d={v:k for k,v in enumerate(ij)}
        return tuple(min(r,R[i]+S[j]) for i,j in ij),[{d[a,b]:v*w for a,v in C[i].items() for b,w in D[j].items() if (a,b) in d} for i,j in ij]
    def H(P):
        R,C=P;hs=[]
        for i,r in enumerate(R):
            row={i:1}
            for j in sorted(C[i],reverse=True):
                for k,v in C[j].items():
                    if k!=j:row[k]=row.get(k,0)-row.get(j,0)*v
            h=[row.get(0,0)*(-1)**r]+[0]*max(0,r-1)
            for j,t in row.items():
                d=r-R[j]
                if d>=2:
                    for k,v in enumerate(hs[j]):
                        for b in range(1,d):h[k+b]+=(-1)**d*t*v
            hs.append(h)
        return hs[-1]
    def gamma(h):
        p=h[:];d=len(p)-1;g=[]
        for k in range(d//2+1):
            a=p[k];g.append(a)
            for i in range(d-2*k+1):p[k+i]-=a*comb(d-2*k,i)
        assert not any(p)
        return g
    def roots(g):
        if len(g)<2 or g[-1]==0:return np.array([])
        ls=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
        return np.roots([math.exp(math.log(a)-math.log(g[0])+i*ls) if a else 0 for i,a in reversed(list(enumerate(g)))])
    import inspect
    p.write_text("import math,itertools,random,numpy as np\nfrom math import comb\nfrom functools import lru_cache\n"+'\n'.join(inspect.getsource(f).strip() if False else __import__('textwrap').dedent(inspect.getsource(f)) for f in (gauss,geom,trunc,prod,H,gamma,roots)))
extra=r'''
@lru_cache(None)
def gaussian(n,k,q):
    if k<0 or k>n:return 0
    return gauss(n,k,q)
# matroid represented by all points of PG(r-1,q) outside a fixed projective flat of vector dimension s
def outside(r,s,q):
    types=[(0,0)]+[(d,e) for d in range(1,r+1) for e in range(max(0,d+s-r),min(d-1,s)+1)]
    return tuple(d for d,e in types),[{j:gaussian(e,f,q)*gaussian(d-e,a-f,q)*q**((e-f)*(a-f)) for j,(a,f) in enumerate(types) if f<=e and a-f<=d-e and a<=d} for d,e in types]
# matroid obtained by adding k free points (uniform Boolean or projective block before truncation)
'''
exec(extra)
if extra not in p.read_text():p.write_text(p.read_text()+extra)
for P in [trunc(geom(4),3),geom(6,5),outside(6,4,2),prod(trunc(geom(5),3),trunc(geom(6),3))]:
    g=gamma(H(P));print(g,roots(g))
best=(0,None)
for r in [5,6,7,8,9,10,12]:
    for q in [2,3,7,101,1009]:
        for s in range(r):
            g=gamma(H(outside(r,s,q)));z=roots(g)
            if np.max(abs(z.imag))>1.e-5: print("candidate",r,q,s,g);break
print("done")
```
