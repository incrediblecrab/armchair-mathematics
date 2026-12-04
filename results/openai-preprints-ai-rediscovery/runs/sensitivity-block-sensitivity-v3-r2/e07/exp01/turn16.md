```python
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Replace the remaining SAT exclusions by a single reproducible family
# of integer certificates for seven disjoint pairs. Condition on all
# singleton labels before averaging. A pair with an accepting singleton
# is restricted to that singleton. Thus h singleton rows accept, all
# single bits in the other 7-h rows reject, and every full pair accepts.
rs = list(map(F, ("1/3","1/2","2/3","1","3/2","2","3")))
end = monotonic()+260

@lru_cache(maxsize=3)
def geometry(h,R):
    p=7-h
    gs=[(i,) for i in range(h)]+[(h+2*j,h+2*j+1) for j in range(p)]
    owner=[j for j,G in enumerate(gs) for _ in G]
    n=len(owner)
    lim=(1<<n)-1
    even=sum(1<<(2*j) for j in range(p))
    def orbit(x):
        y=x>>h
        b=(y & (y>>1) & even).bit_count()
        return ((x & ((1<<h)-1)).bit_count(), y.bit_count()-2*b,b)
    def make(x):
        types=tuple((len(gs[j]),sum(x>>i&1 for i in gs[j])) for j in range(7))
        ds=[(*types[j],x>>i&1) for i,j in enumerate(owner)]
        def shape(D):
            return (tuple(sorted(ds[i] for i in D)), len(D)==2 and owner[D[0]]==owner[D[1]])
        return shape,types
    stars={}; faces=[]
    for i in range(h+1):
        for a in range(p+1):
            for b in range(p-a+1):
                w=(i,a,b); wt=i+a+2*b
                if wt>R: continue
                x=(1<<i)-1 | sum(1<<(h+2*j) for j in range(a)) | sum(
                    3<<(h+2*j) for j in range(a,a+b))
                assert orbit(x)==w
                shape,types=make(x)
                av=[u for u in range(n) if wt<R or x>>u&1]
                Ds=[D for d in range(3) for D in combinations(av,d)]
                shapes=Counter(map(shape,Ds))
                # Generate orbit representatives directly as multisets of
                # (selected crossings on present, absent bits) per row type.
                cl=[]
                def visit(j,prev,M):
                    if j==7:
                        up=(M&~x).bit_count(); dn=(M&x).bit_count()
                        if up+dn>9: return
                        mom=Counter(shape(D) for D in Ds if all(M>>v&1 for v in D))
                        cl.append((up,dn,mom))
                        return
                    G=gs[j]
                    on=[v for v in G if x>>v&1]
                    off=[v for v in G if not (x>>v&1) and wt<R]
                    for s in range(len(on)+1):
                        for t in range(len(off)+1):
                            if j and types[j]==types[j-1] and (s,t)<prev: continue
                            visit(j+1,(s,t),M | sum(1<<v for v in on[:s]+off[:t]))
                visit(0,(0,0),0)
                stars[w]=(shapes,cl)
                if wt+2>R: continue
                seen=set()
                for u,v in combinations([j for j in range(n) if not x>>j&1],2):
                    sh=shape((u,v))
                    if sh in seen:continue
                    seen.add(sh)
                    corners=[]
                    for z in (x,x^(1<<u),x^(1<<v),x^(1<<u)^(1<<v)):
                        f=make(z)[0]
                        corners.append((orbit(z),tuple(f(D) for D in ((),(u,),(v,),(u,v)))))
                    faces.append(corners)
    return stars,faces

def solve(h,R,lo,hi):
    stars,faces=geometry(h,R)
    rr=[];cc=[];dd=[];bb=[];cost=[]
    def var(c=0):
        cost.append(c);return len(cost)-1
    def eq(row,b=0):
        i=len(bb);bb.append(b)
        for j,c in row:
            if c:rr.append(i);cc.append(j);dd.append(c)
    V={}
    for w,(sh,cl) in stars.items():
        bad=w in ((0,0,0),(0,1,0))
        good=w in ((1,0,0),(0,0,1))
        norm=[]
        for lab in (0,1):
            rows={}
            for key,count in sh.items():
                j=var();V[w,lab,key]=j
                rows[key]=[(j,-count)]
            r=hi if lab else lo
            for up,dn,mom in cl:
                if lab and bad: continue
                if r.denominator*up+r.numerator*dn>3*(r.numerator if lab else r.denominator):
                    continue
                j=var(int(good and not lab))
                norm.append((j,1))
                for key,m in mom.items(): rows[key].append((j,m))
            for row in rows.values():eq(row)
        eq(norm,1)
    for corners in faces:
        Q=[var() for _ in range(16)]
        eq([(j,1) for j in Q],1)
        for a,(w,keys) in enumerate(corners):
            for lab in (0,1):
                for D,key in enumerate(keys):
                    if not D and not lab:continue
                    row=[(V[w,lab,key],-1)]
                    for z,j in enumerate(Q):
                        if (z>>a&1)!=lab:continue
                        if any((D&b) and (z>>(a^b)&1)==lab for b in (1,2)):continue
                        row.append((j,1))
                    eq(row)
    A=coo_matrix((np.array(dd,dtype=np.int64),(rr,cc)),shape=(len(bb),len(cost))).tocsr()
    b=np.array(bb,dtype=np.int64); c=np.array(cost,dtype=np.int64)
    t=end-monotonic()
    if t<1:return "limit"
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method="highs",options={"time_limit":min(12.,t)})
    if not sol.success:return "limit"
    if sol.fun<1e-8:return "zero"
    for den in (1000,10000,10**6,10**8):
        y=np.rint(den*sol.eqlin.marginals).astype(np.int64)
        assert int(abs(y).max())*int(abs(A).sum(axis=0).max())+den < 2**62
        reduced=den*c-A.T@y
        lb=sum(int(yi)*int(bi) for yi,bi in zip(y,b))+sum(int(v) for v in reduced if v<0)
        if lb>0:return ("cert",str(F(lb,den)),int(np.count_nonzero(y)))
    return "rounding"

cert={h:[] for h in range(4)}
def covered(h,i,j):return any(a<=i and j<=b for a,b in cert[h])
for width,radii in [(0,(4,5,6,7,8,10,14)),(6,(6,8)),(3,(5,6,8)),(2,(5,6,8)),(1,(5,6,8))]:
    for R in radii:
        for h in range(4):
            todo=[i for i in range(7-width) if not covered(h,i,i+width)]
            if not todo:continue
            row=[]
            for i in todo:
                if monotonic()>end:break
                j=i+width
                ans=solve(h,R,rs[i],rs[j])
                if isinstance(ans,tuple):
                    cert[h].append((i,j))
                    row.append((str(rs[i]),str(rs[j]),*ans[1:]))
                else:row.append((str(rs[i]),ans))
            if row:print("h",h,"R",R,"width",width,row,flush=True)
        if monotonic()>end or all(covered(h,i,i+width) for h in range(4)
                                 for i in range(7-width)):break
    if monotonic()>end:break
print("unresolved single menus:",[(h,str(rs[i])) for h in range(4) for i in range(7)
                                  if not covered(h,i,i)],flush=True)
```
