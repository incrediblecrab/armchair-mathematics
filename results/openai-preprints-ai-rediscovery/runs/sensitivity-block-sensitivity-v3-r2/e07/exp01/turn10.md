```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# One common subinstance for all eleven profiles: seven disjoint forced
# pairs, with NO conditions on any singleton. Seek exact square/star
# certificates, also for intervals of ratios rather than just points.
rs = list(map(Fraction,("1/3","1/2","2/3","1","3/2","2","3")))
end = monotonic()+260
m=7
n=2*m

def orbit(x):
    full=(x & (x>>1) & 0x5555).bit_count()
    return (x.bit_count()-2*full,full)

def rep(w):
    a,b=w
    return sum(1<<(2*i) for i in range(a)) + sum(3<<(2*i) for i in range(a,a+b))

def dtype(x,i):
    return (((x>>(2*(i//2)))&3).bit_count(),(x>>i)&1)

def shape(x,D):
    return (tuple(sorted(dtype(x,i) for i in D)),
            len(D)==2 and D[0]//2==D[1]//2)

@lru_cache(maxsize=4)
def skeleton(R):
    weights=[(a,b) for a in range(m+1) for b in range(m+1-a) if a+2*b<=R]
    stars={}
    faces=[]
    for w in weights:
        x=rep(w)
        avail=[i for i in range(n) if x.bit_count()<R or x>>i&1]
        shapes=Counter(shape(x,D) for k in range(3) for D in combinations(avail,k))
        # One representative crossing mask per stabilizer orbit. Store the
        # actual probability of the entire orbit as a variable. No integer
        # approximation: denominators in feature rows are cleared exactly.
        cl={}
        for mask in range(1<<len(avail)):
            z=sum(1<<i for j,i in enumerate(avail) if mask>>j&1)
            up=(z&~x).bit_count()
            dn=(z&x).bit_count()
            if up+dn>9: continue
            key=tuple(sorted((((x>>(2*j))&3).bit_count(),
                              ((x&z)>>(2*j)&3).bit_count(),
                              ((~x&z)>>(2*j)&3).bit_count()) for j in range(m)))
            if key not in cl:
                ds=[i for i in avail if z>>i&1]
                moment=Counter(shape(x,D) for k in range(3) for D in combinations(ds,k))
                cl[key]=(up,dn,moment)
        stars[w]=(shapes,list(cl.values()))
        if x.bit_count()+2<=R:
            seen=set()
            for i,j in combinations([i for i in range(n) if not (x>>i&1)],2):
                k=shape(x,(i,j))
                if k not in seen:
                    seen.add(k)
                    faces.append((x,i,j))
    return stars,faces

def solve(R,low,high):
    stars,faces=skeleton(R)
    c=[]; bb=[]; rr=[]; cc=[]; vv=[]
    def var(cost=0):
        c.append(cost); return len(c)-1
    def eq(row,b=0):
        u=len(bb); bb.append(b)
        for j,k in row:
            if k: rr.append(u);cc.append(j);vv.append(k)
    F={}
    for w,(sh,cl) in stars.items():
        norm=[]
        for lab in (0,1):
            rows={}
            for t,count in sh.items():
                col=var();F[w,lab,t]=col
                rows[t]=[(col,-count)]
            r=high if lab else low
            p,q=r.numerator,r.denominator
            for up,dn,mom in cl:
                if lab and w==(0,0): continue
                if q*up+p*dn>3*(p if lab else q): continue
                j=var(int(w==(0,1) and not lab))
                norm.append((j,1))
                for t,k in mom.items(): rows[t].append((j,k))
            for row in rows.values(): eq(row)
        eq(norm,1)
    for x,i,j in faces:
        zs=[var() for _ in range(16)]
        eq([(u,1) for u in zs],1)
        for v,y in enumerate((x,x^(1<<i),x^(1<<j),x^(1<<i)^(1<<j))):
            for lab in (0,1):
                for D in ((),(i,),(j,),(i,j)):
                    if not D and not lab: continue
                    f=F[orbit(y),lab,shape(y,D)]
                    row=[(f,-1)]
                    for z,u in enumerate(zs):
                        if (z>>v&1)==lab and all(
                            (z>>(v^(1 if d==i else 2))&1)!=lab for d in D):
                            row.append((u,1))
                    eq(row)
    A=coo_matrix((np.array(vv,dtype=np.int64),(rr,cc)),
                 shape=(len(bb),len(c))).tocsr()
    b=np.array(bb,dtype=np.int64);c=np.array(c,dtype=np.int64)
    remain=end-monotonic()
    if remain<1: return None
    sol=linprog(c,A_eq=A,b_eq=b,bounds=(0,1),method="highs",
                options={"time_limit":min(12.,remain)})
    if not sol.success: return ("limit",sol.status,A.shape)
    if sol.fun<1e-8: return ("zero",A.shape)
    for den in (10**4,10**6,10**8):
        y=np.rint(den*sol.eqlin.marginals).astype(np.int64)
        assert int(abs(y).max())*int(abs(A).sum(axis=0).max())+den<2**62
        reduced=den*c-A.T@y
        lb=sum(int(yi)*int(bi) for yi,bi in zip(y,b))+sum(int(v) for v in reduced if v<0)
        if lb>0:
            return ("CERT",str(Fraction(lb,den)),int(np.count_nonzero(y)),A.shape)
    return ("rounding",sol.fun)

# Every menu from low to high satisfies these relaxed row budgets:
# use low at rejecting centers and high at accepting centers.
cert=[]
def covered(i,j):
    return any(a<=i and j<=b for a,b in cert)
for width,radii in [(0,(4,5,6,7,8,10,14)),(1,(5,6,8)),(2,(6,8)),(3,(6,8))]:
    for R in radii:
        for i in range(7-width):
            j=i+width
            if covered(i,j) or monotonic()>end: continue
            ans=solve(R,rs[i],rs[j])
            print("seven raw pairs",str(rs[i]),str(rs[j]),"radius",R,ans,flush=True)
            if ans and ans[0]=="CERT": cert.append((i,j))
        if monotonic()>end or all(covered(i,i+width) for i in range(7-width)): break
    if monotonic()>end: break
print("maximal certified intervals:",
      [(str(rs[i]),str(rs[j])) for i,j in cert
       if not any((a,b)!=(i,j) and a<=i and j<=b for a,b in cert)],flush=True)
```
