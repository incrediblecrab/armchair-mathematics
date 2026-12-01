```python
# A useful deduction before the next search: for any rank-r matroid (r>=2),
# gamma(H*) = sum_hyperplanes gamma(F*_H) - gamma(F*_{trunc M}).
# Indeed every descent set in the H* formula contains r-1; inclusion-
# exclusion at that position gives precisely this difference. For paving
# matroids all these rank-(r-1) minors/truncations are uniform, so Prop 6.10
# puts them in a common interlacing basis. The coefficient difference is
# nonnegative: fix k+1 points, and the hyperplanes containing them already
# account for all (r-1)-subsets containing those points exactly once.
# Thus ordinary paving and sparse paving are excluded in EVERY rank.
#
# Try instead Crapo-Schmitt free products M square N. Their rank on A,B is
# min(r_M(A)+|B|,r(M)+r_N(B)). Flats below the upper copy of L(N)
# have Boolean behavior only in the B-coordinate, unlike a direct sum.
import math,random,time
from functools import lru_cache
import numpy as np
import sympy as sp
C=math.comb
@lru_cache(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
def geo(r,q):
    return [(i,(q**i-1)//(q-1) if q>1 else i,{j:Q(i,j,q) for j in range(i+1)}) for i in range(r+1)]
def unif(r,n):
    return [(i,i if i<r else n,{j:C(i if i<r else n,j) if j<i else 1 for j in range(i+1)}) for i in range(r+1)]
def trunc(P,r):
    ids=[i for i,(j,n,z) in enumerate(P) if j<r or i==len(P)-1]; ix={j:i for i,j in enumerate(ids)}
    return [(min(r,P[i][0]),P[i][1],{ix[j]:v for j,v in P[i][2].items() if j in ix}) for i in ids]
def free(P,D,cap):
    r=P[-1][0]; s=D[-1][0];cap=min(cap,r+s); sz=[]
    for b,(a,n,z) in enumerate(D):
        sz.append([C(n,j)-sum(v*sz[t][j] for t,v in z.items() if t!=b) for j in range(cap)])
    @lru_cache(None)
    def cnt(b,j,corank):
        return sum(v*sz[t][j] for t,v in D[b][2].items() if j-D[t][0]<corank)
    L=[(a,j) for a,(i,n,z) in enumerate(P[:-1]) for j in range(cap-i)
       if cnt(len(D)-1,j,r-i)]
    ix={t:k for k,t in enumerate(L)}
    upper=[b for b,(i,n,z) in enumerate(D) if r+i<cap or b==len(D)-1]
    ux={b:len(L)+j for j,b in enumerate(upper)}
    out=[]
    for a,j in L:
        i,n,z=P[a]
        out.append((i+j,n+j,{ix[t,k]:v*C(j,k) for t,v in z.items() for k in range(j+1)}))
    for b in upper:
        i,n,z=D[b]
        row={ix[a,j]:P[-1][2][a]*cnt(b,j,r-P[a][0]) for a,j in L}
        row.update({ux[t]:v for t,v in z.items() if t in ux})
        out.append((min(cap,r+i),P[-1][1]+n,{t:v for t,v in row.items() if v}))
    return out
def chow(P):
    U=[];H=[]
    for b,(r,n,z) in enumerate(P):
        mu={}
        for t,v in z.items():
            if t!=b:
                for s,c in U[t].items():mu[s]=mu.get(s,0)-v*c
        mu[b]=1;U.append(mu)
        h=[0]*max(1,r);h[0]=abs(mu.get(0,0))
        for s,c in mu.items():
            d=r-P[s][0]
            if d<2 or not c:continue
            for j,u in enumerate(H[s]):
                t=abs(c)*u
                for l in range(1,d):h[j+l]+=t
        H.append(h)
    h=H[-1];assert h==h[::-1]
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*C(d-2*j,i-j) for j,c in enumerate(g)))
    return h,g
rng=random.Random(23672)
def factor(r):
    if rng.randrange(3):
        q=rng.choice([2,4,8,64,256,2**16]);return geo(r,q),("PG",r,q)
    n=rng.choice([r+2,3*r,101*r]);return unif(r,n),("U",r,n)
def test(P,tag):
    h,g=chow(P)
    d=len(g)-1;a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    rt=np.roots([math.exp(y-max(u)) for y in u[::-1]])
    if max(abs(x.imag)/abs(x) for x in rt)>1.e-7:
        x=sp.Symbol("x");f=sp.Poly.from_list(g[::-1],x)
        cert=[(p.degree(),p.count_roots(-sp.oo,0),e) for p,e in f.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("EXACT HIT",tag,h,g,cert,flush=True);raise SystemExit
        return 0
    u=sorted(math.log(abs(x)) for x in rt)
    return min(y-x for x,y in zip(u,u[1:]))
assert chow(free(geo(3,1),geo(3,1),5))==chow(unif(5,6))
start=time.monotonic();best={}; checked=0
for it in range(12000):
    a=rng.randrange(2,10); b=rng.randrange(2,11)
    A,t=factor(a);B,u=factor(b); cap=rng.randint(5,max(5,a+b))
    P=free(A,B,cap);tag=[t,u,cap]
    if rng.randrange(3)==0 and len(P)<80:
        c=rng.randrange(2,7);B,v=factor(c);cap=rng.randint(5,max(5,P[-1][0]+c))
        sw=rng.randrange(2);P=free(B,P,cap) if sw else free(P,B,cap);tag.extend([v,sw,cap])
    if P[-1][0]<5:continue
    s=test(P,tag); checked+=1;r=P[-1][0]
    if r not in best or s<best[r][0]:best[r]=(s,tag)
    if time.monotonic()-start>160:break
print("free products:",checked)
for r in sorted(best):print(r,best[r])
```
