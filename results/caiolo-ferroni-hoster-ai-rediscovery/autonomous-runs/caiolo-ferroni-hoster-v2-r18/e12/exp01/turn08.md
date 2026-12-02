```python
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, factorial
from fractions import Fraction as F

# Remove s_i hyperplanes from each of m nonempty independent coordinate
# pencils of PG(5,q). Work on the whole simplex sum(s_i) <= q-1.
def mul(a,b):
    v=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        if c:
            for j,d in enumerate(b): v[i+j]+=c*d
    return v

def add(a,b,c):
    for i,v in enumerate(b): a[i]+=c*v

@lru_cache(None)
def gauss(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

T=[[(-1)**p]*(p+1) for p in range(7)]
def pencil(q,sizes):
    w=[1]
    for s in sizes: w=mul(w,[1,-s,s-1])
    n=[1]+[sum(c*gauss(6-i,k,q) for i,c in enumerate(w)) for k in range(1,7)]
    up=[[0 if j<=i else n[j] if i==0 else gauss(6-i,j-i,q)
         for j in range(7)] for i in range(7)]
    J=[]
    for j in range(7):
        a=[int(j==0)]+[0]*j
        for i in range(j): add(a,mul(J[i],T[j-i]),-up[i][j])
        J.append(a)
    H=[None]*7; G=[None]*7
    for i in reversed(range(7)):
        k=6-i
        h=[0]*k+[(-1)**k]
        for j in range(i+1,7): add(h,mul(T[j-i],H[j]),-up[i][j])
        H[i]=h
        b=h.copy()
        for j in range(i+1,7): add(b,H[j],(-1)**(j-i)*up[i][j])
        a=mul(J[i],b); g=[]
        for j in range(4):
            g.append(a[j])
            for l in range(7-2*j): a[j+l]-=g[-1]*comb(6-2*j,l)
        assert not any(a)
        G[i]=g
    return [[sum(comb(i,k)*q**(i-k)*G[i][h] for i in range(k,7))
             for h in range(4)] for k in range(7)]

def elementary(a):
    w=[1]
    for x in a: w=mul(w,[1,x])
    return w

@lru_cache(None)
def rows(q):
    out=[]
    for m in range(min(3,q-1)+1):
        # Gamma is symmetric multi-affine in the m positive pencil sizes:
        # only the first rank of a base flag involves n_i. Recover its
        # coefficients on e_j(s_1-1,...,s_m-1) by Boolean differences.
        c=[]
        for i in range(m+1):
            v=pencil(q,[2]*i+[1]*(m-i))
            for j,z in enumerate(c):
                for a,b in zip(v,z): add(a,b,-comb(i,j))
            c.append(v)
        # Homogeneous Bernstein certificate on the simplex:
        # s_i-1 = (q-m-1)*lambda_i, lambda_0+...+lambda_m = 1.
        # Degree m control value for prod_{i in S} lambda_i is
        # prod_{i in S}alpha_i / (m)_{|S|} at multi-index alpha.
        for alpha in combinations_with_replacement(range(m+1),m):
            if sum(alpha)>m: continue
            e=elementary(alpha)
            weights=[v*factorial(m-i)*(q-m-1)**i for i,v in enumerate(e)]
            for k in range(7):
                out.append(((m,alpha,k),
                            tuple(sum(w*z[k][h] for w,z in zip(weights,c))
                                  for h in range(4))))
    return out

def ev(g,n,d):
    return ((g[3]*n+g[2]*d)*n+g[1]*d*d)*n+g[0]*d**3

def signed(q,r1,r2):
    out=[]
    for (m,a,k),g in rows(q):
        out.extend([g[0],-ev(g,-q*r1.numerator,r1.denominator),
                    ev(g,-q*r2.numerator,r2.denominator),g[3]])
    return out

def gridcuts(q):
    R=rows(q); cuts=[]
    for sign in (-1,1):
        for e in range(-10,6):
            for i in range(32,64):
                t=F(i,32)*F(2)**e
                if cuts and t<=cuts[-1]: continue
                good=True
                for (_,_,k),g in R:
                    v=sign*ev(g,-q*t.numerator,t.denominator)
                    if v<0 or (k in (0,6) and v==0):
                        good=False; break
                if good: break
            else: continue
            break
        else: return cuts
        cuts.append(t)
    return cuts

def firstdiff(v):
    ds=[]
    while v:
        ds.append(v[0])
        v=[b-a for a,b in zip(v,v[1:])]
    return ds

def halfline(L,r1,r2):
    tab=[signed(q,r1,r2) for q in range(L,L+30)]
    bad=0; positive=0; mindegree=0
    for i,col in enumerate(zip(*tab)):
        ds=firstdiff(col)
        # A base flag has q-degree <=15 for fixed s. The substitution
        # s_i=1+(q-m-1)*lambda_i costs <=3 degrees; Q=q+v costs <=6;
        # evaluating the gamma cubic at a multiple of q costs <=3.
        assert not any(ds[28:])
        mindegree=max(mindegree,max((j for j,c in enumerate(ds) if c),default=0))
        k=rows(L)[i//4][0][2]
        bad+=int(min(ds)<0 or (k in (0,6) and ds[0]<=0))
        positive+=sum(c>0 for c in ds)
    return bad,positive,mindegree

r1,r2=F(1,3),F(1)
for q in (2,3,4,7,11,19,37,97,257,1009):
    print("q",q,"simplex-wide scaled cuts (t=-q*u)",list(map(str,gridcuts(q))),
          "preset minimum signed coefficient",min(signed(q,r1,r2)),flush=True)
for L in (4,8,16,32,64,128,256):
    cert=halfline(L,r1,r2)
    print("q >=",L,"cuts",r1,r2,"(bad coordinates,#positive differences,max degree)",cert,flush=True)
    if not cert[0]: break
else:
    L=256
    C=gridcuts(L)
    if len(C)==2: print("adaptive halfline",L,C,halfline(L,*C),flush=True)

if not cert[0]:
    missing=[]
    for q in range(2,L):
        C=gridcuts(q)
        R=rows(q)
        if len(C)!=2 or not all(g[0]>=0 and g[3]>=0 and
                                (k not in (0,6) or min(g[0],g[3])>0)
                                for (_,_,k),g in R):
            missing.append(q)
    print("whole size simplex, all integer q below threshold checked;",
          "uncertified",missing,flush=True)
```
