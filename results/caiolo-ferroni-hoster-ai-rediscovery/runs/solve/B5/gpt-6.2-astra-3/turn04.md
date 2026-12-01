```python
# Elongation is dual to truncation of the dual matroid:
# rk_new(S) = min(|S|, rk_old(S)+k). Low-nullity subsets become
# Boolean flats; higher-nullity flats are precisely surviving old flats.
import math,random,time,itertools
from functools import lru_cache
import numpy as np
import sympy as sp

C=math.comb
@lru_cache(None)
def Q(n,k,q):
    return 1 if k==0 or k==n else Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Types of flats; each row counts subflats of each type in a fixed flat.
def pg(r,q):
    return [(i,{j:Q(i,j,q) for j in range(i+1)}) for i in range(r+1)]
def trunc(P,r):
    ids=[i for i,(a,z) in enumerate(P) if a<r or i==len(P)-1]
    return restrict(P,ids,r)
def restrict(P,ids,r):
    mp={v:k for k,v in enumerate(ids)}
    return [(min(r,P[v][0]),{mp[j]:n for j,n in P[v][1].items() if j in mp}) for v in ids]
def uniform(r,n):
    return [(i,{j:C(i if i<r else n,j) if j<i else 1 for j in range(i+1)}) for i in range(r+1)]
def product(P,B,cap):
    ix=[(i,j) for i,(a,z) in enumerate(P) for j,(b,w) in enumerate(B)
        if a+b<cap or (i,j)==(len(P)-1,len(B)-1)]
    mp={v:k for k,v in enumerate(ix)}
    return [(min(cap,P[i][0]+B[j][0]),{mp[s,t]:n*m for s,n in P[i][1].items() for t,m in B[j][1].items() if (s,t) in mp}) for i,j in ix]

def elong(P,k):
    # Input simple. N[b] = number of ground elements in a type b flat.
    N=[sum(v for j,v in z.items() if P[j][0]==1) for a,z in P]
    r=min(P[-1][0]+k,N[-1])
    sz=[]; generic=[]; old=[b for b,(a,z) in enumerate(P) if N[b]-a>=k]
    if not old: return pg(N[-1],1)
    for b,(a,z) in enumerate(P):
        # sz[b][j] counts j-subsets with closure exactly this flat.
        sz.append([C(N[b],j)-sum(n*sz[t][j] for t,n in z.items() if t!=b) for j in range(r+1)])
        generic.append([sum(n*sz[t][j] for t,n in z.items() if j-P[t][0]<k) for j in range(r+1)])
    gs=[j for j,v in enumerate(generic[-1]) if v]
    gi={j:i for i,j in enumerate(gs)}
    oi={b:i+len(gs) for i,b in enumerate(old)}
    out=[(j,{gi[s]:C(j,s) for s in gs if s<=j}) for j in gs]
    for b in old:
        row={gi[s]:generic[b][s] for s in gs if generic[b][s]}
        row.update({oi[t]:n for t,n in P[b][1].items() if t in oi})
        out.append((P[b][0]+k,row))
    return out

def chow(P):
    H=[]; U=[]
    for b,(r,z) in enumerate(P):
        mu={}
        for t,n in z.items():
            if t!=b:
                for s,c in U[t].items(): mu[s]=mu.get(s,0)-n*c
        mu[b]=1; U.append(mu)
        h=[0]*max(1,r);h[0]=abs(mu.get(0,0))
        for s,c in mu.items():
            d=r-P[s][0]
            if d<2 or not c:continue
            for j,u in enumerate(H[s]):
                t=abs(c)*u
                for l in range(1,d): h[j+l]+=t
        H.append(h)
    h=H[-1]; assert h==h[::-1]
    g=[];d=len(h)-1
    for i in range(d//2+1):
        g.append(h[i]-sum(c*C(d-2*j,i-j) for j,c in enumerate(g)))
    return h,g
def test(P,tag):
    h,g=chow(P)
    if len(g)<3:return 1000
    d=len(g)-1; a=math.log(g[0]); sl=(math.log(g[-1])-a)/d
    u=[math.log(c)-a-j*sl for j,c in enumerate(g)]
    rt=np.roots([math.exp(y-max(u)) for y in u[::-1]])
    if max(abs(x.imag)/abs(x) for x in rt)>1.e-7:
        x=sp.Symbol("x"); f=sp.Poly.from_list(g[::-1],x)
        cert=[(p.degree(),p.count_roots(-sp.oo,0),e) for p,e in f.sqf_list()[1]]
        if any(de!=nr for de,nr,e in cert):
            print("EXACT HIT",tag,h,g,cert,flush=True);raise SystemExit
        return 0
    u=sorted(math.log(abs(x)) for x in rt)
    return min(y-x for x,y in zip(u,u[1:]))

def glued(a,b,c,q1,q2):
    # Two geometries meeting in a PG of rank c; for c>1 need q1=q2.
    # A flat meets the common space in dimension k and has quotient
    # dimensions i,j on the two sides. Gluing at a point allows unequal q.
    types=list(itertools.product(range(a+1),range(b+1),range(c+1)))
    out=[]
    for i,j,k in types:
        z={n:Q(i,s,q1)*Q(j,t,q2)*Q(k,u,q1)*q1**((k-u)*s)*q2**((k-u)*t)
           for n,(s,t,u) in enumerate(types) if s<=i and t<=j and u<=k}
        out.append((i+j+k,z))
    return out
assert chow(elong(uniform(3,8),2))==chow(uniform(5,8))
rng=random.Random(632563); start=time.monotonic(); best={}; checked=0
for it in range(10000):
    a,b,c=rng.randrange(1,6),rng.randrange(1,6),rng.randrange(0,5)
    q=rng.choice([2,3,7,31,257])
    qq=q if c>=2 else rng.choice([2,3,11,101,1009])
    mode=rng.randrange(4)
    if mode<3:
        P=glued(a,b,c,q,qq); tag=[("glue",a,b,c,q,qq)]
        if mode==1:
            t=rng.randint(2,P[-1][0]);P=trunc(P,t);tag.append(("tr",t))
    else:
        n=rng.randrange(4,17); d=rng.randrange(2,n); P=pg(d,q);tag=[("PG",d,q)]
    if mode!=0:
        k=rng.randrange(1,8);P=elong(P,k);tag.append(("elong",k))
    if rng.randrange(3)==0 and P[-1][0]>=6:
        t=rng.randint(5,P[-1][0]);P=trunc(P,t);tag.append(("tr",t))
    if rng.randrange(4)==0:
        a=rng.randrange(1,5);n=rng.randrange(a,a+15);t=rng.randint(5,max(5,P[-1][0]+a))
        P=product(P,uniform(a,n),t);tag.append(("prod_cap_U",a,n,t))
    if P[-1][0]<5: continue
    score=test(P,tag);checked+=1
    r=P[-1][0]
    if r not in best or score<best[r][0]:best[r]=(score,tag)
    if time.monotonic()-start>160:break
print("gluing/elongation tests",checked)
for r in sorted(best):print(r,best[r])
```
