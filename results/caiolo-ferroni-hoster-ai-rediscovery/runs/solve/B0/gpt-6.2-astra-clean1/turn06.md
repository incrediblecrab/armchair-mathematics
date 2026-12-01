```python
from math import comb, log
from functools import lru_cache
import random, numpy as np
rng=random.Random(631)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def Q(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)
# A type records rank, cardinality, and the counts of each type below it.
def basic(r,n,q,kind):
    a=list(range(r+1))
    if kind=='U':return a,a[:-1]+[n],[{i:C(n if j==r else j,i) if i<j else 1 for i in range(j+1)} for j in a]
    sizes=[0]+[(q**j-1)//(q-1) if kind=='P' else q**(j-1) for j in a[1:]]
    return a,sizes,[{i:1 if not i else Q(j,i,q) if kind=='P' else q**(j-i)*Q(j-1,i-1,q) for i in range(j+1)} for j in a]
def trunc(m,r):
    a,n,z=m
    ids=[i for i in range(len(a)-1) if a[i]<r]+[len(a)-1]
    d={i:j for j,i in enumerate(ids)}
    return [a[i] for i in ids[:-1]]+[r],[n[i] for i in ids],[{d[k]:v for k,v in z[i].items() if k in d} for i in ids]
def freeprod(m,l):
    a,n,z=m;b,o,y=l;R=a[-1];S=b[-1];K=R+S
    # Number spanning s-subsets for each second-factor flat; then count
    # all s-subsets with nullity below c in that flat.
    span=[]
    for j in range(len(b)):
        sp=[C(o[j],s) for s in range(K)]
        for k,v in y[j].items():
            if k!=j:
                for s in range(b[k],K):sp[s]-=v*span[k][s]
        span.append(sp)
    cnt={}
    for j in range(len(b)):
        for s in range(K):
            row=[0]*(s+2)
            for k,v in y[j].items():
                if b[k]<=s:row[s-b[k]+1]+=v*span[k][s]
            for t in range(1,len(row)):row[t]+=row[t-1]
            for c in range(1,R+1):cnt[j,s,c]=row[min(s+1,c)]
    ids=[(i,s) for i in range(len(a)-1) for s in range(K) if cnt[len(b)-1,s,R-a[i]]]
    d={pair:i for i,pair in enumerate(ids)}; L=len(ids)
    zz=[{d[k,t]:v*C(s,t) for k,v in z[i].items() for t in range(s+1)} for i,s in ids]
    for j in range(len(b)):
        row={d[i,s]:z[-1][i]*cnt[j,s,R-a[i]] for i,s in ids if cnt[j,s,R-a[i]]}
        row.update({L+k:v for k,v in y[j].items()})
        zz.append(row)
    return [a[i]+s for i,s in ids]+[R+t for t in b],[n[i]+s for i,s in ids]+[n[-1]+u for u in o],zz
def geth(m):
    a,n,z=m;r=a[-1]
    # Pack the recurrence into a single integer evaluation, using a base
    # larger than every h-coefficient (gamma expansion and maximal chains).
    ch=[1]
    for j in range(1,len(a)):
        ch.append(sum(v*ch[k] for k,v in z[j].items() if a[k]==a[j]-1))
    b=ch[-1].bit_length()+r+2;mask=(1<<b)-1
    w=[(-1)**(1+i)*sum(1<<(b*k) for k in range(i+1)) for i in range(r+1)]
    fs=[1]
    for j in range(1,len(a)):fs.append(sum(v*fs[k]*w[a[j]-a[k]] for k,v in z[j].items() if k!=j))
    h=sum((v*fs[k]*(-1)**(r-a[k]))<<(b*(r-a[k])) for k,v in z[-1].items())
    return [(h>>(i*b))&mask for i in range(r)]
def gamma(h):
    h=h.copy(); r=len(h)-1;g=[]
    for j in range(r//2+1):
        v=h[j];g.append(v)
        for k in range(r-2*j+1):h[j+k]-=C(r-2*j,k)*v
    assert not any(h)
    return g
def score(g):
    lg=[log(v) for v in g];sl=(lg[0]-lg[-1])/(len(g)-1)
    roots=sorted(np.roots(np.exp(np.array([v-lg[0]+i*sl for i,v in enumerate(lg)][::-1]))),key=lambda t:t.real)
    if any(abs(v.imag)>1e-8*abs(v.real) for v in roots):
        import sympy as sp
        f=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
        if f.count_roots(-sp.oo,0)!=f.degree():return -1
    return min(log(abs(x/y)) for x,y in zip(roots,roots[1:]))
best={}
for t in range(3000):
    def mk(r):
        kind=rng.choice('UUPA');q=rng.choice([2,4,11,101,1009]);n=rng.choice([r,r+1,2*r,123,10007])
        m=basic(r,n,q,kind)
        return m,(kind,r,n if kind=='U' else q)
    m,ma=mk(rng.randrange(1,7));l,la=mk(rng.randrange(2,8))
    m=freeprod(m,l); desc=[ma,la]
    if rng.random()<.25:
        rr=rng.randint(2,min(m[0][-1],6));m=trunc(m,rr);l,la=mk(rng.randrange(2,7))
        m=freeprod(m,l);desc+=['tr'+str(rr),la]
    r=rng.randint(min(5,m[0][-1]),m[0][-1])
    if r<5:continue
    h=geth(trunc(m,r));g=gamma(h);s=score(g)
    if s<0:print('HIT',r,desc,h,flush=True);break
    if r not in best or s<best[r][0]:best[r]=(round(s,6),desc)
print(best)
```
