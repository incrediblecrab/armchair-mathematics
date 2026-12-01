```python
from math import comb, gcd
from functools import cache
from collections import Counter
from itertools import product
import numpy as np, random, time

# Pointed factors are PG(r-1,q) or U(r,n); parallel connection at their
# common point p, with option to delete p. Unpointed factors use direct sum.
rows=[{}]; R=[0]; ids={():0}
def add(c):
    k=tuple(sorted((i,m) for i,m in c.items() if m))
    if k not in ids:
        ids[k]=len(rows);rows.append(dict(k));R.append(1+max(R[i] for i,m in k))
    return ids[k]
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def single(t):
    typ,r,q=t
    if not r:return 0
    if typ=='G':return add({single(('G',j,q)):G(r,j,q) for j in range(r)})
    return add({single(('G',j,1)):comb(q,j) for j in range(r)})
def full(a):return (*rows[a].items(),(a,1))
@cache
def mul(a,b):
    if a>b:return mul(b,a)
    if a==0:return b
    c=Counter()
    for i,m in full(a):
        for j,n in full(b):
            if (i,j)!=(a,b):c[mul(i,j)]+=m*n
    return add(c)
@cache
def pointed(t):
    T,r,q=t
    if T=='G':
        off=[(single(('G',j,q)),q**j*G(r-1,j,q)) for j in range(r)]
        on=[(('G',j+1,q),G(r-1,j,q)) for j in range(r)]
    else:
        off=[(single(('G',j,1)),comb(q-1,j)) for j in range(r)]
        on=[(('G',j+1,1),comb(q-1,j)) for j in range(r-1)]+[(t,1)]
    return off,on
def nocoloop(t):
    T,r,q=t
    return r>=2 and (q>1 if T=='G' else q>r)
def join(ts,delp):
    return joined(tuple(sorted(t for t in ts if t[1]>1)),delp)
@cache
def joined(ts,delp):
    if not ts:return 0 if delp else single(('G',1,1))
    if len(ts)==1 and not delp:return single(ts[0])
    if delp and not any(map(nocoloop,ts)):
        return single(('G',sum(r-1 for _,r,q in ts),1))
    c=Counter({0:1})
    for t in ts:
        w=Counter()
        for i,m in c.items():
            for j,n in pointed(t)[0]:w[mul(i,j)]+=m*n
        c=w
    for tup in product(*(pointed(t)[1] for t in ts)):
        terms,counts=zip(*tup)
        if terms==ts or (delp and not any(map(nocoloop,terms))):continue
        from math import prod
        c[join(terms,delp)]+=prod(counts)
    return add(c)
@cache
def path(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
@cache
def gam(a,e):
    if not a:return (1,)
    p=[0]*((R[a]-e)//2+1)
    for j,m in rows[a].items():
        d=R[a]-R[j];m*=(-1)**(d-1)
        for i,b in enumerate(path(d-e)):
            for h,v in enumerate(gam(j,0)):p[i+h]+=m*b*v
    return tuple(p)
def check(a,desc):
    g=gam(a,1)
    if len(g)<3:return
    g=np.array([v/g[0] for v in g])
    z=np.roots(g[::-1])
    if max(abs(z.imag))>1.e-6:
        print("candidate",desc,gam(a,1),z,flush=True)
        raise SystemExit
    z=np.sort(-z.real)
    return min(z[1:]/z[:-1])
rand=random.Random(8221);start=time.monotonic();best={};n=0
for it in range(12000):
    ts=[]
    for i in range(rand.choice([2,2,3,4,5])):
        r=rand.choice([2,2,3,4,5,6])
        if rand.randrange(2):ts.append(('U',r,rand.choice([r+1,2*r,16,128,1000,100000])))
        else:ts.append(('G',r,rand.choice([2,5,16,128,4096])))
    if sum(t[1]-1 for t in ts)>16:continue
    for d in (False,True):
        a=join(ts,d)
        for r in sorted(set([R[a],max(3,R[a]-2)])):
            b=a if r==R[a] else add({i:m for i,m in rows[a].items() if R[i]<r})
            t=check(b,(ts,d,r));n+=1
            if t and t<best.get(r,(float('inf'),))[0]:best[r]=(t,ts,d)
    if it%100==0 and time.monotonic()-start>145:break
    if len(rows)>125000:break
print("checked",n,"types",len(rows),"best mesh by rank",{r:round(float(x[0]),3) for r,x in sorted(best.items())},"seconds",round(time.monotonic()-start,1))
```
