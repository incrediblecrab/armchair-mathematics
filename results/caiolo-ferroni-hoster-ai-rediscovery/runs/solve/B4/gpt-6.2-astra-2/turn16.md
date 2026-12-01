```python
from functools import lru_cache
from math import comb
from time import monotonic
import random

C = lru_cache(None)

@C
def gb(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

# E: embed a spanning GF(q)-representation in the hyperplane at
# infinity, then include every affine point of AG(r,q).
# C: take the full q-cone; c: take the cone without its apex.
@C
def table(r,q,op):
    rows=[]
    for s in range(1<<r):
        ranks=[i+1 for i in range(r) if s>>i&1]
        weights={}
        for j in range(len(ranks)+1):
            if op=='E':
                # First j flats lie at infinity. Each subsequent affine
                # flat is an affine coset; after the first such coset,
                # containing the preceding one fixes its translation.
                v=sum(1<<(i-1) for i in ranks[:j] if i<r)
                last=ranks[j-1] if j else 0
                w=1
                for a in ranks[j:]:
                    w*=gb(r-last,a-1-last,q)*q**(r+1-a) if a==ranks[j] else gb(r+1-last,a-last,q)
                    last=a
            else:
                # The last flat avoiding the apex is a graph of a
                # linear form on its projection.
                last=ranks[j-1] if j else 0
                projected=ranks[:j]+[i-1 for i in ranks[j:]]
                v=sum(1<<(i-1) for i in set(projected) if 0<i<r)
                w=q**last
            weights[v]=weights.get(v,0)+w
        if op=='c' and s&1:weights[s>>1]-=1
        rows.append(tuple((a,z) for a,z in weights.items() if z))
    return rows

def grow(f,q,op):
    return [sum(f[a]*z for a,z in row) for row in table(len(f).bit_length(),q,op)]

@C
def uni(r,n):
    f=[1]*(1<<(r-1))
    for s in range(1,len(f)):
        j=s.bit_length();u=s^(1<<(j-1));i=u.bit_length()
        f[s]=f[u]*comb(n-i,j-i)
    return f

@C
def weights(r):
    L=1<<(r-1)
    w=[[0]*L for _ in range((r-1)//2+1)]
    for t in range(L//2):
        if t&(t>>1):continue
        row=w[t.bit_count()];u=L-1-t;s=u
        while True:
            row[s]+=(-1)**((u-s).bit_count())
            if not s:break
            s=(s-1)&u
    return [tuple((i,z) for i,z in enumerate(row) if z) for row in w]

def test(f,label):
    r=len(f).bit_length()
    if r<5:return 1.
    g=[sum(f[i]*z for i,z in row) for row in weights(r)]
    assert min(g)>0
    k=len(g)-1
    if k==2:
        a,b,c=g;disc=b*b-4*a*c;den=b*b
    elif k==3:
        a,b,c,d=g
        disc=b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
        den=b*b*c*c
    else:
        import sympy as sp
        poly=sp.Poly.from_list(g[::-1],sp.Symbol('x'))
        if sum(m for _,m in poly.intervals())<k:
            print("COUNTEREXAMPLE:",label,"gamma",g,flush=True);raise SystemExit
        return 1.
    if disc<0:
        print("COUNTEREXAMPLE:",label,"gamma",g,"discriminant",disc,flush=True);raise SystemExit
    return disc/den

# Field sizes are increasing by extension only. A truncation of a
# rank-r GF(q)-representation to any positive rank can be represented
# over GF(q^r), by applying a Moore matrix with r independent columns
# over GF(q) in its first row and successive Frobenius powers below.
rng=random.Random(74189);start=monotonic();n=0;best=(1,None);seen=set()
for it in range(300000):
    r=rng.choice([2,2,3])
    q=2**rng.choice([1,2,3,4,8,16,24,32])
    b=rng.choice([r,r+1,max(r,q//2),q+1])
    f=uni(r,b); lab=(('U',r,b),)
    for j in range(rng.randint(3,8)):
        if r>=8:break
        if r>=4 and rng.random()<.14 and q.bit_length()*r<480:
            t=rng.randint(2,r-1)
            f=f[:1<<(t-1)];lab+=(('trunc',t),);q=q**r;r=t
        elif rng.random()<.17 and q.bit_length()<110:q=q**rng.choice([2,3])
        op=rng.choice('CEc')
        f=grow(f,q,op);r+=1;lab+=((op,q),)
        if r>=5 and lab not in seen:
            s=test(f,lab);n+=1
            if len(seen)<150000:seen.add(lab)
            if s<best[0]:best=s,lab
    if it%100==0:
        if table.cache_info().currsize>1500:table.cache_clear()
        if monotonic()-start>210:break
print("Exact quadratic/cubic gamma discriminant checks:",n,"closest:",best)
```
