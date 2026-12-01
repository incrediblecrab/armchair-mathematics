```python
# Each run has a fresh namespace. Save reusable exact routines locally.
source = r'''
import math
import numpy as np
import sympy as sp

x = sp.Symbol("x")

def add(a,b,scale=1):
    c=a[:] + [0]*max(0,len(b)-len(a))
    for j,v in enumerate(b): c[j]+=scale*v
    return c

def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b): c[i+j]+=u*v
    return c

def interval(a,d):
    return mul(a,[1]*d)

def eulerian(n):
    a=[1]
    for k in range(2,n+1):
        b=[0]*k
        for j,c in enumerate(a):
            b[j]+=(j+1)*c
            b[j+1]+=(k-j-1)*c
        a=b
    return a

def boolean_augmented(n):
    p=[1]+[0]*n
    for k in range(1,n+1):
        p=add(p,[0]+eulerian(k),math.comb(n,k))
    return p

def UHF(r,n):
    if r==0: return [1],[1]
    h=[math.comb(n-1,r-1)]+[0]*(r-1)
    f=h+[0]
    for j in range(r):
        c=math.comb(n,j)*math.comb(n-j-1,r-j-1)
        a=[c*v for v in eulerian(j)]
        if r-j-1: h=add(h,[0]+interval(a,r-j-1))
        f=add(f,[0]+interval(a,r-j))
    return h,f

def gamma(h):
    assert h==h[::-1], h
    d=len(h)-1
    rem=h[:]
    g=[]
    for i in range(d//2+1):
        c=rem[i]
        g.append(c)
        for j in range(d-2*i+1):
            rem[i+j]-=c*math.comb(d-2*i,j)
    assert not any(rem)
    return g

def suspicious(g):
    g=g[:]
    while len(g)>1 and g[-1]==0: g.pop()
    if any(c<0 for c in g): return True
    if len(g)<3: return False
    if len(g)==3: return g[1]**2 < 4*g[0]*g[2]
    d=len(g)-1
    scale=(math.log(g[0])-math.log(g[-1]))/d
    logs=[math.log(c)+i*scale if c else -math.inf for i,c in enumerate(g)]
    m=max(logs)
    roots=np.polynomial.polynomial.polyroots([math.exp(v-m) for v in logs])
    return any(abs(z.imag)>1e-5*max(1,abs(z.real)) or z.real>1e-7 for z in roots)

def exact_bad(g):
    p=sp.Poly.from_list(list(reversed(g)),x).sqf_part()
    real=p.count_roots(-sp.oo,0)
    return real<p.degree(),(p.degree(),real)

def check(h,description):
    g=gamma(h)
    if suspicious(g):
        bad,certificate=exact_bad(g)
        if bad:
            result=(description,h,g,certificate)
            print("EXACT FAILURE:",result,flush=True)
            return result
    return None

def binary_flats(vectors):
    vectors=tuple(vectors)
    bottom=sum(1<<i for i,v in enumerate(vectors) if not v)
    level=[(bottom,())]
    seen={bottom}
    answer=[]
    while level:
        nxt=[]
        for mask,basis in level:
            answer.append((mask,len(basis)))
            groups={}
            for i,v in enumerate(vectors):
                if mask>>i&1: continue
                w=v
                for b in basis: w=min(w,w^b)
                groups[w]=groups.get(w,0)|(1<<i)
            for w,added in groups.items():
                newmask=mask|added
                if newmask not in seen:
                    seen.add(newmask)
                    nxt.append((newmask,tuple(sorted(basis+(w,),reverse=True))))
        level=nxt
    return answer

def dual_chow(flats,n=None,return_aug=False):
    flats=sorted(flats,key=lambda z:z[1])
    rank=flats[-1][1]
    polynomials={}
    previous=[]
    boolean=[boolean_augmented(k) for k in range(rank+1)]
    for mask,k in flats:
        if mask.bit_count()==k:
            f=boolean[k][:]
        else:
            sums=[[0]*(j+1) for j in range(k)]
            if (1<<mask.bit_count())<2*len(previous):
                sub=(mask-1)&mask
                while True:
                    item=polynomials.get(sub)
                    if item is not None:
                        j,p=item
                        for q,c in enumerate(p): sums[j][q]+=c
                    if sub==0: break
                    sub=(sub-1)&mask
            else:
                for sub,j in previous:
                    if sub&mask==sub:
                        for q,c in enumerate(polynomials[sub][1]): sums[j][q]+=c
            f=[0]*(k+1)
            for j,p in enumerate(sums):
                f=add(f,interval(p,k-j+1),-(-1)**(k-j))
        polynomials[mask]=(k,f)
        previous.append((mask,k))
    h=polynomials[flats[-1][0]][1][:]
    for mask,k in flats[:-1]:
        h=add(h,[0]*(rank-k)+polynomials[mask][1],(-1)**(rank-k))
    assert h[-1]==0
    h.pop()
    assert h==h[::-1]
    return (h,polynomials[flats[-1][0]][1]) if return_aug else h
'''
with open("dual_chow_tools.py","w") as f:
    f.write(source)

from dual_chow_tools import *
import time,random

start=time.time()
found=None
tested=0

# Projective geometries, using Gaussian-binomial flat counts.
for q in [2,3,4,5,7,11,101]:
    Fs=[[1]]
    for r in range(1,31):
        gauss=[1]
        for j in range(1,r+1):
            gauss.append(gauss[-1]*(q**(r-j+1)-1)//(q**j-1))
        f=[0]*(r+1)
        h=[0]*r
        for j in range(r):
            c=gauss[j]*(-1)**(r-j+1)
            f=add(f,interval(Fs[j],r-j+1),c)
            h=add(h,interval(Fs[j],r-j),c)
        Fs.append(f)
        found=check(h,("projective geometry",r,q))
        tested+=1
        if found: break
    if found: break
print("Projective geometries:",tested,"elapsed",round(time.time()-start,2),flush=True)

# Partition lattices: use upper-interval self-similarity and
# F*(top augmentation of P)=x H*(P) for P of positive rank.
S=[[1]]
A=[[1,1]]
partition_tested=0
for n in range(1,42):
    if found: break
    row=[0]*(n+1)
    for k in range(1,n+1):
        row[k]=(S[-1][k-1] if k-1<len(S[-1]) else 0)+(k*S[-1][k] if k<len(S[-1]) else 0)
    S.append(row)
    if n==1: continue
    a=[-(-1)**n]*(n+1)
    for k in range(1,n):
        a=add(a,interval(A[k-1],n-k+1),-row[k]*(-1)**(n-k))
    A.append(a)
    assert a[0]==a[-1]==0
    h=a[1:-1]
    if n==4: print("Partition lattice on 4 elements:",h,flush=True)
    found=check(h,("partition lattice",n))
    partition_tested+=1
print("Partition lattices:",partition_tested,"elapsed",round(time.time()-start,2),flush=True)

# Paving matroids specified by their nonsimple hyperplanes.
random.seed(903117)
paving_trials=0
while found is None and time.time()-start<225:
    r=random.randint(5,30)
    n=random.randint(r+1,min(65,3*r+10))
    h,_=UHF(r,n)
    blocks=[]
    universe=list(range(n))
    if random.random()<.35:
        blocks.append(frozenset(random.sample(universe,random.randint(r,n-1))))
    for unused in range(random.randint(5,90)):
        size=random.randint(r,min(n-1,r+7))
        B=frozenset(random.sample(universe,size))
        if all(len(B&A)<=r-2 for A in blocks): blocks.append(B)
    for B in blocks:
        _,fb=UHF(r-1,len(B))
        h=add(h,fb)
        h=add(h,boolean_augmented(r-1),-math.comb(len(B),r-1))
    paving_trials+=1
    found=check(h,("paving",r,n,[sorted(B) for B in blocks]))
print("Paving matroids:",paving_trials,"elapsed",round(time.time()-start,2),flush=True)
print("FOUND:",found)
```
