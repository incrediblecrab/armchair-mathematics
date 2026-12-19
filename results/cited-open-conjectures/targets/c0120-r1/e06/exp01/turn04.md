```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd
from collections import Counter
from time import monotonic

W=160
Z=1<<W
start=monotonic()

@cache
def triang(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(e for e in ((a,c),(c,b)) if e[1]-e[0]>1)))
                 for c in range(a+1,b) for L in triang(a,c) for R in triang(c,b))

def mul(f,g):
    if len(f)>len(g): f,g=g,f
    out={}
    for k,v in f.items():
        for l,w in g.items():
            t=k+l
            out[t]=out.get(t,0)+v*w
    return out

@lru_cache(4096)
def digs(p):
    a=[]
    while p:
        a.append(p%(1<<W))
        p>>=W
    return tuple(a)

@cache
def geom(n):
    rows=[]
    for T in triang(0,n-1):
        steps={e:1<<(8*t) for t,e in enumerate(T)}
        def p(a,b): return arc(min(a,b),max(a,b))
        @cache
        def arc(a,b):
            if (a,b)==(0,n-1): return {0:Z}
            if b==a+1: return {0:1}
            if (a,b) in steps: return {steps[a,b]:1}
            c,d=next((c,d) for c,d in T if a<c<b<d or c<a<d<b)
            f=mul(p(a,c),p(b,d))
            for k,v in mul(p(a,d),p(b,c)).items(): f[k]=f.get(k,0)+v
            return {k-steps[c,d]:v for k,v in f.items()}
        A=tuple(p(0,i) for i in range(1,n-1))
        B=tuple(p(i,n-1) for i in range(1,n-1))
        rows.append((T,A,B))
        arc.cache_clear()
    return rows

@lru_cache(8192)
def norm(row):
    shift=min(((p&-p).bit_length()-1)//W for p in row if p)
    g=gcd(*(gcd(*digs(v)) for v in row))
    return tuple((p>>(W*shift))//g for p in row)

def rows(n,r,s,H):
    lo,hi=max(0,H-s),min(r,H)
    uniq=set()
    for T,A,B in geom(n):
        for i,j in combinations(range(n-2),2):
            if monotonic()-start>258: raise TimeoutError
            def product(fs):
                out={0:1}
                for f in sorted(fs,key=len): out=mul(out,f)
                return out
            base=product([B[i]]*(r-hi)+[B[j]]*(s-H+lo))
            polys=[mul(base,product([A[i]]*h+[A[j]]*(H-h)+[B[i]]*(hi-h)+[B[j]]*(h-lo)))
                   for h in range(lo,hi+1)]
            for k in set().union(*polys):
                uniq.add(norm(tuple(f.get(k,0) for f in polys)))
    return uniq

# In Cauchy-Binet for [T(L_0) ... T(L_m)] times stacked T(R_h),
# group pairs of intermediate columns with middle z-indices t,t+k.
# Their combined minor is the weighted inner product of the two matrices
# produced below, reversing state order and transposing on the right.
# For k=0 the sum over ordered states double-counts (without changing sign).
def minorclasses(data):
    out={}
    signs=Counter()
    for row in data:
        if monotonic()-start>264: raise TimeoutError
        m=len(row)
        a=[digs(v) for v in row]
        b=max(map(len,a))
        tab=[(0,)*m]+[tuple(x[t] if t<len(x) else 0 for x in a) for t in range(b)]+[(0,)*m]
        for k in range(b+1):
            box=out.setdefault(k,set())
            for t in range(1,b+2-k):
                U,V,Y,X=tab[t],tab[t-1],tab[t+k-1],tab[t+k]
                M=tuple(u*y-v*x for u,v in zip(U,V) for x,y in zip(X,Y))
                g=gcd(*M)
                if g:
                    M=tuple(v//g for v in M)
                    box.add(M)
    for k,S in out.items():
        signs[k]=sum(min(M)<0 for M in S)
    return out,dict(signs)

def study(r,s,H,n):
    L=rows(6,r,s,H)
    R=rows(n,s,r,H) if n!=6 or r!=s else L
    A,na=minorclasses(L)
    B,nb=minorclasses(R) if R is not L else (A,na)
    weights=tuple(comb(r,h)*comb(s,H-h) for h in range(max(0,H-s),min(r,H)+1))
    m=len(weights)
    print("A,H,r,s",n+1,H,r,s,"half rows",len(L),len(R),
          "signed / total local matrices by k",
          [(k,na[k],len(A[k]),nb[k],len(B[k])) for k in A.keys()&B.keys() if na[k] or nb[k]],flush=True)
    for k in sorted(A.keys()&B.keys()):
        if not (na[k] or nb[k]): continue
        def dual(M):
            return tuple(weights[h]*weights[g]*M[(m-1-g)*m+m-1-h] for h in range(m) for g in range(m))
        BS=[dual(M) for M in B[k]]
        negmask=lambda v: sum(1<<j for j,x in enumerate(v) if x<0)
        posmask=lambda v: sum(1<<j for j,x in enumerate(v) if x>0)
        groups={}
        for v in BS: groups.setdefault((negmask(v),posmask(v)),[]).append(v)
        risky=0
        negative=None
        for u in A[k]:
            if monotonic()-start>268: raise TimeoutError
            un,up=negmask(u),posmask(u)
            for (vn,vp),lst in groups.items():
                if not ((un&vp) or (up&vn)): continue
                risky+=len(lst)
                if negative is None:
                    for v in lst:
                        d=sum(a*b for a,b in zip(u,v))
                        if d<0:
                            negative=(u,v,d)
                            break
        print(" k",k,"potentially conflicting matrix pairs",risky,
              "negative local inner product",negative,flush=True)
    print(" elapsed",round(monotonic()-start,1),flush=True)

try:
    for r,s,H,n in ((3,2,1,8),(3,2,2,8),(1,8,1,6),(4,4,1,8),(4,4,2,8),(8,8,1,6)):
        study(r,s,H,n)
except TimeoutError:
    print("time budget reached",flush=True)
```
