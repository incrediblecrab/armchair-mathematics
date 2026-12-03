```python
from itertools import product, combinations
from functools import lru_cache
from math import comb, prod, gcd
from time import monotonic

@lru_cache(None)
def C(k,n):
    if k<0: return ()
    if n==1: return ((k,),)
    return tuple((i,)+u for i in range(k+1) for u in C(k-i,n-1))
@lru_cache(None)
def A(k,n): return tuple(u for i in range(k+1) for u in C(i,n))
@lru_cache(None)
def inc(u,j,k): return u[:j]+(u[j]+k,)+u[j+1:] if j<len(u) else u
def bad(u,b,c): return (not u[0] and b[0]+c[0]>0) or (not u[1] and b[1]+c[1]>1)
def add(v,i,x):
    x=v.get(i,0)+x
    if x: v[i]=x
    else: v.pop(i,None)
def rankQ(rows):
    B={}
    for v in sorted(rows,key=len):
        v=v.copy()
        while v:
            i=min(v)
            if i not in B:
                B[i]=v
                break
            w=B[i]; a,b=v[i],w[i]
            g=gcd(a,b);a//=g;b//=g
            if b!=1: v={j:b*x for j,x in v.items()}
            for j,x in w.items(): add(v,j,-a*x)
            if v:
                g=gcd(*v.values())
                if g>1:v={j:x//g for j,x in v.items()}
    return len(B)
@lru_cache(None)
def expand(a):
    return [(b,(-1)**sum(b)*prod(comb(i,j) for i,j in zip(a,b)))
            for b in product(*(range(i+1) for i in a[:4]))]
def build(t,H,S,sg):
    def space(source):
        F=A if source else C
        D=[(u,b,c) for u,b,c in product(F(t-int(source),5),F(H,4),F(S,4))
           if not sg or b<c or (b==c and sg>0)]
        return D,{x:i for i,x in enumerate(D)}
    D,di=space(True);T,ti=space(False)
    def put(v,idx,u,b,c,x):
        if sg:
            if b==c and sg<0:return
            if b>c:b,c,x=c,b,x*sg
        add(v,idx[u,b,c],x)
    M=[]
    for a,z in product(C(H,5),C(S,5)):
        if sg and a>z:continue
        J=[j for j in range(5) if a[j]+z[j]==0]
        for v in A(t-1-len(J),5):
            row={}
            for mask in range(1<<len(J)):
                u=v
                for i,j in enumerate(J):
                    if mask>>i&1:u=inc(u,j,1)
                for b,x in expand(a):
                    for c,y in expand(z):put(row,di,u,b,c,(-1)**mask.bit_count()*x*y)
            if row:M.append(row)
    K=[]
    for (k,h,s),(l,g,a) in combinations(product(range(1,t),range(H+1),range(S+1)),2):
        if k+l>t or h+g>H or s+a>S:continue
        for u,b,c in product(C(t-k-l,5),C(H-h-g,4),C(S-s-a,4)):
            if bad(u,b,c):continue
            row={}
            for j in range(5):
                if j<4 or g+a==0:put(row,di,inc(u,j,l),inc(b,j,g),inc(c,j,a),1)
                if j<4 or h+s==0:put(row,di,inc(u,j,k),inc(b,j,h),inc(c,j,s),-1)
            if row:K.append(row)
    def slot(i):
        u,b,c=D[i]
        k,h,s=t-sum(u),H-sum(b),S-sum(c)
        v={}
        for j in range(5 if h+s==0 else 4):
            put(v,ti,inc(u,j,k),inc(b,j,h),inc(c,j,s),1)
        return v
    return D,M,K,slot
t,H,S,sg=3,2,2,1
D,M,K,slot=build(t,H,S,sg)
badset={i for i,x in enumerate(D) if bad(*x)}
def restrict(v,B):return {i:x for i,x in v.items() if i in B}
pm=rankQ(restrict(v,badset) for v in M)
rk=rankQ(M+K)
N=len(D)-len(badset)
au=rankQ(slot(i) for i in range(len(D)) if i not in badset)
print("exact Nlegal, rUlegal, relation dim, rPM, r(M+Klegal), simple",N,au,N-au,pm,rk,rk-pm,flush=True)
for k in range(1,4):
    one={i for i,(u,b,c) in enumerate(D) if i not in badset and t-sum(u)==k}
    outside=set(range(len(D)))-one
    r1=rankQ(slot(i) for i in one)
    proj=rankQ(restrict(v,outside) for v in M+K)
    print("order,n,r,proj,explicit lift dim,remaining",
          k,len(one),r1,proj,len(one)-r1+proj-pm,N-au-(len(one)-r1+proj-pm),flush=True)
```
