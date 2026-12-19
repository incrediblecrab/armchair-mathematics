```python
from functools import cache, lru_cache, reduce
from itertools import combinations
from operator import xor
from collections import Counter, defaultdict
from fractions import Fraction
import numpy as np
import sympy as sp

@cache
def tris(a,b):
    if b-a<=2: return ((),)
    return tuple(tuple(sorted(L+R+tuple(x for x in ((a,k),(k,b)) if x[1]-x[0]>1)))
                 for k in range(a+1,b) for L in tris(a,k) for R in tris(k,b))
def canon(T,N):
    return min(tuple(sorted(tuple(sorted(((a*s+k)%N,(b*s+k)%N))) for a,b in T))
               for s in (-1,1) for k in range(N))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def calc(T):
    n=len(T);N=n+3;U=tris(0,N-1)
    bd={(0,N-1)}|{(i,i+1) for i in range(N-1)}
    B=sp.zeros(n);nodes=[]
    for a,b,c in combinations(range(N),3):
        F=((a,b),(b,c),(a,c))
        if not all(x in T or x in bd for x in F): continue
        nodes.append(tuple(T.index(x) for x in F if x in T))
        for x,y in zip(F,F[1:]+F[:1]):
            if x in T and y in T:
                i,j=T.index(x),T.index(y);B[i,j]+=1;B[j,i]-=1
    if not any(len(nd)==3 for nd in nodes): return
    I=B.inv();V=[tuple(map(int,I[:,j])) for j in range(n)]
    pack=lambda a:sum(x*16**i for i,x in enumerate(a))
    bits=lambda m:tuple((m>>i)&1 for i in range(n))
    w={m:pack(bits(m)) for m in range(1<<n)}
    vs=list(map(pack,V))
    diags=sorted(set(x for A in U for x in A)-set(T))
    P={x:sum(1<<i for i,y in enumerate(T) if cross(x,y)) for x in diags}
    H={}
    for m in range(1,1<<n):
        deg=[sum(m>>i&1 for i in nd) for nd in nodes]
        if max(deg)<=2 and deg.count(1)==2:
            H[m]=sum(1<<i for i,A in enumerate(U) if any((P.get(x,0)&m)==m for x in A))
    branch=[reduce(int.__and__,[H[1<<a|1<<b] for a,b in combinations(nd,2)])
            for nd in nodes if len(nd)==3]
    forcedzero=[]
    if len(branch)>1:
        both=branch[0]&branch[1]
        for j,v in enumerate(V):
            needed=sum(1<<t for t,b in enumerate(v) if b)
            z=0
            for i,A in enumerate(U):
                if not both>>i&1: continue
                touched=reduce(int.__or__,(P.get(x,0) for x in A),0)
                if needed&~touched: z+=1
            forcedzero.append(z)

    zero=(0,)*n
    E={x:{tuple(int(i==j) for j in range(n)):1} for i,x in enumerate(T)}
    for x in bd: E[x]={zero:1}
    def ex(x):
        if x not in E:
            a,c=x;i,(b,d)=next((i,y) for i,y in enumerate(T) if cross(x,y))
            key=lambda u,v:tuple(sorted((u,v)))
            D=Counter()
            for A,C in [(key(a,b),key(c,d)),(key(a,d),key(b,c))]:
                for f,u in ex(A).items():
                    for g,v in ex(C).items():
                        k=tuple(f[j]+g[j]-(i==j) for j in range(n));D[k]+=u*v
            E[x]=D
        return E[x]
    ar=[];gs=[]
    for x in diags:
        terms=ex(x);assert set(terms.values())=={1}
        ht=[tuple(map(int,I*sp.Matrix(k))) for k in terms]
        low=tuple(map(min,zip(*ht)))
        gs.append(tuple(map(int,B*sp.Matrix(low))))
        masks=[]
        for h in ht:
            dv=tuple(a-b for a,b in zip(h,low));assert set(dv)<={0,1}
            masks.append(sum(a<<i for i,a in enumerate(dv)))
        ar.append(set(masks))

    powers=[1<<(3*i) for i in range(len(ar))]
    forbidden=[sum(7*powers[i] for i,y in enumerate(diags) if cross(x,y)) for x in diags]
    opts={}
    for m in H:
        for s in (1,-1):
            opts[s*m]=[(powers[i],forbidden[i],w[a]) for i,masks in enumerate(ar)
                       for a in masks if a&m==(0 if s==1 else m) and a^m in masks]
    rows=defaultdict(set);nsol=0
    @lru_cache(maxsize=256)
    def contexts(L):
        cur={(0,0)}
        for e in sorted(L,key=lambda e:len(opts[e])):
            cur={(p+px,h+a) for px,forbid,a in opts[e] for p,h in cur if not p&forbid}
        return cur
    for d in (3,4,5):
        for prefix in combinations(sorted(H),d-1):
            end=reduce(xor,prefix)
            if end<=prefix[-1] or end not in H: continue
            O=prefix+(end,)
            host=reduce(int.__and__,(H[m] for m in O))
            if not host: continue
            candidates=[O]
            if d==3: candidates.extend(tuple(sorted(O+(a,a))) for a in H if H[a]&host)
            for L in candidates:
                center=sum(w[m] for m in L)//2
                D={0:1};witness={0:0}
                for t,m in enumerate(L):
                    q=w[m]
                    new=D.copy();nw=witness.copy()
                    for a,b in D.items():
                        new[a+q]=new.get(a+q,0)+b;nw[a+q]=witness[a]|1<<t
                    D,witness=new,nw
                if center in D: continue
                for j,v in enumerate(vs):
                    if D.get(center+v)!=1: continue
                    sel=witness[center+v]
                    sg=tuple(m if sel>>i&1 else -m for i,m in enumerate(L))
                    nsol+=1
                    ctx=contexts(sg);assert ctx
                    for p,h in ctx: rows[p].add((j,h+v))

    shapes=[bits(P[x]) for x in diags]
    shifts=[tuple(map(bits,a)) for a in ar]
    @lru_cache(maxsize=128)
    def poly(xs):
        if not xs: return np.ones((1,)*n,dtype=np.int64)
        pr=poly(xs[:-1]);i=xs[-1]
        out=np.zeros(tuple(a+b for a,b in zip(pr.shape,shapes[i])),dtype=np.int64)
        for t in shifts[i]:
            out[tuple(slice(k,k+sz) for k,sz in zip(t,pr.shape))]+=pr
        return out
    best=None;cnt=0;bad=0;bydir=Counter()
    for p,J in sorted(rows.items()):
        xs=tuple(i for i,px in enumerate(powers) for _ in range((p//px)%8))
        F=poly(xs)
        assert np.prod([len(ar[x]) for x in xs],dtype=np.int64)==F.sum()
        for j,h in J:
            v=vs[j];ijk=lambda k:tuple(k//16**i%16 for i in range(n))
            l,m,r=(int(F[ijk(h+e*v)]) for e in (-1,0,1))
            assert l*r>0
            cnt+=1;bydir[j]+=1;bad+=int(m*m<l*r)
            if best is None or m*m*best[1]<best[0]*l*r:
                ht=ijk(h)
                center=tuple(map(int,B*sp.Matrix(ht)+sum((sp.Matrix(gs[i]) for i in xs),sp.zeros(n,1))))
                best=(m*m,l*r,T[j],tuple(diags[i] for i in xs),center,(l,m,r))
    poly.cache_clear();contexts.cache_clear()
    return nsol,cnt,bad,best,forcedzero

N=9;total=[0,0,0];zeros=0;glob=None
for T in sorted(t for t in tris(0,N-1) if t==canon(t,N)):
    res=calc(T)
    if res is None: continue
    a,b,c,z,fz=res
    total=[x+y for x,y in zip(total,(a,b,c))];zeros+=sum(fz)
    if z and (glob is None or z[0]*glob[1]<glob[0]*z[1]): glob=(*z,T)
    print("T",T,"minimal nonsplits <=5",a,"distinct full-coefficient tests",b,"failures",c,
          "minimum",None if not z else (str(Fraction(*z[:2])),*z[2:]),
          "two-full vacuous from untouched height",fz,flush=True)
print("totals",total,"two-full vacuous",zeros,"global minimum",glob,flush=True)
```
