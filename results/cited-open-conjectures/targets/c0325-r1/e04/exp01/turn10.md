```python
import base64, zlib, json
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
import numpy as np
from pysat.solvers import Solver

blob="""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"""
covers=json.loads(zlib.decompress(base64.b64decode(blob)))
assert len(covers)==117

N=17
univ=(1<<N)-1
S=np.arange(1<<N,dtype=np.int32)
pc=np.array([i.bit_count() for i in range(1<<N)],dtype=np.int16)
expected=tuple(sum(i+j+k==r for i in range(2) for j in range(9) for k in range(9))
               for r in range(18))

def complete(rich):
    F=set(rich)
    for i,j in combinations(range(N),2):
        m=(1<<i)|(1<<j)
        count=sum((e&m)==m for e in F)
        assert count<=1
        if not count:F.add(m)
    return sorted(F)

def mel(F):
    z=np.zeros(S.shape,dtype=np.int16)
    rank3=(pc>=3)
    for e in F:
        t=pc[S&e]
        z+=np.where(t>=2,3-t,0)
        rank3&=(t!=pc)
    return int(np.count_nonzero(rank3 & (z<3)))

def orient(F,n=17,cap=40):
    T={}
    nz=[]
    for i,j,k in combinations(range(n),3):
        m=(1<<i)|(1<<j)|(1<<k)
        if any((e&m)==m for e in F):continue
        nz.append((i,j,k));t=len(nz)
        for q in [(i,j,k),(j,k,i),(k,i,j)]:T[q]=t
        for q in [(i,k,j),(j,i,k),(k,j,i)]:T[q]=-t
    def det(i,j,k):return T.get((i,j,k),0)
    piv={};gauge={}
    def insert(p,r):
        while r>1:
            i=r.bit_length()-1
            if i not in p:p[i]=r;return True
            r^=p[i]
        return not r
    for t in nz:
        mask=sum(2<<i for i in t)
        old=len(gauge)
        assert insert(gauge,mask)
        if len(gauge)>old:assert insert(piv,1<<det(*t))
    for e in F:
        I=[u for u in range(n) if e>>u&1]
        if len(I)<3:continue
        O=[u for u in range(n) if not(e>>u&1)]
        h=O[0];i,j=I[:2]
        for a,b in combinations(I,2):
            for x in O[1:]:
                v=0
                for t in (det(i,j,h),det(a,b,h),det(i,j,x),det(a,b,x)):
                    assert t
                    v^=(1<<abs(t))^(t<0)
                if not insert(piv,v):return "line parity contradiction",None,None,[]
    expr=[0]*(len(nz)+1);d=0
    for i in range(1,len(expr)):
        if i not in piv:d+=1;expr[i]=1<<d;continue
        r=piv[i]^(1<<i);v=r&1;r^=v
        while r:
            b=r&-r;r-=b;v^=expr[b.bit_length()-1]
        expr[i]=v
    def sg(t):return expr[abs(t)]^(t<0)
    constraints=set()
    for I in combinations(range(n),5):
        for h in I:
            a,b,c,f=[i for i in I if i!=h]
            args=[]
            for x,y,z in [(det(h,a,b),det(h,c,f),0),(det(h,a,c),det(h,b,f),1),
                          (det(h,a,f),det(h,b,c),0)]:
                if x and y:args.append(sg(x)^sg(y)^z)
            if args:
                ds={x^args[0] for x in args[1:]}-{0}
                if 1 in ds:continue
                if not ds:return "fixed GP contradiction",d,(h,a,b,c,f),[]
                constraints.add(tuple(sorted(ds)))
    def evalmask(u):
        return {key:(sg(t)&u).bit_count()%2 for key,t in T.items()}
    models=[]
    if d<=14:
        for i in range(1<<d):
            u=(i<<1)|1
            if all(any((m&u).bit_count()%2 for m in c) for c in constraints):
                models.append(evalmask(u))
                if len(models)==cap:return "capped",d,None,models
    else:
        cnf=[];num=d
        @lru_cache(None)
        def lit(m):
            nonlocal num
            if m&1:return -lit(m^1)
            b=m&-m;x=b.bit_length()-1
            if m==b:return x
            y=lit(m^b);num+=1;q=num
            cnf.extend(([x,y,-q],[-x,-y,-q],[x,-y,q],[-x,y,q]))
            return q
        for c in constraints:cnf.append([lit(m) for m in c])
        with Solver(name='cadical195',bootstrap_with=cnf) as sol:
            while sol.solve():
                pos={x for x in sol.get_model() if x>0}
                u=1|sum(1<<j for j in range(1,d+1) if j in pos)
                models.append(evalmask(u))
                if len(models)==cap:return "capped",d,None,models
                sol.add_clause([-j if j in pos else j for j in range(1,d+1)])
    return "exhausted",d,None,models

def test_bases(F,signs):
    topes=set()
    for e in F:
        I=[u for u in range(N) if e>>u&1]
        O=[u for u in range(N) if not e>>u&1]
        i,j=I[:2];h=O[0]
        outside=sum(signs[i,j,k]<<k for k in O)
        for i in I:
            middle=sum(signs[h,i,k]<<k for k in I if k!=i)
            for x,y,z in product(range(2),repeat=3):
                topes.add((outside^(x*(univ^e)))|(middle^(y*(e^(1<<i))))|(z<<i))
    assert len(topes)==sum(expected)
    counters=Counter();good=[];missing=[]
    for base in sorted(topes):
        M=sorted((q^base for q in topes),key=lambda q:(q.bit_count(),q))
        H=Counter(q.bit_count() for q in M)
        if H[1]!=3:continue
        counters["simplicial"]+=1
        if any(H[i]!=c for i,c in enumerate(expected)):continue
        counters["match"]+=1
        up=[sum(1<<j for j,y in enumerate(M) if not(x&~y)) for x in M]
        for i,j in combinations(range(len(M)),2):
            U=up[i]&up[j];k=(U&-U).bit_length()-1
            V=U&~up[k]
            if V:
                l=(V&-V).bit_length()-1
                missing.append((base,M[i],M[j],M[k],M[l]));break
        else:good.append(base)
    return dict(counters),good,missing

# Independent exact positive control for sign and gauge conventions.
P=[(0,0),(1,0),(2,0),(0,1),(1,2),(2,1)]
cf=sorted({sum(1<<k for k,(x,y) in enumerate(P) if (x-X)*(v-Y)==(y-Y)*(u-X))
           for (X,Y),(u,v) in combinations(P,2)})
assert orient(cf,len(P),1)[3]

counts=Counter();dims=Counter();details=Counter();surv=[]
for q,(idx,L) in enumerate(covers):
    F=complete(L)
    red,blue,p=255,255<<8,1<<16
    for e in F:
        c=[(e&m).bit_count() for m in (red,blue,p)]
        assert c.count(0)==1 and 1 in c
    assert all(any(e&(1<<i) and (e&(blue if i<8 else red)).bit_count()>=2 for e in F)
               for i in range(16))
    violations=mel(F)
    st,d,cert,models=orient(F)
    counts[(violations==0,st,len(models))]+=1
    dims[d]+=1
    if cert:details[cert]+=1
    if q==0:print("first cover: pair",idx,"rich masks",[e for e in F if e.bit_count()>2],
                  "Melchior violations",violations,"free bits",d,"GP witness",cert,flush=True)
    if models:
        outcomes=[test_bases(F,s) for s in models]
        print("oriented case",idx,"rich masks",L,"status",st,"free sign bits",d,
              "base counts",[(x,len(g),len(f)) for x,g,f in outcomes],flush=True)
        for mi,(x,g,f) in enumerate(outcomes):
            if not g:print("all-base failure",idx,mi,"missing joins",f,flush=True)
        surv.append([idx,L])
print("exact counts (passes all restriction Melchior, sign-solver exit, normalized models):",dict(counts))
print("free dimensions after gauge and parity:",dict(sorted(dims.items())))
print("orbits with orientations",len(surv),"first-fixed-GP witness counts, top six",details.most_common(6))
```
