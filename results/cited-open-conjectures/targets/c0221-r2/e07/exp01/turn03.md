```python
from itertools import product, permutations, combinations, combinations_with_replacement, groupby
from functools import lru_cache as cache
from collections import defaultdict, Counter
from math import prod, comb, gcd
from time import monotonic
import gc

P = 65537
start = monotonic()
def parts(n,k,cap):
    if not n:
        yield (0,)*k
    elif k:
        for i in range(min(n,cap),0,-1):
            for t in parts(n-i,k-1,i):
                yield (i,)+t

@cache(None)
def below(t):
    return tuple(product(*(range(y,x+1) for x,y in zip(t,t[1:]))))
@cache(None)
def low(v):
    return tuple(((x,),b,v) for b in below(v) if (sum(v)-sum(b))%3==0
                 for x in range(b[1],b[0]+1,1) if x%3==(sum(b)-x)%3==0)
@cache(None)
def mul(v):
    e=tuple((a+2-i)%3 for i,a in enumerate(v))
    tr=0 if sum(v)%9 or len(set(e))<3 else (-1)**sum(x<y for i,x in enumerate(e) for y in e[i+1:])
    d,r=divmod(len(low(v))-tr,3)
    assert not r
    return d

words=[t for k in range(5,0,-1) for t in combinations(range(6),k)]
idx={t:i for i,t in enumerate(words)}
def canon(t):
    if len(set(t))!=len(t): return -1,0
    return idx[tuple(sorted(t))],(-1)**sum(a>b for i,a in enumerate(t) for b in t[i+1:])
groups=defaultdict(list)
for i,j in combinations_with_replacement(range(len(words)),2):
    a,b=words[i],words[j]
    groups[len(a),len(b),tuple(sorted(a+b))].append((i,j))
rules={}
for pairs in groups.values():
    def diagonal(ij):
        a,b=(words[k] for k in ij)
        return tuple(tuple(sorted((x,b[h]))) if h<len(b) else (x,) for h,x in enumerate(a))
    std=sorted((ij for ij in pairs if all(a<=b for a,b in zip(*(words[i] for i in ij)))),key=diagonal)
    bad=set(pairs)-set(std)
    if not bad: continue
    eqs=[]
    for h,ij in enumerate(std):
        eq=Counter()
        for v in product(*([r,r[::-1]] if len(set(r))==2 else [r] for r in diagonal(ij))):
            i,s=canon(tuple(r[0] for r in v)); j,t=canon(tuple(r[1] for r in v if len(r)>1))
            if s*t: eq[i,j]+=s*t
        assert eq[ij]==1 and not any(eq[k] for k in std[h+1:])
        eqs.append(eq)
    for ij in bad:
        out={}
        for dest,eq in zip(std,eqs):
            z=eq[ij]-sum(x*eq[k] for k,x in out.items())
            if z: out[dest]=z
        assert out and all(k[0]<ij[0] for k in out)
        rules[ij]=tuple(out.items())

@cache(160000)
def straight(t):
    for h in range(1,len(t)):
        rel=rules.get((t[h-1],t[h]))
        if rel:
            pre=t[:h-1]+t[h+1:]; out=defaultdict(int)
            for pair,c in rel:
                for v,m in straight(tuple(sorted(pre+pair))): out[v]+=c*m
            return tuple((v,m) for v,m in out.items() if m)
    return ((t,1),)

gs=[tuple(g)+(3,4,5) for g in permutations(range(3))]
pm=[[canon(tuple(g[k] for k in w)) for w in words] for g in gs]
def project(t,s):
    out=defaultdict(int)
    for g in gs:
        m=pm[gs.index(tuple(g[k] for k in gs[s]))]
        v=[m[k] for k in t]
        a=(2 if g[2]==2 else -1)*prod(j for i,j in v)
        for u,c in straight(tuple(sorted(i for i,j in v))): out[u]+=c*a
    return {u:c for u,c in out.items() if c}
def tab(gt):
    cols=[[] for _ in range(gt[-1][0])]
    for k,row in enumerate(gt):
        for i,(old,new) in enumerate(zip((gt[k-1] if k else ())+(0,),row)):
            for j in range(old,new): cols[j].append(k)
    return tuple(idx[tuple(c)] for c in cols)

def pivot_mod(x,piv):
    x={k:a%P for k,a in x.items() if a%P}
    while x:
        k=min(x); a=x[k]
        if k not in piv:
            inv=pow(a,-1,P)
            piv[k]={i:v*inv%P for i,v in x.items()}
            return k,a
        for i,b in piv[k].items():
            val=(x.get(i,0)-a*b)%P
            if val: x[i]=val
            else: x.pop(i,None)
    return None

def source(lam):
    D=0; basis=[]; piv={}
    for u in below(lam):
        if (sum(lam)-sum(u))%3!=2: continue
        for v in below(u):
            if (sum(u)-sum(v))%3!=1: continue
            D+=mul(v)
            for gt in low(v):
                a=gt[0][0]; b=sum(gt[1])-a; c=sum(v)-a-b
                equal=a==b==c
                shifts=(0,) if equal else (1,) if a==b else (0,1) if a<b<c else ()
                if not shifts: continue
                t=tab(gt+(u,lam))
                for s in shifts:
                    col=project(t,s)
                    if equal and pivot_mod(col,piv) is None: continue
                    basis.append(((t,s),col))
    assert len(basis)==D,(lam,D,len(basis))
    return sorted(basis,key=lambda e:e[0])

replace=[[canon(tuple(5 if x==j else x for x in w)) if j in w and 5 not in w else (-1,0)
          for w in words] for j in range(5)]
@cache(6000)
def transfers(t):
    cnt=Counter(t)
    out={}
    for j in range(5):
        rm=replace[j]; move=[(i,n,*rm[i]) for i,n in cnt.items() if rm[i][1]]
        w=sum(n for i,n,h,s in move)
        if w<3: continue
        fixed=tuple(i for i in t if not rm[i][1])
        choices=[[(k,(i,)*(n-k)+(h,)*k,comb(n,k)*s**k) for k in range(n+1)]
                 for i,n,h,s in move]
        for choice in product(*choices):
            d=sum(k for k,_,_ in choice)
            if not d or d%3: continue
            term=tuple(sorted(fixed+sum((tt for _,tt,_ in choice),())))
            c=prod(a for _,_,a in choice)
            for u,z in straight(term):
                A,B=out.get(u,(0,0)); out[u]=A+c*z,B+(w-d)*c*z
    return tuple((u,A,B) for u,(A,B) in out.items() if A or B)
def matrix(basis):
    rows=defaultdict(dict)
    for h,(_,col) in enumerate(basis):
        for t,c in col.items():
            for u,A,B in transfers(t):
                x,y=rows[u].get(h,(0,0)); rows[u][h]=x+c*A,y+c*B
    rows={u:{k:z for k,z in r.items() if any(z)} for u,r in rows.items()}
    return sorted(((u,r) for u,r in rows.items() if r),key=lambda e:(len(e[1]),e[0]))
def rankmod(rows,D,q):
    piv={}; I=[]; J=[]; det=1
    for i,(_,r) in enumerate(rows):
        v=pivot_mod({k:a+q*b for k,(a,b) in r.items()},piv)
        if v:
            k,d=v; I.append(i); J.append(k); det=det*d%P
            if len(I)==D: break
    return len(I),det,I,J
def rankQ(rows):
    piv={}
    for _,r in rows:
        x={k:a for k,(a,b) in r.items() if a}
        while x:
            k=min(x); a=x[k]
            if k not in piv:
                g=gcd(*x.values()); piv[k]={i:v//g for i,v in x.items()}
                break
            v=piv[k]; b=v[k]; g=gcd(a,b); a//=g; b//=g
            x={i:z*b for i,z in x.items()}
            for i,z in v.items():
                m=x.get(i,0)-a*z
                if m: x[i]=m
                else: x.pop(i,None)
            if x:
                g=gcd(*x.values())
                if g>1: x={i:z//g for i,z in x.items()}
    return len(piv)

print("rules",len(rules),flush=True)
for N in (15,18):
    count=nonempty=cols=ranks=0; minors=1
    for lam in (l for l in parts(N,5,N) if l[2]):
        basis=source(lam); D=len(basis); rows=matrix(basis)
        R,det,I,J=rankmod(rows,D,0)
        if R<D:
            exact=rankQ(rows)
            print("classical kernel",lam,"rows,cols,Rmod,Rexact,minor",len(rows),D,R,exact,det,
                  "screens",[(q,)+rankmod(rows,D,q)[:2] for q in (1,2)],flush=True)
            for q in (1,2):
                rr,dd,ii,jj=rankmod(rows,D,q)
                if rr>exact:
                    from sympy.polys.matrices import DomainMatrix
                    from sympy import Matrix
                    ii=ii[:exact+1]; jj=jj[:exact+1]
                    small=[[sum(z*t for z,t in zip(rows[i][1].get(j,(0,0)),(1,q)))%P for j in jj] for i in ii]
                    dd=int(Matrix(small).to_DM().det())%P
                    print("WITNESS",q,ii,jj,dd,"cols", [b[0] for b in basis],"row keys",[rows[i][0] for i in ii],flush=True)
                    raise SystemExit
            R=exact
        count+=1;nonempty+=bool(D);cols+=D;ranks+=R;minors=minors*det%P
        if count%10==0 or monotonic()-start>265:
            print("progress",N,count,lam,nonempty,cols,ranks,minors,round(monotonic()-start,1),flush=True)
        transfers.cache_clear();straight.cache_clear()
        if monotonic()-start>265: raise SystemExit
    print("TOTAL",N,count,nonempty,cols,ranks,minors,round(monotonic()-start,1),flush=True)
```
