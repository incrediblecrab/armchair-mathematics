```python
from itertools import product, permutations, combinations, combinations_with_replacement
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import gcd, lcm, prod, comb
from time import monotonic

# Rebuild just the five blocks with a classical kernel, in the same flag-minor basis.
p = 65537
words = [t for h in range(5,0,-1) for t in combinations(range(6),h)]
idx = {w:i for i,w in enumerate(words)}
def canon(w):
    if len(set(w)) < len(w): return -1,0
    return idx[tuple(sorted(w))], (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])

groups = defaultdict(list)
for i,j in combinations_with_replacement(range(len(words)),2):
    a,b = words[i],words[j]
    groups[len(a),len(b),tuple(sorted(a+b))].append((i,j))
rules = {}
for pairs in groups.values():
    def diagonal(ij):
        a,b = (words[k] for k in ij)
        return tuple(tuple(sorted((x,b[h]))) if h<len(b) else (x,) for h,x in enumerate(a))
    std = sorted((ij for ij in pairs if all(x<=y for x,y in zip(*(words[k] for k in ij)))), key=diagonal)
    bad = set(pairs)-set(std)
    if not bad: continue
    eqs = []
    for h,ij in enumerate(std):
        eq = Counter()
        for v in product(*([r,r[::-1]] if len(set(r))==2 else [r] for r in diagonal(ij))):
            i,s = canon(tuple(r[0] for r in v))
            j,t = canon(tuple(r[1] for r in v if len(r)>1))
            if s*t: eq[i,j] += s*t
        assert eq[ij]==1 and not any(eq[k] for k in std[h+1:])
        eqs.append(eq)
    for ij in bad:
        out={}
        for dest,eq in zip(std,eqs):
            z=eq[ij]-sum(x*eq[k] for k,x in out.items())
            if z: out[dest]=z
        rules[ij]=tuple(out.items())

@lru_cache(160000)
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

def below(t):
    return product(*(range(y,x+1) for x,y in zip(t,t[1:])))
def source(lam):
    basis=[]; piv={}
    for u in below(lam):
        if (sum(lam)-sum(u))%3!=2: continue
        for v in below(u):
            if (sum(u)-sum(v))%3!=1: continue
            for btm in below(v):
                c=sum(v)-sum(btm)
                if c%3: continue
                for a in range(btm[1],btm[0]+1):
                    b=sum(btm)-a
                    if a%3 or b%3: continue
                    equal=a==b==c
                    shifts=(0,) if equal else (1,) if a==b else (0,1) if a<b<c else ()
                    if not shifts: continue
                    t=tab(((a,),btm,v,u,lam))
                    for s in shifts:
                        col=project(t,s)
                        if equal:
                            x={k:m%p for k,m in col.items() if m%p}
                            while x:
                                k=min(x); m=x[k]
                                if k not in piv:
                                    iv=pow(m,-1,p)
                                    piv[k]={i:z*iv%p for i,z in x.items()}
                                    break
                                for i,z in piv[k].items():
                                    y=(x.get(i,0)-m*z)%p
                                    if y: x[i]=y
                                    else: x.pop(i,None)
                            if not x: continue
                        basis.append(((t,s),col))
    return sorted(basis,key=lambda e:e[0])

replace=[[canon(tuple(5 if x==j else x for x in w)) if j in w and 5 not in w else (-1,0)
          for w in words] for j in range(5)]
@lru_cache(6000)
def transfers(t):
    cnt=Counter(t); out={}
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
    return [r for u,r in sorted(((u,r) for u,r in rows.items() if r),key=lambda e:(len(e[1]),e[0]))]

def primitive(x):
    g=gcd(*x.values())
    if g>1: return {i:a//g for i,a in x.items()}
    return x
def reduce_at(x,v,k):
    a,b=x[k],v[k]; g=gcd(a,b); a//=g; b//=g
    out={i:b*z for i,z in x.items()}
    for i,z in v.items():
        w=out.get(i,0)-a*z
        if w: out[i]=w
        else: out.pop(i,None)
    return primitive(out)
def exact_closure(lam,D,R,rows):
    # Echelonize [A|B], retaining only equations independent on the A side.
    piv={}; I=[]
    for i,r in enumerate(rows):
        x={k:a for k,(a,b) in r.items() if a}
        x.update({D+k:b for k,(a,b) in r.items() if b})
        while x and (k:=min(x))<D:
            if k not in piv:
                piv[k]=primitive(x); I.append(i); break
            x=reduce_at(x,piv[k],k)
        if len(piv)==R: break
    assert len(piv)==R
    F=sorted(set(range(D))-set(piv))
    equations=[(k,v[k],[(i,a) for i,a in v.items() if k<i<D],
                         [(i-D,b) for i,b in v.items() if i>=D])
               for k,v in sorted(piv.items(),reverse=True)]
    def solve(x,free):
        # A_I y=-B_I x with prescribed free coordinates.
        y=dict(free)
        for k,a,ar,br in equations:
            z=sum(b*x.get(i,0) for i,b in br)+sum(b*y.get(i,0) for i,b in ar)
            if z: y[k]=-Fraction(z,a)
        den=lcm(*(v.denominator for v in y.values()))
        Y={k:int(v*den) for k,v in y.items()}
        for i,r in enumerate(rows):
            residual=sum(a*Y.get(k,0)+den*b*x.get(k,0) for k,(a,b) in r.items())
            if residual: return None,(i,residual,den)
        return primitive(Y),None

    span={}; queue=[]
    def extend(x):
        while x:
            k=min(x)
            if k not in span:
                span[k]=x; queue.append(x); return
            x=reduce_at(x,span[k],k)
    for f in F:
        z,err=solve({},{f:1})
        assert err is None
        extend(z)
    assert len(span)==D-R
    layers=[len(queue)]; examined=0
    while examined<len(queue):
        end=len(queue)
        while examined<end:
            x=queue[examined]; examined+=1
            y,err=solve(x,{})
            if err:
                print("OBSTRUCTION",lam,"vector",examined,"row/residual",err,flush=True)
                return
            extend(y)
        layers.append(len(queue))
    print("EXACT",lam,"rows,cols,R,nullity",len(rows),D,R,len(F),
          "closure dimensions",layers,"free columns",F,flush=True)

t0=monotonic()
for lam,D,R,nr in [((13,1,1,0,0),50,45,187),((12,2,1,0,0),114,110,498),
                    ((11,3,1,0,0),175,174,875),((16,1,1,0,0),105,102,501),
                    ((15,2,1,0,0),256,255,1430)]:
    basis=source(lam); rows=matrix(basis)
    assert (len(basis),len(rows))==(D,nr)
    exact_closure(lam,D,R,rows)
    straight.cache_clear(); transfers.cache_clear()
print("elapsed",round(monotonic()-t0,2))
```
