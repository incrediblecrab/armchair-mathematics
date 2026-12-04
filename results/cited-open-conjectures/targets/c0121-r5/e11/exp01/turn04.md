```python
from itertools import combinations
from functools import cache, lru_cache
from collections import defaultdict, Counter
from math import comb, gcd
from time import monotonic

def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

edges=list(combinations(range(7),2))
diag=[e for e in edges if e[1]-e[0] not in (1,6)]
ts=[t for t in combinations(diag,4) if not any(cross(a,b) for a,b in combinations(t,2))]
assert len(ts)==42
def refl(t):
    return tuple(sorted((6-b,6-a) for a,b in t))
marks=[(t,u) for t in ts for u in range(1,6) if (t,u)<=(refl(t),6-u)]
def orbit(t,u): return 1+int((t,u)!=(refl(t),6-u))

unit=[256**i for i in range(4)]
bias=128*sum(unit)
def coord(e,j): return ((e+bias)//unit[j])%256-128
def unpack(e): return tuple(coord(e,j) for j in range(4))
one={0:1}
def mul(P,Q):
    if len(Q)>len(P): P,Q=Q,P
    out=defaultdict(int)
    for a,c in P.items():
        for b,d in Q.items(): out[a+b]+=c*d
    return dict(out)

@cache
def chart(t):
    @cache
    def p(i,j):
        if i>j: return p(j,i)
        if (i,j) not in diag: return one
        if (i,j) in t: return {unit[t.index((i,j))]:1}
        a,b=next(f for f in t if cross((i,j),f))
        f=mul(p(i,a),p(j,b)); g=mul(p(i,b),p(j,a))
        for e,v in g.items(): f[e]=f.get(e,0)+v
        return {e-unit[t.index((a,b))]:v for e,v in f.items()}
    for a,b,c,d in combinations(range(7),4):
        x=mul(p(a,b),p(c,d)); y=mul(p(a,d),p(b,c))
        for e,v in y.items(): x[e]=x.get(e,0)+v
        assert x==mul(p(a,c),p(b,d))
    assert max(abs(z) for i,j in edges for e in p(i,j) for z in unpack(e))<=2
    return {f:p(*f) for f in edges}

def residuals(t,u,E):
    fs=[f for f in diag if f not in t and not f[0]<u<f[1]]
    P=chart(t)
    def visit(prev,prod,i):
        yield prev,prod
        if len(prev)<E:
            for h in range(i,len(fs)):
                f=fs[h]
                if not any(cross(f,g) for g in prev):
                    yield from visit(prev+(f,),mul(prod,P[f]),h)
    return visit((),one,0)

@lru_cache(maxsize=65536)
def trim(x):
    a=next((k for k,v in enumerate(x) if v),len(x))
    b=next((k for k,v in enumerate(reversed(x)) if v),len(x))
    return a,x[a:len(x)-b]

@lru_cache(maxsize=65536)
def regular(x):
    return all(x) and all(c*c>=l*r for l,c,r in zip(x,x[1:],x[2:]))

@lru_cache(maxsize=131072)
def prefix(l,c,r):
    n=len(l)
    for t in range(2*n-1):
        acc=0
        for i in range(t//2,max(-1,t-n),-1):
            j=t-i
            z=c[i]*c[j]-l[i]*r[j]
            if j!=i: z+=c[i]*c[j]-l[j]*r[i]
            acc+=z
            if acc<0: return (t,i,acc)
    return None

@lru_cache(maxsize=65536)
def norm(x):
    g=gcd(*x)
    return tuple(v//g for v in x) if g>1 else x

@lru_cache(maxsize=131072)
def trip(l,c,r):
    a=min(trim(x)[0] for x in (l,c,r) if any(x))
    b=max(trim(x)[0]+len(trim(x)[1]) for x in (l,c,r) if any(x))
    l,c,r=(x[a:b] for x in (l,c,r))
    if r<l: l,r=r,l
    g=gcd(gcd(*l),gcd(*c),gcd(*r))
    if g>1: l,c,r=(tuple(v//g for v in x) for x in (l,c,r))
    return prefix(l,c,r) is not None

@lru_cache(maxsize=65536)
def gap(a):
    prev=None
    for col in zip(*a):
        pos=[q for q,v in enumerate(col) if v]
        if not pos: continue
        lo,hi=pos[0],pos[-1]
        if len(pos)!=hi-lo+1: return True
        if prev is not None and (hi<prev[0]-1 or lo>prev[1]+1): return True
        prev=(lo,hi)
    return False

def run(D,E,seconds):
    start=monotonic()
    W=tuple(comb(D,i) for i in range(D+1)); z=(0,)*(D+1)
    count=Counter(); ex={}
    ordered=sorted(marks,key=lambda tu:(-sum(len(chart(tu[0])[e]) for e in ((0,tu[1]),(tu[1],6))),tu))
    for t,u in ordered:
        if monotonic()-start>seconds: break
        P=chart(t); m=orbit(t,u)
        dirs=[j for j,(a,b) in enumerate(t) if (a+b)%2]
        up=[one]; vp=[one]
        for k in range(D):
            up.append(mul(up[-1],P[0,u])); vp.append(mul(vp[-1],P[u,6]))
        H=[mul(up[k],vp[D-k]) for k in range(D+1)]
        for L,F in residuals(t,u,E):
            count["labelled_side_cases"]+=m
            col={}
            for k,h in enumerate(H):
                for e,v in mul(F,h).items():
                    if e not in col: col[e]=[0]*(D+1)
                    col[e][k]=v
            col={e:tuple(v) for e,v in col.items()}
            for e,x in col.items():
                if not regular(trim(norm(x))[1]):
                    count["bad_B"]+=m
                    ex.setdefault("B",(t,u,L,unpack(e),x))
            count["B_profiles_with_multiplicity"]+=m*len(col)
            for j in dirs:
                lines=defaultdict(dict)
                for e,row in col.items():
                    q=coord(e,j); lines[e-q*unit[j]][q]=row
                for e,line in lines.items():
                    lo,hi=min(line),max(line)
                    if hi-lo<2: continue
                    a=tuple(line.get(q,z) for q in range(lo,hi+1))
                    count["rows_span_ge_2"]+=m
                    if gap(a):
                        count["bad_support"]+=m
                        ex.setdefault("support",(t,u,L,j,unpack(e),lo,a))
                    count["triples"]+=m*(hi-lo-1)
                    for h,(l,c,r) in enumerate(zip(a,a[1:],a[2:])):
                        if not any(l) or not any(r): continue
                        if trip(l,c,r):
                            count["bad_raw_prefix"]+=m
                            ex.setdefault("raw",(t,u,L,j,unpack(e),lo+h,l,c,r))
                            b=tuple(tuple(v*w for v,w in zip(x,W)) for x in (l,c,r))
                            if trip(*b):
                                count["bad_weighted_prefix"]+=m
                                ex.setdefault("weighted",(t,u,L,j,unpack(e),lo+h,l,c,r))
        count["labelled_seed_endpoint_marks"]+=m
    print("D,E",D,E,"elapsed",round(monotonic()-start,1),"counts",dict(count),"first witnesses",ex,flush=True)

for d,e,sec in [(5,4,125),(4,5,85),(8,3,58)]:
    run(d,e,sec)
```
