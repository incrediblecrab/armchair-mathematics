```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
from time import monotonic

# Strengthen the tilt test: keep the actual two binomial kernels, including
# their finite-support edges. A negative rectangle sum is NOT a counterexample.
start = monotonic()
depth = 5

def edge(a,b):
    return min(a,b),max(a,b)

def cross(e,f):
    a,b=e; c,d=f
    return a<c<b<d or c<a<d<b

@lru_cache(None)
def triang(a,b):
    if b-a<2:
        return ((),)
    return tuple(tuple(sorted(L+R+((a,k),)*(k>a+1)+((k,b),)*(b>k+1)))
                 for k in range(a+1,b) for L in triang(a,k) for R in triang(k,b))

def canon(T,N):
    return min(tuple(sorted(edge((u+d*a)%N,(u+d*b)%N) for a,b in T))
               for u in range(N) for d in (-1,1))

def mul(A,F):
    O={}
    for x,a in A.items():
        for y,b in F.items():
            z=x+y
            O[z]=O.get(z,0)+a*b
    return O

def enc(v):
    return sum(a<<(8*i) for i,a in enumerate(v))

def dec(x,n):
    v=[]
    for _ in range(n):
        k=(x+128)%256-128
        v.append(k); x=(x-k)//256
    assert x==0
    return tuple(v)

def ptolemy(T):
    n=len(T); N=n+3
    @lru_cache(None)
    def P(p):
        a,b=p
        if b-a in (1,N-1):
            return {0:1}
        if p in T:
            return {1<<(8*T.index(p)):1}
        k=next(i for i,e in enumerate(T) if cross(e,p))
        c,d=T[k]
        A=mul(P(edge(a,c)),P(edge(b,d)))
        for x,v in mul(P(edge(a,d)),P(edge(b,c))).items():
            A[x]=A.get(x,0)+v
        return {x-(1<<(8*k)):v for x,v in A.items()}
    return {p:{dec(x,n):a for x,a in P(p).items()} for p in combinations(range(N),2)
            if p[1]-p[0] not in (1,N-1)}

@lru_cache(120000)
def rectangles(L,C,R,ls,lh,rs,rh,cf,lf):
    # L,C,R are translated primitive rows; the center anchor is (0,0).
    # Group by the sum of the two indices, then prefix-sum in both
    # absolute differences. Binomial pair weights decrease separately
    # in those differences at fixed sums.
    groups={}
    for A,F,as_,ah,bs,bh,mult in (
            (C,C,0,0,0,0,cf),(L,R,ls,lh,rs,rh,-lf)):
        for s,h,a in A:
            x,y=s+as_,h+ah
            for t,k,b in F:
                u,v=t+bs,k+bh
                G=groups.setdefault((x+u,y+v),{})
                pos=(abs(x-u),abs(y-v))
                G[pos]=G.get(pos,0)+mult*a*b
    for nm,G in groups.items():
        if all(a>=0 for a in G.values()):
            continue
        xs=sorted({x for x,y in G})
        ys=sorted({y for x,y in G})
        running=[0]*len(ys)
        for x in xs:
            acc=0
            for j,y in enumerate(ys):
                running[j]+=G.get((x,y),0)
                acc+=running[j]
                if acc<0:
                    return nm,(x,y),acc
    return None

@lru_cache(60000)
def primitive(row):
    # s,h are packed nonnegative 6-bit coordinates in the actual product.
    u=row[0][0]; s,h=u%64,u//64
    d=gcd(*(a for z,a in row))
    return s,h,d,tuple((z%64-s,z//64-h,a//d) for z,a in row)

def analyze(T,P,U,V,v,w,F,i,j,stats,examples):
    n=len(T); det=v[i]*w[j]-v[j]*w[i]
    def split(x):
        s=(x[i]*w[j]-x[j]*w[i])//det
        h=(v[i]*x[j]-v[j]*x[i])//det
        r=tuple(a-s*b-h*c for a,b,c in zip(x,v,w))
        assert not r[i] and not r[j]
        return r,s,h
    steps=[split(tuple(int(k==a) for k in range(n))) for a in range(n)]
    factors={}
    for f in F:
        D=[(*split(x),a) for x,a in P[f].items()]
        s0=min(s for r,s,h,a in D); h0=min(h for r,s,h,a in D)
        assert depth*max(s-s0 for r,s,h,a in D)<64
        assert depth*max(h-h0 for r,s,h,a in D)<64
        assert depth*max(max(map(abs,r)) for r,s,h,a in D)+6<128
        factors[f]={(enc(r)<<12)+64*(h-h0)+s-s0:a for r,s,h,a in D}
    def visit(word,allowed,A):
        stats["Q"]+=1
        raw=defaultdict(list)
        for z,a in A.items():
            raw[z>>12].append((z%4096,a))
        rows={r:primitive(tuple(sorted(row))) for r,row in raw.items()}
        for axis,(d,p,q) in enumerate(steps):
            g=enc(d)
            for r,(sl,hl,al,L) in rows.items():
                right=rows.get(r+2*g)
                if right is None:
                    continue
                sr,hr,ar,R=right
                center=rows.get(r+g)
                assert center is not None,("absent center",T,U,V,word,axis,r)
                sc,hc,ac,C=center
                cf,lf=ac*ac,al*ar
                common=gcd(cf,lf)
                fail=rectangles(L,C,R,sl+p-sc,hl+q-hc,sr-p-sc,hr-q-hc,
                                cf//common,lf//common)
                typ="geometric" if not g else "nongeometric"
                stats[typ+"_classes"]+=1
                if fail is not None:
                    stats[typ+"_inconclusive"]+=1
                    if typ not in examples:
                        examples[typ]=(T,U,V,word,axis+1,dec(r+g,n),
                                       (p,q),L,C,R,
                                       (sl+p-sc,hl+q-hc,sr-p-sc,hr-q-hc),
                                       (cf//common,lf//common),fail)
        if len(word)<depth:
            for k,f in enumerate(allowed):
                visit(word+(f,),tuple(x for x in allowed[k:] if not cross(x,f)),
                      mul(A,factors[f]))
    visit((),F,{0:1})

def run():
    for n in (5,6):
        N=n+3
        seeds=sorted({canon(T,N) for T in triang(0,N-1)})
        stats=Counter(); examples={}
        for si,T in enumerate(seeds):
            P=ptolemy(T)
            flips=[next(p for p in P if p not in T and
                        [k for k,e in enumerate(T) if cross(e,p)]==[a]) for a in range(n)]
            def sh(p):
                x,y=sorted(P[p])
                return tuple(b-a for a,b in zip(x,y))
            for U,V in combinations(flips,2):
                v,w=sh(U),sh(V)
                if cross(U,V) or not any(a*b for a,b in zip(v,w)):
                    continue
                minors=[(v[i]*w[j]-v[j]*w[i],i,j) for i,j in combinations(range(n),2)]
                if not any(d for d,i,j in minors):
                    continue
                i,j=next((i,j) for d,i,j in minors if abs(d)==1)
                F=tuple(p for p in P if p not in T and p not in (U,V)
                        and not cross(p,U) and not cross(p,V))
                analyze(T,P,U,V,v,w,F,i,j,stats,examples)
                stats["pairs"]+=1
            if (si+1)%5==0:
                print("progress",n,si+1,dict(stats),round(monotonic()-start,1),flush=True)
            if monotonic()-start>235:
                print("Stopped after",n,si+1,dict(stats),"examples",examples,flush=True)
                return
        print("COMPLETE",n,dict(stats),"inconclusive examples",examples,
              "cache",rectangles.cache_info(),flush=True)
run()
```
