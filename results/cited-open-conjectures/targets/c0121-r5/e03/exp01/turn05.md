```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic

# Uniform support test for both flip powers, not just for the tilted limits.
# A window meeting two rows contains a rectangle spanned by one point
# from each. Test that rectangle against the row just after the left row.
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

def enc(v):
    return sum(a<<(8*i) for i,a in enumerate(v))

def dec(k,n):
    out=[]
    for _ in range(n):
        a=(k+128)%256-128
        out.append(a); k=(k-a)//256
    assert k==0
    return tuple(out)

def mul(A,F):
    O={}
    for x,a in A.items():
        for y,b in F.items():
            z=x+y
            O[z]=O.get(z,0)+a*b
    return O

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
def shape(row):
    x0=min(z%64 for z in row)
    y0=min(z//64 for z in row)
    S=tuple((z%64-x0,z//64-y0) for z in row)
    return x0,y0,max(x for x,y in S),max(y for x,y in S),S

@lru_cache(240000)
def missed(L,C,R,cx,cy,rx,ry):
    C=tuple((x+cx,y+cy) for x,y in C)
    R=tuple((x+rx,y+ry) for x,y in R)
    for x,y in L:
        for u,v in R:
            x0,x1=sorted((x,u))
            y0,y1=sorted((y,v))
            if not any(x0<=i<=x1 and y0<=j<=y1 for i,j in C):
                return (x,y),(u,v)

class Gap(Exception):
    pass

def analyze(T,P,U,V,v,w,F,i,j,stats):
    n=len(T); det=v[i]*w[j]-v[j]*w[i]
    def split(x):
        s=(x[i]*w[j]-x[j]*w[i])//det
        h=(v[i]*x[j]-v[j]*x[i])//det
        r=tuple(a-s*b-h*c for a,b,c in zip(x,v,w))
        assert not r[i] and not r[j]
        return r,s,h
    steps=[split(tuple(int(k==a) for k in range(n))) for a in range(n)]
    factors={}; offsets={}
    for f in F:
        D=[split(x) for x in P[f]]
        s0=min(s for r,s,h in D); h0=min(h for r,s,h in D)
        assert depth*max(s-s0 for r,s,h in D)<64
        assert depth*max(h-h0 for r,s,h in D)<64
        assert depth*max(max(map(abs,r)) for r,s,h in D)+6<128
        factors[f]=tuple((enc(r)<<12)+64*(h-h0)+s-s0 for r,s,h in D)
        offsets[f]=(s0,h0)

    def visit(word,allowed,A):
        stats["Q"]+=1
        raw={}
        for z in A:
            raw.setdefault(z>>12,[]).append(z%4096)
        rows={r:shape(tuple(sorted(row))) for r,row in raw.items()}
        for axis,(d,p,q) in enumerate(steps):
            g=enc(d)
            def test(r,m,kind):
                a,b,_,_,L=rows[r]
                c,e,_,_,C=rows[r+g]
                h,k,_,_,R=rows[r+m*g]
                fail=missed(L,C,R,c-p-a,e-q-b,h-m*p-a,k-m*q-b)
                stats[kind+"_endpoint_tests"]+=1
                if fail is not None:
                    (x,y),(u,t)=fail
                    a+=sum(offsets[f][0] for f in word)
                    b+=sum(offsets[f][1] for f in word)
                    H=max(x,u)+a; K=max(y,t)+b
                    D=abs(x-u); E=abs(y-t)
                    left=tuple(z+H*s+K*h for z,s,h in zip(dec(r,n),v,w))
                    ua=min(P[U]); va=min(P[V])
                    left=tuple(z+D*t+E*h for z,t,h in zip(left,ua,va))
                    raise Gap(dict(T=T,U=U,V=V,D=D,E=E,Q=word,axis=axis+1,
                                   occupied_left=left,absent_step=1,occupied_step=m))
            if g:
                starts=[r for r in rows if r-g not in rows]
                u=next(i for i,x in enumerate(d) if x)
                seen=set()
                for r in starts:
                    x=dec(r,n)
                    m=x[u]//d[u]
                    line=r-m*g
                    assert line not in seen,("projected support gap",T,U,V,word,axis)
                    seen.add(line)
                    end=r
                    while end in rows:
                        end+=g
                    length=(end-r)//g
                    for a in range(length-2):
                        for m in range(2,length-a):
                            test(r+a*g,m,"nongeometric")
                stats["nongeometric_lines"]+=len(starts)
            else:
                assert p or q
                for r,(_,_,ws,wh,_) in rows.items():
                    bound=max((ws+abs(p)-1)//abs(p) if p else 0,
                              (wh+abs(q)-1)//abs(q) if q else 0)
                    # For m >= bound+1, the translate of the left endpoint
                    # by -(p,q) lies inside every spanning rectangle.
                    for m in range(2,bound+1):
                        test(r,m,"geometric")
                stats["geometric_lines"]+=len(rows)
        if len(word)<depth:
            for k,f in enumerate(allowed):
                visit(word+(f,),tuple(x for x in allowed[k:] if not cross(x,f)),
                      {x+y for x in A for y in factors[f]})
    visit((),F,{0})

def run():
    for n in (5,6):
        N=n+3; stats=Counter()
        seeds=sorted({canon(T,N) for T in triang(0,N-1)})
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
                analyze(T,P,U,V,v,w,F,i,j,stats)
                stats["pairs"]+=1
            if (si+1)%5==0:
                print("progress",n,si+1,"pairs",stats["pairs"],
                      "seconds",round(monotonic()-start,1),flush=True)
            if monotonic()-start>235:
                print("Stopped after",n,si+1,dict(stats),flush=True)
                return
        print("COMPLETE",n,dict(stats),"cache",missed.cache_info(),flush=True)
try:
    run()
except Gap as exc:
    print("FINITE SUPPORT-GAP CANDIDATE:",exc.args[0],flush=True)
```
