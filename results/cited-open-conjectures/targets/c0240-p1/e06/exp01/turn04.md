```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
import time, json, zlib, base64

start=time.monotonic()
Ts=[(0,p) for p in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]]
Ts += [(3,(3,1,1)),(3,(2,2,1)),(4,(2,1,1)),(5,(1,1,1))]
I=((1,0,0),(0,1,0),(0,0,1))
def forms(T):
    m,p=T
    if not m:
        return [((j,int(b==1),int(b==2)),0) for b,k in enumerate(p) for j in range(k)]
    return [((0,0,0),j) for j in range(m)]+[(I[b],j) for b,k in enumerate(p) for j in range(k)]
def dot(a,b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b):
    return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]
def prim(v):
    g=gcd(*v)
    if next(x for x in v if x)<0: g=-g
    return tuple(x//g for x in v)
def arrangement(F,m,k):
    sums={(tuple(map(sum,zip(*(F[i][0] for i in ix)))),sum(F[i][1] for i in ix)%m)
          for ix in combinations_with_replacement(range(8),k)}
    eq=set()
    for (a,A),(b,B) in combinations(sums,2):
        v=tuple(x-y for x,y in zip(a,b))
        if not any(v): continue
        if next(x for x in v if x)<0:
            v=tuple(-x for x in v); C=(A-B)%m
        else: C=(B-A)%m
        eq.add((v,C))
    planes=defaultdict(int)
    for i,(v,C) in enumerate(sorted(eq)):
        g=gcd(*v); d=tuple(x//g for x in v); q=m*g
        for j in range(g):
            p=C+j*m; h=gcd(p,q)
            planes[d,p//h,q//h] |= 1<<i
    return dict(planes)
@lru_cache(None)
def bez(a,b):
    if not b: return abs(a), (1 if a>=0 else -1), 0
    g,x,y=bez(b,a%b)
    return g,y,x-(a//b)*y
@lru_cache(None)
def frame(a):
    A,B,C=a; g,x,y=bez(A,B)
    if not g: return (0,0,C),(1,0,0),(0,1,0)
    h,r,t=bez(g,C); assert h==1
    return (r*x,r*y,t),(-B//g,A//g,0),(-C*x,-C*y,g)
def norm(Q,X,Y,Z):
    g=gcd(Q,X,Y,Z)
    return Q//g,(X%Q)//g,(Y%Q)//g,(Z%Q)//g
def planechart(P):
    a,p,q=P; u,v,w=frame(a)
    return (*norm(q,*(p*x for x in u)),(v,w))
def lines(P,R):
    a,p,q=P; b,r,h=R; c=cross(a,b)
    if not any(c): return
    d=prim(c); e=frame(d)[0]; u,v,w=frame(a)
    g,X,Y=bez(dot(b,v),dot(b,w)); L=lcm(q,h)
    U=tuple(p*(L//q)*x for x in u)
    V=tuple(X*x+Y*y for x,y in zip(v,w))
    C=r*(L//h)-dot(b,U)
    for j in range(g):
        O=tuple(g*x+(C+j*L)*y for x,y in zip(U,V)); off=dot(e,O)
        yield (*norm(L*g,*(x-off*y for x,y in zip(O,d))),(d,))
def cuts(line,P,slope):
    q,X,Y,Z,(d,)=line; a,p,h=P
    L=lcm(q,h); g=abs(slope); Q=L*g
    C=(p*(L//h)-dot(a,(X,Y,Z))*(L//q))*(1 if slope>0 else -1)
    X=X*(Q//q)+C*d[0]; Y=Y*(Q//q)+C*d[1]; Z=Z*(Q//q)+C*d[2]
    dx,dy,dz=(L*x for x in d)
    for j in range(g):
        yield norm(Q,X,Y,Z)
        X+=dx; Y+=dy; Z+=dz
def contains(P,q,O):
    a,p,h=P
    return (dot(a,O)*h-p*q)%(q*h)==0
def model(F,m0,C):
    q,X,Y,Z,axes=C; O=(X,Y,Z); m=m0 or 1
    L=lcm(q,m)
    rows=[tuple(dot(a,v) for v in axes) for a,b in F]
    K=1+6*max([1]+[abs(x) for r in rows for x in r]+[abs(v[0]) for v in axes])
    def val(a,c,row):
        z=dot(a,O)*(L//q)+c*(L//m)
        for x in row: z=z*K+x
        return z
    n=L*K**len(axes)
    D=tuple(val(a,b,r)%n for (a,b),r in zip(F,rows))
    s=n//m if m0 else val(I[0],0,tuple(v[0] for v in axes))%n
    g=gcd(n,s,*D)
    return n//g,tuple(x//g for x in D),s//g

SUB=[sum(1<<j for j in range(256) if j&i==j) for i in range(256)]
def anchors(n,D,s):
    if len(set(D))!=8 or not 2*s%n: return []
    delta=[[(x-y)%n for y in D] for x in D]
    shifts={}
    for i,row in enumerate(delta):
        for v in row: shifts[v]=shifts.get(v,0)|(1<<i)
    if shifts[s].bit_count()<6 and not any(v not in (0,s,n-s) and w.bit_count()>=5
                                           for v,w in shifts.items()): return []
    ids={v:1<<j for j,v in enumerate(shifts)}
    rows=[sum(ids[v] for v in row) for row in delta]
    P=[(1<<len(ids))-1]*256; K=[8]*256
    for H in range(1,256):
        b=H&-H; P[H]=P[H^b]&rows[b.bit_length()-1]; K[H]=P[H].bit_count()
    eligible={}
    for k in set(K)-{1}:
        E=sum(1<<h for h,c in enumerate(K) if c>=k)
        if k*E.bit_count()>=257: eligible[k]=E
    if not eligible: return []
    seen=set(); keep=[]
    for H in range(1,256):
        k=K[H]
        if k not in eligible: continue
        i=(H&-H).bit_length()-1
        J=tuple(j for j,v in enumerate(delta[i]) if P[H]&ids[v])
        if J in seen: continue
        seen.add(J)
        total=0
        for index,j in enumerate(J):
            old=0
            for b in J[:index]: old|=SUB[shifts[delta[j][b]]]
            total+=(eligible[k]&~old).bit_count()
        if total>=257: keep.append(J)
    return keep

def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x-=b
def core(n,D,Js):
    pts=sorted({(x-y)%n for x in D for y in D})
    ix={x:1<<i for i,x in enumerate(pts)}
    shifts=sorted({(x-y)%n for x in pts for y in D})
    sid={v:1<<i for i,v in enumerate(shifts)}
    full=(1<<len(shifts))-1
    row={x:sum(sid[(x-y)%n] for y in D) for x in pts}
    holes={}
    for y in D:
        L=[(0,full)]
        for x in D:
            z=(x-y)%n
            L += [(h|ix[z],p&row[z]) for h,p in L]
        holes.update(L)
    groups=defaultdict(int)
    for i,p in enumerate(holes.values()): groups[p]|=1<<i
    byshift=[0]*len(shifts)
    for p,h in groups.items():
        for i in bits(p): byshift[i]|=h
    def neighbors(p):
        z=0
        for i in bits(p): z|=byshift[i]
        return z
    adj={p:neighbors(p) for p in groups}
    rem=[]
    for J in Js:
        M=sum(sid[-D[j]%n] for j in J); k=len(J)
        W={p:h for p,h in groups.items() if p&M and p.bit_count()>=k}
        live=sum(W.values())
        while live.bit_count()>=257:
            W2={p:h for p,h in W.items() if (adj[p]&live).bit_count()>=257}
            if len(W2)==len(W):
                rem.append((J,len(W),live.bit_count()))
                break
            W=W2; live=sum(W.values())
    return rem

out=[]; total=Counter()
for T in Ts:
    m=T[0] or 1; F=forms(T)
    P2=arrangement(F,m,2); P3=arrangement(F,m,3)
    assert P2.keys()<=P3.keys()
    L2={l for a,b in combinations(P2,2) for l in lines(a,b)}
    def test(C): return anchors(*model(F,T[0],C))
    assert not test((1,0,0,0,I))
    goodplanes=[p for p in P2 if test(planechart(p))]
    goodlines={l for l in L2 if test(l)}
    newlines={l for p in goodplanes for r in P3 for l in lines(p,r)}-L2
    reps={}; count=Counter()
    for p in goodplanes:
        reps.setdefault(P3[p],planechart(p)); count["generic planes"]+=1
    for line in goodlines|newlines:
        q,X,Y,Z,(d,)=line; base=0; exc={}; boundary=set()
        for P,w in P3.items():
            a,p,h=P; slope=dot(a,d)
            if not slope:
                if contains(P,q,(X,Y,Z)): base|=w
                continue
            if P in P2:
                boundary.update(cuts(line,P,slope))
            else:
                for pt in cuts(line,P,slope): exc[pt]=exc.get(pt,0)|w
        reps.setdefault(base,line); count["generic lines"]+=1
        for pt,w in exc.items():
            if pt in boundary: continue
            reps.setdefault(base|w,(*pt,()))
            count["interior point occurrences"]+=1
    count["three-sum signatures"]=len(reps)
    for C in reps.values():
        n,D,s=model(F,T[0],C); J=anchors(n,D,s)
        assert J, (T,C,"unexpected change in two-sum screen")
        count["tested anchor pools"]+=len(J)
        rem=core(n,D,J)
        if rem:
            count["residual signatures"]+=1; count["residual pools"]+=len(rem)
            out.append((n,D,rem))
    total.update(count)
    print(T,"passing 2-sum planes/lines",len(goodplanes),len(goodlines),
          "additional 3-sum lines",len(newlines),dict(count),
          "seconds",round(time.monotonic()-start,1),flush=True)
print("totals",dict(total))
raw=json.dumps(out,separators=(",",":")).encode()
print("residuals-zlib-base85",base64.b85encode(zlib.compress(raw,9)).decode())
```
