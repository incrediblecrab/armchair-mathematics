```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm
import base64, json, time, zlib

# Self-contained: no files or interpreter state from earlier runs.
start = time.monotonic()
templates = [(0,p) for p in [(6,1,1),(5,2,1),(4,3,1),(4,2,2),(3,3,2)]]
templates += [(3,(3,1,1)),(3,(2,2,1)),(4,(2,1,1)),(5,(1,1,1))]
I = ((1,0,0),(0,1,0),(0,0,1))
def forms(T):
    m,p = T
    if not m:
        return [((j,int(b==1),int(b==2)),0) for b,k in enumerate(p) for j in range(k)]
    return [((0,0,0),j) for j in range(m)] + [(I[b],j) for b,k in enumerate(p) for j in range(k)]
def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def prim(a):
    g=gcd(*a)
    if next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)
def planes(T,k):
    F=forms(T)
    m=T[0] or 1
    sums={(tuple(map(sum,zip(*(F[i][0] for i in ix)))),sum(F[i][1] for i in ix)%m)
          for ix in combinations_with_replacement(range(8),k)}
    out=set()
    for (a,A),(b,B) in combinations(sums,2):
        v=tuple(x-y for x,y in zip(a,b))
        if not any(v): continue
        d=prim(v)
        j=next(i for i in range(3) if d[i])
        g=v[j]//d[j]
        Q=abs(g)*m
        for t in range(abs(g)):
            P=((B-A)*(1 if g>0 else -1)+t*m)%Q
            h=gcd(P,Q)
            out.add((d,P//h,Q//h))
    return sorted(out)
@lru_cache(None)
def bez(a,b):
    if not b: return abs(a), (1 if a>=0 else -1), 0
    g,x,y=bez(b,a%b)
    return g,y,x-(a//b)*y
@lru_cache(None)
def frame(a):
    A,B,C=a
    g,x,y=bez(A,B)
    if not g: return (0,0,C),(1,0,0),(0,1,0)
    h,r,t=bez(g,C)
    assert h==1
    return (r*x,r*y,t),(-B//g,A//g,0),(-C*x,-C*y,g)
def norm(Q,X,Y,Z):
    g=gcd(Q,X,Y,Z)
    return Q//g,(X%Q)//g,(Y%Q)//g,(Z%Q)//g
def lines(P,R):
    a,p,q=P; b,r,h=R
    c=cross(a,b)
    if not any(c): return
    d=prim(c); e=frame(d)[0]
    u,v,w=frame(a)
    g,X,Y=bez(dot(b,v),dot(b,w))
    L=lcm(q,h)
    U=tuple(p*(L//q)*x for x in u)
    V=tuple(X*x+Y*y for x,y in zip(v,w))
    C=r*(L//h)-dot(b,U)
    for j in range(g):
        O=tuple(g*x+(C+j*L)*y for x,y in zip(U,V))
        off=dot(e,O)
        yield (*norm(L*g,*(x-off*y for x,y in zip(O,d))),d)
def cuts(line,P):
    q,X,Y,Z,d=line; a,p,h=P
    slope=dot(a,d)
    if not slope: return
    L=lcm(q,h)
    g=abs(slope)
    C=(p*(L//h)-dot(a,(X,Y,Z))*(L//q))*(1 if slope>0 else -1)
    Q=L*g
    X=X*(Q//q)+C*d[0]; Y=Y*(Q//q)+C*d[1]; Z=Z*(Q//q)+C*d[2]
    dx,dy,dz=(L*x for x in d)
    for j in range(g):
        yield norm(Q,X,Y,Z)
        X+=dx; Y+=dy; Z+=dz

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
@lru_cache(None)
def units(n):
    return tuple(i for i in range(1,n) if gcd(i,n)==1)
def trans(n,D):
    A=sum(1<<x for x in D)
    mask=(1<<n)-1
    return min((A>>x)|((A<<(n-x))&mask) for x in D)
def orbit(n,D):
    return {trans(n,tuple((u*x)%n for x in D)) for u in units(n)}
SUB=[sum(1<<j for j in range(256) if j&i==j) for i in range(256)]
def anchors(n,D):
    delta=[[(x-y)%n for y in D] for x in D]
    shifts={}
    for i,row in enumerate(delta):
        for v in row: shifts[v]=shifts.get(v,0)|(1<<i)
    big={v for v,w in shifts.items() if v and w.bit_count()>=5}
    if not any(2*v%n and (shifts[v].bit_count()>=6 or big-{v,n-v}) for v in big):
        return "overlap",[]
    ids={v:1<<j for j,v in enumerate(shifts)}
    rows=[sum(ids[v] for v in row) for row in delta]
    P=[(1<<len(ids))-1]*256
    K=[8]*256
    for H in range(1,256):
        b=H&-H
        P[H]=P[H^b]&rows[b.bit_length()-1]
        K[H]=P[H].bit_count()
    eligible={}
    for k in set(K)-{1}:
        E=sum(1<<h for h,c in enumerate(K) if c>=k)
        if k*E.bit_count()>=257: eligible[k]=E
    if not eligible: return "incidence",[]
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
    return ("pass" if keep else "union"),keep

def core(n,D,Js):
    # Fix one point of the anchor at zero. Enumerate actual holes, not
    # occurrences: a hole in two anchor blocks has weight one, not two.
    points=sorted({(x-y)%n for x in D for y in D})
    ix={x:1<<i for i,x in enumerate(points)}
    shifts=sorted({(x-y)%n for x in points for y in D})
    sid={v:1<<i for i,v in enumerate(shifts)}
    full=(1<<len(shifts))-1
    row={x:sum(sid[(x-y)%n] for y in D) for x in points}
    holes={0:full}
    for y in D:
        L=[(0,full)]
        for x in D:
            z=(x-y)%n
            L += [(h|ix[z],p&row[z]) for h,p in L]
        holes.update(L)
    weights=Counter(holes.values())
    rem=[]
    for J in Js:
        M=sum(sid[-D[j]%n] for j in J); k=len(J)
        w={p:v for p,v in weights.items() if p&M and p.bit_count()>=k}
        while sum(w.values())>=257:
            w2={p:v for p,v in w.items() if sum(t for q,t in w.items() if p&q)>=257}
            if len(w2)==len(w):
                rem.append((J,len(w),sum(w.values())))
                break
            w=w2
    return rem

cache={}; passed=Counter(); outstanding={}; totals=Counter()
for T in templates:
    F=forms(T); m=T[0] or 1
    P=planes(T,2)
    L={l for a,b in combinations(P,2) for l in lines(a,b)}
    pts={v for l in L for a in P for v in cuts(l,a)}
    count=Counter()
    for q,X,Y,Z in pts:
        O=(X,Y,Z); n=lcm(q,m); f=n//q; c=n//m
        A=tuple((dot(a,O)*f+b*c)%n for a,b in F)
        s=c if T[0] else X*f
        if len(set(A))<8 or 2*s%n==0:
            count["invalid"]+=1
            continue
        g=gcd(n,s,*A)
        n//=g
        D=tuple(x//g for x in A)
        key=(n,trans(n,D))
        if key not in cache:
            orb=orbit(n,D)
            rep=min(orb)
            D=tuple(bits(rep))
            status,J=anchors(n,D)
            if J:
                passed[n]+=1
                rem=core(n,D,J)
                if rem: outstanding[n,D]=rem
            for d in orb: cache[n,d]=status
        count[cache[key]]+=1
    totals.update(count)
    print(T,"point strata",len(pts),dict(count),"cumulative passing models",
          sum(passed.values()),"unresolved",len(outstanding),"sec",round(time.monotonic()-start,1),flush=True)
data=[[n,list(D),[[list(J),v,w] for J,v,w in rem]] for (n,D),rem in sorted(outstanding.items())]
raw=json.dumps(data,separators=(",",":")).encode()
print("totals",dict(totals),"pass by n",sorted(passed.items()))
print("unresolved models",len(data),"anchor pools",sum(len(r) for r in outstanding.values()))
print("point-residuals-zlib-base85",base64.b85encode(zlib.compress(raw,9)).decode())
```
