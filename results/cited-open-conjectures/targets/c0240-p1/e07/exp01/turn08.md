```python
from ast import literal_eval
from base64 import b85decode
from zlib import decompress
from itertools import combinations as C, combinations_with_replacement as CR
from collections import Counter
from functools import lru_cache
from math import gcd

payload = 'c-p0tQ4WM43`DQuCnSE@!V>Rdy#F<pl`&Me>=yhQC*qrdqT3wLlXJ^FEj~YFrH>Lk!81I=2l!Z(yvGVVE>xuf+`ZN1^Q;Lz{l=L#r{bc9%gWH8ZJzL6#PS%9wf06_s}&)pvz-BVwhMi@@3XpIoJKn~AH9l8mQiGl&{yMLh5?+?`kZ_$xOJpm)^x)gasM#<0H<P#rh+3j@)C4C*Dbez7O)!>1aP0H%^kHdvSaAQ9w9YHbQh`e$F31#0g0_w0+qYE`#0wW@AC'
lines, higher = literal_eval(decompress(b85decode(payload)).decode())
assert (len(lines), len(higher)) == (17,1)
print("Passing plane:", higher[0], flush=True)

def dif(m,a,b):
    return tuple(x-y for x,y in zip(a[:-1],b[:-1]))+((a[-1]-b[-1])%m,)

def sums(m,X,k):
    for I in CR(X,k):
        r=tuple(map(sum,zip(*I)))
        yield r[:-1]+(r[-1]%m,)

def sig(m,X,k):
    names={}
    return bytes(names.setdefault(v,len(names)) for v in sums(m,X,k))

def eg(a,b):
    if not b: return abs(a),1 if a>=0 else -1,0
    g,x,y=eg(b,a%b)
    return g,y,x-(a//b)*y

def children(m,X):
    # All connected components of all nonconstant three-sum walls.
    S=sorted(set(sums(m,X,3)))
    H=set()
    for a,b in C(S,2):
        if a[:-1]==b[:-1]: continue
        r=dif(m,b,a); g=gcd(*r[:-1]); v=tuple(i//g for i in r[:-1])
        for j in range(g):
            z=(j*m-r[-1])%(m*g); f=gcd(z,m*g)
            H.add((v,z//f,m*g//f))
    for v,z,q in sorted(H):
        M=m*q//gcd(m,q)
        if len(v)==1:
            assert v==(1,)
            X1=[((x*z*(M//q)+y*(M//m))%M,) for x,y in X]
        else:
            assert len(v)==2
            a,b=v
            g,u,w=eg(a,b)
            assert g==1 and a*u+b*w==1
            X1=[(-b*x+a*y,((u*x+w*y)*z*(M//q)+t*(M//m))%M) for x,y,t in X]
        f=gcd(M,*(r[-1] for r in X1))
        yield M//f,tuple(r[:-1]+(r[-1]//f,) for r in X1)

raw=Counter()
signatures={}
points=set()
def refine(m,X,original):
    if len(set(X))!=9 or sig(m,X,2)!=original: return
    d=len(X[0])-1
    raw[d]+=1
    if not d:
        points.add((m,tuple(sorted(v[0] for v in X))))
    else:
        signatures.setdefault(sig(m,X,3),(m,X))
        for M,Y in children(m,X): refine(M,Y,original)

for m,X in lines: refine(m,X,sig(m,X,2))
for tag,m,X in higher: refine(m,X,sig(m,X,2))

seen={}
pointmodels=[]
for n,D in sorted(points):
    done=seen.setdefault(n,set())
    if D in done: continue
    orbit={tuple(sorted(a*(x-t)%n for x in D))
           for a in range(1,n) if gcd(n,a)==1 for t in D}
    done.update(orbit)
    pointmodels.append((n,min(orbit)))
print("Open two-sum flats refined at all three-sum walls; visits by dimension:",
      sorted(raw.items()), "distinct positive labelled signatures:",len(signatures),
      "raw points / affine point classes:",len(points),len(pointmodels),flush=True)

def pools(m,X):
    # Exact calculation in Z^d x C_m, including d=0. Only shifts that
    # cover a site in D-D can cover a nonempty hole in an anchor pool.
    zero=dif(m,X[0],X[0])
    blocks=[tuple(dif(m,x,t) for x in X) for t in X]
    sites=sorted(set().union(*blocks))
    site={x:1<<i for i,x in enumerate(sites)}
    nums={}
    def bit(t):
        return 1<<nums.setdefault(t,len(nums))
    place={x:sum(bit(dif(m,x,t)) for t in X) for x in sites}
    full=(1<<len(nums))-1
    holes={}
    for b in blocks:
        T=[(0,full)]
        for x in b:
            T += [(u|site[x],p&place[x]) for u,p in T]
        holes.update(T)
    w=Counter(holes.values())
    A={p for u,p in holes.items() if u&site[zero] and u.bit_count()>=2 and p.bit_count()>=2}
    starts=0; items=[]; adj_by={}
    for p,v in w.items():
        b=((1<<v)-1)<<starts; starts+=v
        items.append((p,b))
        s=p
        while s:
            j=s&-s; s-=j; adj_by[j]=adj_by.get(j,0)|b
    def neighbors(p):
        s=p; v=0
        while s:
            j=s&-s; s-=j; v|=adj_by[j]
        return v
    elig={k:sum(b for p,b in items if p.bit_count()>=k) for k in {a.bit_count() for a in A}}
    P={elig[a.bit_count()]&neighbors(a) for a in A}
    P={p for p in P if p.bit_count()>=513}
    if not P: return 0,[]
    graph=[(b,neighbors(p)) for p,b in items if p.bit_count()>=2]
    hard=[]
    for p in P:
        while p.bit_count()>=513:
            new=sum(b for b,adj in graph if b&p and (adj&p).bit_count()>=513)
            if new==p:
                hard.append(p.bit_count()); break
            p=new
    return len(P),hard

stats=Counter(); hard=[]
for m,X in list(signatures.values())+[(n,tuple((x,) for x in D)) for n,D in pointmodels]:
    c,h=pools(m,X)
    d=len(X[0])-1
    stats[d,"models"]+=1; stats[d,"pools"]+=c; stats[d,"cores"]+=len(h)
    if h: hard.append((m,X,len(h),min(h),max(h)))
print("Two-direction positive strata after exact compatible-weight pruning:",sorted(stats.items()))
print("Nonempty cores (not witnesses):",hard)
```
