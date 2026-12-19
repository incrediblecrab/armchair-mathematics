```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from math import gcd, isqrt
from time import monotonic
import base64, zlib
import numpy as np

start=monotonic()
def sq(n): return n>=0 and isqrt(n)**2==n
@lru_cache(maxsize=180000)
def norm(w):
    g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in reversed(w)))
def shape(v): return norm(tuple(x-v[0] for x in v))

# Positive square witnesses only. For anchors (0,b,c), write the signed
# normalized roots as 1,y,z and intersect z=1+(u/v)(y-1) with
# b(z*z-1)=c(y*y-1). Clearing by the square D^2 gives the A,Q below.
# Modular masks are rejection filters; all stored hits get integer isqrt tests.
P=(7,11,13,17,19,23,29,31,37,41)
H=256
uv=np.array([(u,v) for v in range(1,H+1) for u in range(-H,H+1)
             if u and u!=v and gcd(u,v)==1],dtype=np.int64)
U,V=uv.T
ratio={}
res={}
for p in P:
    inv=np.array([0]+[pow(i,-1,p) for i in range(1,p)],dtype=np.int64)
    ratio[p]=np.where(V%p==0,p,(U%p)*inv[V%p]%p).astype(np.uint8)
    res[p]={i*i%p for i in range(p)}
ALL=(1<<57)-1
seen_windows={}
def store(a,q,v):
    if len(v)<5:return
    assert a>0 and q!=0 and all(a+q*t>0 and sq(a+q*t) for t in v)
    if len(v)>=13:
        print("WIN",a,q,[(i,isqrt(a+i*q)) for i in range(57) if sq(a+i*q)],flush=True)
    old=seen_windows.get(v)
    if old is None or max(a,abs(q))<max(old[0],abs(old[1])):
        seen_windows[v]=(a,q)

# Include the residue-window catalogue used in the previous witness tier.
for q in range(1,1801):
    groups=defaultdict(list)
    for r in range(1,q+1):
        if gcd(r,q)==1: groups[r*r%q].append(r)
    for rs in groups.values():
        roots=[r+k*q for k in range(8) for r in rs]
        j=0
        for i,r in enumerate(roots):
            j=max(i+1,j)
            while j<len(roots) and roots[j]**2-r*r<=56*q:j+=1
            if j-i>=5:store(r*r,q,tuple((s*s-r*r)//q for s in roots[i:j]))

for c in range(2,29):
    for b in range(1,c):
        known=1|(1<<b)|(1<<c)
        mask=np.full(len(U),ALL^known,dtype=np.uint64)
        for p in P:
            T=[]
            for t in range(p):
                a=(b*t*t-c)**2%p
                q=4*t*(t-1)*(c-b*t)%p
                T.append(sum(1<<i for i in range(57) if (a+i*q)%p in res[p]))
            T.append(ALL) # v=0 mod p implies Q=0 and square A mod p
            mask &= np.array(T,dtype=np.uint64)[ratio[p]]
        idx=np.flatnonzero((mask & (mask-np.uint64(1)))!=0)
        checked=set()
        for k in idx:
            u,v=int(U[k]),int(V[k])
            D=b*u*u-c*v*v
            Q=4*u*v*(u-v)*(c*v-b*u)
            if not D or not Q:continue
            A=D*D
            g=gcd(A,Q); key=(A//g,Q//g)
            if key in checked:continue
            checked.add(key)
            m=int(mask[k])
            hits=[0,b,c]
            while m:
                bit=m&-m;i=bit.bit_length()-1;m^=bit
                n=A+i*Q
                if n>0 and sq(n):hits.append(i)
            if len(hits)>=5:store(A,Q,tuple(sorted(hits)))
    if c in (9,18,28):
        print("Conic scan through third anchor",c,"windows",len(seen_windows),
              "elapsed",round(monotonic()-start,1),flush=True)
    if monotonic()-start>180:break

wit={}
for w,(a,q) in seen_windows.items():
    for k in (5,6):
        for t in combinations(w,k):
            s=shape(t); g=gcd(*(x-t[0] for x in t))
            if tuple((x-t[0])//g for x in t)==s:
                A,Q=a+t[0]*q,g*q
            else:
                A,Q=a+t[-1]*q,-g*q
            assert Q and all(A+i*Q>0 and sq(A+i*Q) for i in s)
            if s not in wit or max(A,abs(Q))<max(wit[s][0],abs(wit[s][1])):
                wit[s]=(A,Q)
print("Witnessed primitive shapes",Counter(len(s) for s in wit),
      "at span <=18",Counter(len(s) for s in wit if s[-1]<=18),flush=True)

# Exact cross-ratio orbits of six real branch points, accounting for all
# projectivities (cyclic order and reversal). No assertion that a general
# projectivity transports a square-progression witness.
@lru_cache(maxsize=100000)
def orbit(w):
    fs=[]
    for a in (w,w[::-1]):
        for i in range(6):
            t=a[i:]+a[:i]
            x,y,z=t[:3]
            key=[]
            for j in t[3:]:
                n=(j-y)*(z-x);d=(j-x)*(z-y)
                g=gcd(n,d)*(1 if d>0 else -1)
                key.extend([n//g,d//g])
            fs.append(tuple(key))
    return min(fs),12//len(set(fs))
models=[(0,1,2,4,7,20,29,30,33,41,42,51,56),
        (0,2,10,13,24,25,27,31,32,38,44,53,54),
        (0,1,2,7,26,29,33,35,40,44,48,51,56)]
relevant={orbit(shape(t))[0] for v in models for t in combinations(v,6)}
small={}
for d in range(5,27):
    for u in combinations(range(1,d),4):
        s=(0,*u,d)
        if shape(s)!=s:continue
        key=orbit(s)[0]
        if key in relevant and key not in small:small[key]=s
for v in models:
    fives={shape(t) for t in combinations(v,5) if shape(t)[-1]<=18}
    six=Counter(shape(t) for t in combinations(v,6))
    missing=sorted(s for s in fives if s not in wit)
    invol=sorted(s for s in six if orbit(s)[1]>1 and s not in wit)
    print("MASK",v,"short five shapes",len(fives),"unwitnessed",missing,
          "unwitnessed sextuple shapes with nontrivial stabilizer",invol,flush=True)
    for L in (14,18,22,26):
        matched=[s for s in six if (key:=orbit(s)[0]) in small and small[key][-1]<=L]
        print("Projective source span <=",L,"matched / witnessed shapes",
              len(matched),sum(s in wit for s in matched),
              "unwitnessed at smallest tier" if L==14 else "",
              [(s,small[orbit(s)[0]]) for s in matched if s not in wit] if L==14 else "",
              flush=True)

# Compact table of verified short five-shape witness membership for a new
# unrestricted SAT search. Shape order: lexicographic combinations, endpoint
# not fixed, retain only the canonical primitive representative.
table=sorted(s for t in combinations(range(1,19),4) if (s:=(0,)+t)==shape(s))
bits=sum(1<<j for j,s in enumerate(table) if s in wit)
print("Short-five table",len(table),bits.bit_count(),
      base64.b85encode(zlib.compress(bits.to_bytes((len(table)+7)//8,"little"),9)).decode(),
      flush=True)
```
