```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_, and_
from collections import Counter
import time, numpy as np
from pysat.solvers import Solver

start = time.monotonic()
def bits(x):
    while x:
        b=x&-x; x-=b
        yield b.bit_length()-1
def union(xs): return reduce(or_,xs,0)
def norm(t):
    d={}
    return tuple(d.setdefault(x,len(d)) for x in t)
@lru_cache(None)
def traces(k):
    if k==1: return ((0,),)
    return tuple(t+(c,) for t in traces(k-1) for c in range(min(3,max(t)+1)+1) if c!=t[-1])

# Exhaustive root peeling restricted to disks with no nonfacial triangular
# pocket. Every face is encoded by its vertex mask. A chord split is unique;
# peeling an interior tip may create no triangle other than the peeled face.
@lru_cache(None)
def cores(b,i):
    if b==2: return ((),) if not i else ()
    if b==3: return ((7,),) if not i else ()
    out=[]; end=1<<(b-1)
    for j in range(1,b-1):
        split=1<<(j+1); right=1<<(b-j)
        for h in range(i+1):
            L=cores(j+1,h); R=cores(b-j,i-h)
            if not L or not R: continue
            R1=[tuple(((f&(right-1))<<j)|((f&-right)<<(j+h)) for f in D) for D in R]
            for D in L:
                p=(1|(1<<j)|end,)+tuple((f&(split-1))|((f&-split)<<(b-j-1)) for f in D)
                out.extend(p+r for r in R1)
    if i:
        for D in cores(b+1,i-1):
            a=union(f for f in D if f&1)
            if a&end: continue
            y=union(f for f in D if f&end)
            if a&y==1<<b: out.append((1|end|(1<<b),)+D)
    return tuple(out)

def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
class U:
    def __init__(self,k,e):
        self.T=traces(k); self.k=k; self.h=h=4**e; self.n=len(self.T)
        self.one=(1<<(self.n*h))-1
        self.full=(1<<self.n)-1
        self.C=[np.repeat(row,h) for row in np.array(self.T,dtype=np.uint8).T]
        self.C += [np.tile((np.arange(h)//4**j%4).astype(np.uint8),self.n) for j in range(e)]
        self.tri=lru_cache(None)(self.tri); self.good=lru_cache(None)(self.good)
    def tri(self,f):
        a,b,c=(self.C[v] for v in bits(f))
        return pack((a!=b)&(a!=c)&(b!=c))
    def good(self,neigh):
        vs=list(bits(neigh))
        if len(vs)<=1: return self.one
        if len(vs)==2: return pack(self.C[vs[0]]!=self.C[vs[1]])
        return union(self.tri((1<<a)|(1<<b)|(1<<c)) for a,b,c in combinations(vs,3))
    def proj(self,w):
        if not w or self.h==1: return w
        if self.h==4: return sum(1<<j for j in range(self.n) if w>>(4*j)&15)
        a=np.frombuffer(w.to_bytes(self.n*self.h//8,"little"),dtype=np.uint8)
        return pack(a.reshape(self.n,-1).any(axis=1))

def minimal(seq):
    res=[]
    for v in sorted(set(seq),key=lambda x:(x.bit_count(),x)):
        if not any(w&v==w for w in res): res.append(v)
    return res
@lru_cache(None)
def caps(k):
    lib={}
    for i in range(1+(3 if k<=6 else 2)):
        u=U(k,i)
        for D in cores(k,i):
            s=u.proj(reduce(and_,map(u.tri,D),u.one))
            assert s
            lib.setdefault(s,D)
    return minimal(lib),lib
@lru_cache(120000)
def auxiliary(k,allowed):
    return any(s&allowed==s for s in caps(k)[0])
@lru_cache(None)
def rules(k):
    pp=[()]
    for _ in range(k):
        pp=[p+(a,) for p in pp for a in range(max(p,default=-1)+2)]
    pp=[p for p in pp if not any(p[a]==p[c]!=p[b]==p[d] for a,b,c,d in combinations(range(k),4))]
    T=traces(k); idx={t:j for j,t in enumerate(T)}; row=[]
    for t in T:
        r=[]
        for d in (1,2,3):
            g=[v not in (0,d) for v in t]; opts=set()
            for p in pp:
                if any(p[a]==p[b] and g[a]!=g[b] for a,b in combinations(range(k),2)): continue
                if any(g[a]==g[a-1] and p[a]!=p[a-1] for a in range(1,k)): continue
                opts.add(union(1<<idx[norm(tuple(v^d if m>>q&1 else v for v,q in zip(t,p)))]
                               for m in range(1<<(max(p)+1))))
            r.append(minimal(opts))
        row.append(r)
    return row
@lru_cache(20000)
def prune(k,r):
    while True:
        h=sum(1<<j for j in bits(r) if all(any(s&r==s for s in opt) for opt in rules(k)[j]))
        if h==r: return r
        r=h
def chords(D,k):
    return {(a,b) for f in D for a,b in combinations(bits(f&((1<<k)-1)),2) if b>a+1}
def markfaces(D,M,offset):
    out=[]
    for j,f in enumerate(D):
        a,b,c=bits(f)
        if M>>j&1:
            out.extend([(a,b,offset),(b,c,offset),(c,a,offset)])
            offset+=1
        else: out.append((a,b,c))
    return out,offset
def certify(D,M,n,B,k):
    FA,offset=markfaces(D,M,n)
    NB=max(f.bit_length() for f in B)
    FB,_=markfaces(B,(1<<len(B))-1,NB)
    FB=[tuple(v if v<k else offset+v-k for v in f) for f in FB]
    F=FA+FB; nv=1+max(map(max,F)); N=[set() for _ in range(nv)]
    for f in F:
        for a,b in combinations(f,2): N[a].add(b); N[b].add(a)
    var=lambda v,c: 1+4*v+c
    with Solver(name='g4') as s:
        for v,A in enumerate(N):
            s.add_clause([var(v,c) for c in range(4)])
            for a,b in combinations(range(4),2): s.add_clause([-var(v,a),-var(v,b)])
            for ban in combinations(range(4),min(3,len(A))-1):
                s.add_clause([var(u,c) for u in A for c in range(4) if c not in ban])
        assert not s.solve()
    print("CERTIFIED HIT, bounded faces",F,flush=True)
    raise SystemExit

def examine(D,u,e,stats):
    k=u.k
    tr=list(map(u.tri,D))
    inc=[sum(1<<j for j,f in enumerate(D) if f>>v&1) for v in range(k,k+e)]
    good=[u.good(union(D[j] for j in bits(m))^(1<<v)) for v,m in enumerate(inc,k)]
    rainbow=reduce(and_,tr,u.one)
    if auxiliary(k,u.proj(reduce(and_,good,rainbow))):
        stats["universal cores"]+=1
        return True
    stats["mark-specific cores"]+=1
    allf=(1<<len(D))-1
    totry=[(allf,u.one)]
    for incv,g in zip(inc,good):
        totry += [(M&~incv,w&g) for M,w in totry]
    for off,(M,w) in enumerate(totry):
        if any(not (off>>j&1 or M&m) for j,m in enumerate(inc)): continue
        a=u.proj(reduce(and_,(tr[j] for j in bits(M)),w))
        stats["closure profiles"]+=1
        if auxiliary(k,a): continue
        h=prune(k,u.full^a)
        if not h or auxiliary(k,u.full^h):
            stats["needed Kempe"]+=1
            continue
        C=chords(D,k)
        for s,B in caps(k)[1].items():
            if not s&a and not C&chords(B,k): certify(D,M,k+e,B,k)
        stats["open closures"]+=1
        if stats["open closures"]<=2:
            print("OPEN",k,k+e,tuple(tuple(bits(f)) for f in D),M,a,h,flush=True)
        return False
    return True

grand=Counter()
for n in range(4,12):
    cnt=Counter(); cases=0; byk=[]
    for k in range(4,min(8,n)+1):
        u=U(k,n-k); processed=success=0
        for b in range(k,n+1):
            for D in cores(b,n-b):
                if processed%128==0 and time.monotonic()-start>205: break
                assert len(D)==2*n-b-2
                processed+=1
                if examine(D,u,n-k,cnt):
                    success+=1; cases+=1<<len(D)
            if time.monotonic()-start>205: break
        byk.append((k,processed,success))
        if time.monotonic()-start>205: break
    grand.update(cnt); grand["certified path-marking cases"]+=cases
    print("order; (seam,rooted cores tested,fully excluded); method counts; path-marking cases excluded;"
          " finished order; seconds:",n,byk,dict(cnt),cases,time.monotonic()-start<=205,
          round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>205: break
print("TOTAL",dict(grand))
```
