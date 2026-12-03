```python
from collections import defaultdict
from functools import cache, lru_cache
from fractions import Fraction
from itertools import product
from math import comb, gcd
from time import monotonic

# Follow low-ratio FULL rows through the power grid. Each child is tested
# after summing all allocations, even when only one parent suggested it.
W=128; Z=1<<W; MASK=Z-1; U={0:1}
I=(1,3,5); PS=((0,1),(1,0)); QS=((1,2),(2,1))
BASE=((0,0,1),(1,1,1),(2,2,2))
T0=((0,2),(2,4),(2,7),(4,6),(4,7))
T1=((0,6),(1,4),(1,6),(2,4),(4,6))
T2=((0,2),(0,3),(0,4),(0,6),(4,6))
T3=((1,4),(1,5),(1,6),(1,7),(2,4))
T4=((0,2),(0,3),(3,6),(3,7),(4,6))
T5=((0,4),(0,6),(1,4),(2,4),(4,6))
T6=((0,2),(0,6),(2,4),(2,6),(4,6))
T7=((0,6),(1,6),(2,4),(2,6),(4,6))
def dec(k):
    t=[]
    for i in range(5):
        d=(k+64)%128-64;t.append(d);k=(k-d)//128
    assert k==0
    return tuple(t)
def low(x):return ((x&-x).bit_length()-1)//W
@lru_cache(maxsize=131072)
def digits(x):
    v=[]
    while x:v.append(x&MASK);x>>=W
    return tuple(v)
def ev(f):return sum(sum(digits(x)) for x in f.values())
def mul(f,g):
    if f is U:return g
    if g is U:return f
    h=defaultdict(int)
    for k,x in f.items():
        for l,y in g.items():h[k+l]+=x*y
    return dict(h)
class Half:
    def __init__(self,T,right):
        D={e:1<<(7*i) for i,e in enumerate(T)}
        @cache
        def arc(i,j):
            if (i,j)==(0,7):return {0:Z}
            if j==i+1:return U
            if (i,j) in D:return {D[i,j]:1}
            c,d=next((c,d) for c,d in T if i<c<j<d or c<i<d<j)
            w,x,y,z=sorted((c,d,i,j)); f=mul(arc(w,x),arc(y,z)).copy()
            for k,v in mul(arc(w,z),arc(x,y)).items():f[k]=f.get(k,0)+v
            return {k-D[c,d]:v for k,v in f.items()}
        A=[arc(0,i) for i in I];B=[arc(i,7) for i in I]
        self.T=T;self.f=B+A if right else A+B
        self.local=mul(arc(3,5),arc(5,7)) if right else U
        self.e=list(map(ev,self.f))
        assert 12*max(abs(v) for f in self.f for k in f for v in dec(k))+max(abs(v) for k in self.local for v in dec(k))<64
        @lru_cache(maxsize=128)
        def poly(p):
            if not any(p):return self.local
            i=max((j for j in range(6) if p[j]),key=lambda j:(len(self.f[j]),p[j]))
            t=list(p);t[i]-=1
            return mul(poly(tuple(t)),self.f[i])
        self.poly=poly
    def get(self,d,s):return self.poly(s+tuple(x-y for x,y in zip(d,s)))

LH=[Half(T,False) for T in (T0,T1,T2,T3,T4,T5,T6)]
RH=[Half(T,True) for T in (T7,T2,T4,T1,T3,T5,T6)]
PAIRS=list(product(range(len(LH)),range(len(RH))))
pshift={}
for i,j in PAIRS:
    for e in PS+QS:
        u,v=e
        pshift[i,j,e]=sorted({(k,l) for h in (0,3) for k in LH[i].f[h+u] for l in RH[j].f[h+v]})

def prepare(p,q,a,b):
    E=BASE+tuple((i,j,w) for (i,j),w in ((p,a),(q,b)) if w)
    dl=tuple(sum(w for l,r,w in E if l==i) for i in range(3))
    dr=tuple(sum(w for l,r,w in E if r==i) for i in range(3))
    bound=max(ev(R.local) for R in RH)
    for i,j,w in E:
        bound*=(max(L.e[i] for L in LH)*max(R.e[j] for R in RH)+max(L.e[i+3] for L in LH)*max(R.e[j+3] for R in RH))**w
    assert bound<Z
    aa=defaultdict(list)
    for xs in product(*(range(w+1) for l,r,w in E)):
        s=[0]*3;t=[0]*3;m=1
        for (i,j,w),x in zip(E,xs):s[i]+=x;t[j]+=x;m*=comb(w,x)
        aa[sum(xs)].append((tuple(s),tuple(t),m))
    groups=[]
    for S,ar in sorted(aa.items()):
        ts=sorted({t for s,t,m in ar});tj={t:j for j,t in enumerate(ts)}
        adj=defaultdict(list)
        for s,t,m in ar:adj[s].append((tj[t],m))
        groups.append((ts,adj))
    return dl,dr,groups

def lefttab(H,d,groups,keys):
    out={}
    for S,(ts,adj) in enumerate(groups):
        block={}
        for s,al in adj.items():
            f=H.get(d,s)
            items=f.items() if keys is None else ((k,f[k]) for k in (keys & f.keys()))
            for k,x in items:
                v=block.get(k)
                if v is None:block[k]=v=[0]*len(ts)
                for j,m in al:v[j]+=m*x
        assert out.keys().isdisjoint(block)
        out.update((k,(S,v)) for k,v in block.items())
    H.poly.cache_clear()
    return out
def righttab(H,d,groups,keys):
    out={}
    for S,(ts,adj) in enumerate(groups):
        block={}
        for j,t in enumerate(ts):
            f=H.get(d,t)
            items=f.items() if keys is None else ((k,f[k]) for k in (keys & f.keys()))
            for k,x in items:block.setdefault(k,[]).append((j,x))
        assert out.keys().isdisjoint(block)
        out.update((k,(S,v)) for k,v in block.items())
    H.poly.cache_clear()
    return out

@lru_cache(maxsize=131072)
def score(v):
    assert 0 not in v,("internal zero",v)
    if len(v)<3:return Fraction(99 if len(v)==2 else 100),0
    n,d,idx=v[1]**2,v[0]*v[2],1
    for i in range(2,len(v)-1):
        a,b=v[i]**2,v[i-1]*v[i+1]
        if a*d<n*b:n,d,idx=a,b,i
    return Fraction(n,d),idx

BREADTH=5
def stage(ip,iq,a,b,parents):
    p,q=PS[ip],QS[iq];dl,dr,groups=prepare(p,q,a,b)
    init=(a,b)==(0,0)
    targets={};kl=[set() for _ in LH];kr=[set() for _ in RH]
    if not init:
        for i,j in PAIRS:
            tar=set()
            for prev,e in parents:
                for k,l in prev[i,j]:
                    for dk,dl0 in pshift[i,j,e]:tar.add((k+dk,l+dl0))
            targets[i,j]=tar
            for k,l in tar:kl[i].add(k);kr[j].add(l)
    FL=[lefttab(H,dl,groups,None if init else kl[i]) for i,H in enumerate(LH)]
    GR=[righttab(H,dr,groups,None if init else kr[j]) for j,H in enumerate(RH)]
    new={};nr=ni=0;best=None
    for i,j in PAIRS:
        fl,gr=FL[i],GR[j]
        if init:
            ll=defaultdict(list);rr=defaultdict(list)
            for k,(s,v) in fl.items():ll[s].append(k)
            for l,(s,v) in gr.items():rr[s].append(l)
            tar=((k,l) for s in ll for k in ll[s] for l in rr[s])
        else:tar=targets[i,j]
        winners=[];peak=None
        for k,l in tar:
            s,v=fl[k];t,r=gr[l];assert s==t
            x=sum(v[h]*z for h,z in r)
            if not x:
                assert init
                continue
            nr+=1;h=low(x);ds=digits(x>>(W*h));ni+=max(0,len(ds)-2)
            rat,idx=score(ds)
            if rat<1:
                raise ArithmeticError(("full row failure",ip,iq,a,b,LH[i].T,RH[j].T,dec(k),dec(l),h-sum(dl),ds,idx))
            if best is None or rat<best[0]:
                best=(rat,ip,iq,a,b,i,j,dec(k),dec(l),h-sum(dl),ds,idx)
            if peak is not None and rat>=peak:continue
            g=gcd(*ds);signature=tuple(y//g for y in ds)
            if any(w[1]==signature for w in winners):continue
            winners.append((rat,signature,k,l))
            winners.sort()
            if len(winners)>BREADTH:winners.pop()
            peak=winners[-1][0] if len(winners)==BREADTH else None
        new[i,j]=[(w[2],w[3]) for w in winners]
    return new,nr,ni,best

start=monotonic();total=triples=done=0;record=None
base,n,nt,best=stage(0,0,0,0,[])
assert best[0]==Fraction(36,13)
print("Baseline on",len(PAIRS),"seed pairs:",n,nt,best,flush=True)
memo={(0,0,0,0):base};total+=n;triples+=nt;done+=1
# Run a whole grid before moving to the next pair; share pure-axis beams.
for ip,iq in ((0,0),(1,0),(0,1),(1,1)):
    for a,b in sorted(product(range(5),repeat=2),key=lambda ab:(sum(ab),ab)):
        def coord(a,b):return (ip if a else 0,iq if b else 0,a,b)
        c=coord(a,b)
        if c in memo:continue
        parents=[]
        if a:parents.append((memo[coord(a-1,b)],PS[ip]))
        if b:parents.append((memo[coord(a,b-1)],QS[iq]))
        t=monotonic()
        res,n,nt,w=stage(ip,iq,a,b,parents)
        memo[c]=res;total+=n;triples+=nt;done+=1
        if record is None or w[0]<record[0]:
            record=w;print("NEW LOW:",record,"local seed halves",LH[w[5]].T,RH[w[6]].T,flush=True)
        print(c,"full rows, interior triples, min",n,nt,w[0],"s",round(monotonic()-t,2),flush=True)
        if monotonic()-start>258:break
    if monotonic()-start>258:break
print("COVERAGE",done,total,triples,"minimum",record,flush=True)
```
