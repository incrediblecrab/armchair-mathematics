```python
import itertools as I, math, heapq
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
from scipy.optimize import brentq

# Rebuild in this process: files did not persist across runs.
cat = {}
xs = [np.arange(1 << n, dtype=np.int32) for n in range(11)]
wt = [np.array([j.bit_count() for j in v.tolist()]) for v in xs]
def add(t, witness):
    n = len(t).bit_length()-1
    a = np.array(t,dtype=np.int32)
    for i in range(n):
        b=a.reshape(-1,2,1<<i)
        b[:,1,:]-=b[:,0,:]
    nz=np.flatnonzero(a)
    if not len(nz): return
    d=int(max(wt[n][nz]))
    if not d: return
    def sums(idx,j):
        return tuple(np.bincount(wt[n][idx]-j,weights=a[idx],minlength=d+1-j).astype(int).tolist())
    H=sums(nz,0)
    D=[sums(idx,1) for i in range(n) if len(idx:=nz[(nz&(1<<i))!=0])]
    cat.setdefault((d,H,tuple(sorted(D))),witness)
perms=[[sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)] for pi in I.permutations(range(4))]
seen=set()
for t in range(65536):
    if t in seen: continue
    ones=[i for i in range(16) if (t>>i)&1]
    seen.update(sum(1<<p[i] for i in ones) for p in perms)
    add((t>>xs[4])&1,("4",t))
base=[]
for j in range(1024):
    z=j&1
    B=[(j>>(1+3*i))&7 for i in range(3)]
    base.append(z^int(any(B[i]==7*(1-z) and B[(i+1)%3] not in (0,7) for i in range(3))))
base=np.array(base,dtype=np.int32)
triples=list(I.combinations_with_replacement(range(4),3))
for B in I.product(triples,repeat=3):
    if B!=min(B,B[1:]+B[:1],B[2:]+B[:2]): continue
    for z in range(4):
        pat=(z,)+sum(B,())
        n=sum(v>=2 for v in pat)
        j=np.full(1<<n,sum((v&1)<<i for i,v in enumerate(pat)),dtype=np.int32)
        k=0
        for i,v in enumerate(pat):
            if v>=2:
                j^=((xs[n]>>k)&1)<<i
                k+=1
        add(base[j],("10",''.join(map(str,pat))))

def trim(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    return tuple(a)
def mul(a,b):
    if not a or not b: return ()
    s=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): s[i+j]+=x*y
    return tuple(s)
def sub(a,b):
    return trim(x-y for x,y in I.zip_longest(a,b,fillvalue=0))
def ev(a,x):
    r=0.
    for v in reversed(a): r=r*x+v
    return r
def L(k,x): return sum(abs(ev(c,x)) for c in k[2])
C=[[math.comb(n,i) for i in range(n+1)] for n in range(26)]
F=[math.factorial(n) for n in range(26)]
@lru_cache(maxsize=16384)
def bern(a):
    n=len(a)-1
    u=[v*F[j]*F[n-j]*(1<<(n-j)) for j,v in enumerate(a)]
    return tuple(sum(C[i][j]*u[j] for j in range(i+1)) for i in range(n+1))
def split(b):
    left,right=[],[]
    while b:
        h=len(b)-1
        left.append(b[0]<<h)
        right.append(b[-1]<<h)
        b=[v+w for v,w in zip(b,b[1:])]
    return left,right[::-1]
def maybe_pos(b,depth):
    if not b or max(b)<=0: return False
    if b[0]>0 or b[-1]>0 or depth==0: return True
    return any(maybe_pos(c,depth-1) for c in split(b))
# Exact rejection, conservative retention. Signs fixed only where the
# Bernstein coefficients certify a sign; squared signed sums never exceed L².
def maybe_pass(k):
    d,H,D=k
    if len(D)<=d: return False
    target=tuple(d*v for v in mul(H,sub((1,),H)))
    terms=list(Counter(D).items())
    choices=[]
    for c,m in terms:
        b=bern(c)
        choices.append((m,) if min(b)>=0 else (-m,) if max(b)<=0 else (-m,m))
    for signs in I.product(*choices):
        v=tuple(sum(s*c[i] for s,(c,_) in zip(signs,terms)) for i in range(d))
        a=sub(mul((0,1,-1),mul(v,v)),target)
        if maybe_pos(bern(a),20): return True
    return False
byH,byG=defaultdict(list),defaultdict(list)
for k in cat:
    byG[trim(k[1])].append(k)
    if k[1][0]==0 and maybe_pass(k): byH[trim(k[1])].append(k)
print("catalog",len(cat),"retained h (p<=1/2, h(0)=0)",Counter(k[0] for ks in byH.values() for k in ks),"diagonals",len(byH),len(byG),flush=True)

def compdiff(g,h):
    a=()
    for v in reversed(g):
        b=mul(a,h) or (0,)
        a=trim((b[0]+v,)+b[1:])
    return sub(a,(0,1))
clusters=0
def roots(a):
    global clusters
    b=bern(a)
    r=[.5] if b[-1]==0 else []
    def walk(b,lo,hi,depth):
        global clusters
        s=[1 if v>0 else -1 for v in b if v]
        changes=sum(v!=w for v,w in zip(s,s[1:]))
        if not changes: return
        if changes==1:
            scale=max(map(abs,b)); n=len(b)-1
            co=[C[n][i]*(v/scale) for i,v in enumerate(b)]
            def val(t):
                if t==0: return s[0]
                if t==1: return s[-1]
                return sum(v*t**i*(1-t)**(n-i) for i,v in enumerate(co))
            t=brentq(val,0.,1.,xtol=1e-15)
            r.append(lo+(hi-lo)*t)
            return
        if depth==40:
            clusters+=1
            r.append((lo+hi)/2)
            return
        left,right=split(b)
        mid=(lo+hi)/2
        if not left[-1]: r.append(mid)
        walk(left,lo,mid,depth+1)
        walk(right,mid,hi,depth+1)
    walk(b,0.,.5,0)
    return r
best=[]; nr=nqual=nwin=0; ident=[]
for h,ks in byH.items():
    for g,js in byG.items():
        a=compdiff(g,h)
        if not a:
            ident.append((h,g))
            continue
        for p in roots(a):
            q=ev(h,p)
            if not (0<p<1 and 0<q<1): continue
            nr+=1
            hh,k=max((L(k,p)**2/k[0],k) for k in ks)
            Rh=hh*p*(1-p)/(q*(1-q))
            if Rh<1-1e-9: continue
            nqual+=1
            gg,j=max((L(j,q)**2/j[0],j) for j in js)
            gain=hh*gg
            nwin+=gain>1+1e-9
            entry=(gain,p,q,Rh,cat[k],cat[j],h,g)
            heapq.heappush(best,entry)
            if len(best)>8: heapq.heappop(best)
print("identities",ident,"clusters",clusters,"interior roots",nr,"eligible",nqual,"wins",nwin)
for item in sorted(best,reverse=True): print(item)
```
