```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
import numpy as np
from math import gcd
import base64,zlib,time
from pathlib import Path
start=time.monotonic()

def pts(m):
    return [i for i in range(m.bit_length()) if m>>i&1]
@lru_cache(None)
def lines(n,T):
    L={(1<<i)|(1<<j) for i in range(n) for j in range(i)}
    for m in T:
        for i,j in combinations(pts(m),2): L.remove((1<<i)|(1<<j))
    return tuple(sorted(L.union(T)))
def packs(L,k=0,used=0):
    yield ()
    for i in range(k,len(L)):
        if not used&L[i]:
            for h in packs(L,i+1,used|L[i]): yield (L[i],)+h
@lru_cache(None)
def table(sizes):
    n=sum(sizes);groups=[];off=0
    for s in sizes:
        groups.append(tuple(permutations(range(off,off+s))));off+=s
    a=np.asarray([sum(p,()) for p in product(*groups)],dtype=np.uint16)
    z=np.zeros((len(a),1<<n),dtype=np.uint8)
    for j in range(n): z[:,1<<j:2<<j]=z[:,:1<<j]|((1<<a[:,j:j+1]).astype(np.uint8))
    return z
def maps(n,T):
    c=(0,)*n
    while True:
        sig=[(c[i],tuple(sorted(tuple(sorted(c[j] for j in pts(m))) for m in T if m>>i&1))) for i in range(n)]
        ids={v:j for j,v in enumerate(sorted(set(sig)))}
        d=tuple(ids[v] for v in sig)
        if c==d:break
        c=d
    order=sorted(range(n),key=lambda j:c[j]);p=[order.index(i) for i in range(n)]
    def f(m):return sum(1<<p[i] for i in pts(m))
    def inv(m):return sum(1<<order[i] for i in pts(m))
    return f,inv,table(tuple(Counter(c)[i] for i in range(max(c)+1)))
def canon(n,T):
    if not T:return ()
    f,inv,z=maps(n,T);a=np.sort(z[:,[f(m) for m in T]],axis=1)
    for i in range(len(T)):
        if len(a)==1:break
        a=a[a[:,i]==a[:,i].min()]
    return tuple(map(int,a[0]))
def orbitpacks(n,T):
    f,inv,z=maps(n,T);target=sorted(f(m) for m in T)
    if T:z=z[np.all(np.sort(z[:,target],axis=1)==target,axis=1)]
    seen=set()
    for H in packs(lines(n,T)):
        if H in seen:continue
        if H and len(z)>1:
            val=np.unique(np.sort(z[:,[f(m) for m in H]],axis=1),axis=0)
            seen.update(tuple(sorted(inv(int(m)) for m in row)) for row in val)
        yield H
def marked():
    ts={()}
    for n in range(2,8):
        ts={canon(n+1,tuple(m for m in T if m not in H)+tuple(m|(1<<n) for m in H)) for T in ts for H in orbitpacks(n,T)}
    for T in sorted(ts):
        for H in orbitpacks(8,T):
            S=tuple(m for m in lines(8,T) if m not in H)
            if len(S)>=11:yield T,H,S
def large(T,H,bit):
    return tuple(sorted(tuple(m for m in T if m not in H)+tuple(m|bit for m in H)))

def plan(n,T):
    L=tuple(T)
    best={}
    for F in combinations(range(n),4):
        m=sum(1<<i for i in F)
        if all((m&a).bit_count()<=2 for a in L):best[m]=(0,F)
    for m in range(1<<n):
        if m not in best:continue
        cost,seq=best[m]
        for j in pts(((1<<n)-1)^m):
            nm=m|1<<j
            v=cost+max(0,2-sum((l&m).bit_count()>=2 for l in L if l>>j&1))
            if nm not in best or v<best[nm][0]:best[nm]=(v,seq+(j,))
    return best.get((1<<n)-1,(99,()))

def join(x,y):
    a=x[1]*y[2]-x[2]*y[1]; b=x[2]*y[0]-x[0]*y[2]; c=x[0]*y[1]-x[1]*y[0]
    g=gcd(a,gcd(b,c))
    if (a,b,c)<(0,0,0):g=-g
    return (a//g,b//g,c//g) if g else (0,0,0)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def rigid(n,T,seq):
    z=(0,0,0)
    P=dict(zip(seq,[(1,0,0),(0,1,0),(0,0,1),(1,1,1)]))
    for j in seq[4:]:
        ls=[]
        for m in T:
            old=[P[i] for i in pts(m) if i in P]
            if m>>j&1 and len(old)>=2: ls.append(join(*old[:2]))
        assert len(ls)>=2
        q=join(*ls[:2])
        if q==z or q in P.values():return
        P[j]=q
    A=tuple(P[i] for i in range(n))
    if any((dot(join(A[i],A[j]),A[k])==0)!=any(m>>i&m>>j&m>>k&1 for m in T)
           for i,j,k in combinations(range(n),3)):return
    return A

def clique_max(adj):
    best=0
    def rec(c,k):
        nonlocal best
        if k>best:best=k
        while k+c.bit_count()>best:
            b=c&-c;c-=b
            rec(c&adj[b.bit_length()-1],k+1)
    rec((1<<len(adj))-1,0)
    return best
def candidates(A,S,u):
    p=A[8]; bad={join(p,r) for r in A[:8]}
    if u in A or any(dot(u,l)==0 for l in bad):return
    sl=tuple(join(*(A[i] for i in pts(m)[:2])) for m in S)
    own={l for l in sl if not dot(l,u)}
    if len(own)<(2 if len(S)>11 else 1):return
    rays={join(u,q) for q in A}
    V=set()
    for l in set(sl)-own:
        for r in rays:
            v=join(l,r)
            if v==(0,0,0) or v in A or v==u or any(not dot(v,k) for k in own|bad): continue
            if sum(not dot(q,r) for q in A)!=1:continue
            V.add(v)
    V=sorted(V);adj=[0]*len(V)
    for i,j in combinations(range(len(V)),2):
        l=join(V[i],V[j])
        if sum(not dot(q,l) for q in A)==1:
            adj[i]|=1<<j; adj[j]|=1<<i
    return len(V),clique_max(adj)

if __name__=="__main__":
    src=Path(__file__).read_text()
    helper=src[:src.index('if __name__==')]
    print("helper",base64.b85encode(zlib.compress(helper.encode(),9)).decode(),flush=True)
    stats=Counter(); fixed=Counter(); branch=Counter(); hist=Counter(); mx={}
    for T,H,S in marked():
        U=large(T,H,256);dim,seq=plan(9,U);stats[len(S),dim]+=1
        if dim:continue
        A=rigid(9,U,seq)
        fixed[len(S),bool(A)]+=1
        if not A or len(S)==11:continue
        sl=[join(*(A[i] for i in pts(m)[:2])) for m in S]
        results=[]
        for u in set(join(a,b) for a,b in combinations(sl,2))-set(A):
            q=candidates(A,S,u)
            if q is not None:results.append((q,u));hist[q[1]]+=1
        branch[len(S)]+=len(results)
        if results:
            q,u=max(results)
            if len(S) not in mx or mx[len(S)][0]<q:mx[len(S)]=(q,T,H,u)
    print("construction budget over all marked red+p types (number of free scalar placements BEFORE extra equations):")
    for s in sorted({s for s,d in stats}):print(s,sorted((d,n) for (a,d),n in stats.items() if a==s))
    print("frame-rigid red+p by |S|, realizable:",sorted(fixed.items()))
    print("exact forced-anchor tests by |S|",sorted(branch.items()),"maximum clique census",sorted(hist.items()))
    print("largest pools (size,max_clique),T,H,anchor",mx)
    print("seconds",round(time.monotonic()-start,1))
```
