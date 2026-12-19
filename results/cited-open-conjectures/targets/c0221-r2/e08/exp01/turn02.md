```python
from pathlib import Path
src = r'''
from itertools import combinations, permutations, groupby, product
from functools import lru_cache
from collections import defaultdict, Counter
from math import comb, gcd
import numpy as np
from scipy.sparse import csc_matrix
import time, pickle
from pathlib import Path

P=65537
res=(0,0,0,1,2)
perms=[p+(3,4,5) for p in permutations(range(3))]
def parity(seq):
    return (-1)**sum(x>y for i,x in enumerate(seq) for y in seq[i+1:])
sg=[parity(p) for p in perms]
cols=[v for h in range(6,0,-1) for v in combinations(range(6),h)]
idx={v:i for i,v in enumerate(cols)}
def ordered(v):
    if len(set(v))<len(v): return -1,0
    return idx[tuple(sorted(v))],parity(v)
rename=[[ordered(tuple(p[x] for x in v)) for v in cols] for p in perms]
change=[[ordered(tuple(5 if x==j else x for x in v)) if j in v and 5 not in v
         else (-1,0) for v in cols] for j in range(5)]
def keep(d): return {k:v for k,v in d.items() if v}
@lru_cache(None)
def relation(x,y):
    a,b=cols[x],cols[y]
    i=next((k for k in range(len(b)) if a[k]>b[k]),None)
    if i is None: return None
    belt=a[i:]+b[:i+1]; h=len(a)-i
    D=defaultdict(int)
    for S in combinations(range(len(belt)),h):
        if S==tuple(range(h)): continue
        X,s=ordered(a[:i]+tuple(belt[k] for k in S))
        if not s: continue
        Y,t=ordered(tuple(v for k,v in enumerate(belt) if k not in S)+b[i+1:])
        if t:
            key=tuple(sorted((X,Y)))
            assert key<(x,y)
            D[key]-=s*t*(-1)**(sum(S)-h*(h-1)//2)
    return tuple(keep(D).items())
@lru_cache(maxsize=240000)
def straight(T):
    for i,(x,y) in enumerate(zip(T,T[1:])):
        rel=relation(x,y)
        if rel is None: continue
        rest=T[:i]+T[i+2:]
        out=defaultdict(int)
        for pair,c in rel:
            for U,u in straight(tuple(sorted(rest+pair))):
                out[U]+=c*u
        return tuple(keep(out).items())
    return ((T,1),)
def renamed(T,p):
    R=rename[p]; t=1; u=[]
    for a in T:
        b,s=R[a]; t*=s; u.append(b)
    return tuple(sorted(u)),t
def proj(T,ps,sign):
    D=defaultdict(int)
    for p in ps:
        U,t=renamed(T,p)
        for V,v in straight(U): D[V]+=v*t*(sg[p] if sign else 1)
    return keep(D)
def indep(D,ech):
    while D:
        k=min(D); a=D[k]
        if k not in ech:
            ech[k]=D; return True
        E=ech[k]; b=E[k]; g=gcd(a,b); a//=g; b//=g
        D={u:v*b for u,v in D.items()}
        for u,v in E.items(): D[u]=D.get(u,0)-a*v
        D=keep(D)
        if D:
            g=gcd(*D.values())
            if g>1: D={u:v//g for u,v in D.items()}
    return False
@lru_cache(None)
def parts(n,k,cap):
    if not k: return ((),) if n==0 else ()
    return tuple((a,)+b for a in range(min(n-k+1,cap),0,-1)
                 for b in parts(n-a,k-1,a))
def shapes(N):
    return sum((parts(N,k,N) for k in (3,4,5)),())
@lru_cache(None)
def weights(N):
    K=(N-3)//3; ans=[]
    for a,b,c,d in product(range(K+1),repeat=4):
        e=K-a-b-c-d
        if a<=b<=c and e>=0: ans.append((3*a,3*b,3*c,1+3*d,2+3*e))
    return sorted(ans)
@lru_cache(maxsize=80000)
def strips(lam,n):
    if n<0: return ()
    return tuple(tuple(x for x in mu if x)
                 for mu in product(*(range(b,a+1) for a,b in zip(lam,lam[1:]+(0,))))
                 if sum(mu)==sum(lam)-n)
def tableaux(lam,w):
    if len(lam)>len(w): return
    if not w:
        if not lam: yield ()
        return
    j=len(w)-1
    for mu in strips(lam,w[-1]):
        for t in tableaux(mu,w[:-1]):
            u=list(t)+[()] *((lam[0] if lam else 0)-len(t))
            for i,a in enumerate(lam):
                for k in range(mu[i] if i<len(mu) else 0,a): u[k]+=(j,)
            yield tuple(u)
def sources(lam):
    ss=[[],[]]
    for w in weights(sum(lam)):
        ps=[i for i,p in enumerate(perms) if all(w[j]==w[p[j]] for j in range(3))]
        ech=[{},{}]
        for tab in tableaux(lam,w):
            T=tuple(idx[v] for v in tab)
            assert T==tuple(sorted(T))
            for s in (0,1):
                if len(ps)==1 or indep(proj(T,ps,s),ech[s]):
                    ss[s].append((w,T))
    return ss
def raw(T,j):
    groups=[(a,len(list(g))) for a,g in groupby(T)]
    def walk(i,l,d,c):
        if i==len(groups):
            if d and d%3==0: yield d,tuple(l),c
            return
        a,h=groups[i]; b,s=change[j][a]
        for k in range(h+1 if s else 1):
            yield from walk(i+1,l+[a]*(h-k)+[b]*k,d+k,c*comb(h,k)*s**k)
    yield from walk(0,[],0,1)
@lru_cache(None)
def outperms(w,j,d):
    v=list(w[:3])
    if j<3: v[j]-=d
    return tuple(i for i,p in enumerate(perms) if all(
        v[p.index(a)]<=v[p.index(a+1)] for a in (0,1)))
def images(w,T,signs):
    tmp=[defaultdict(int),defaultdict(int)]
    for j in range(5):
        if w[j]<3: continue
        for d,U,c in raw(T,j):
            for p in outperms(w,j,d):
                V,t=renamed(U,p); k=(V,w[j]-d)
                for s in signs: tmp[s][k]+=c*t*(sg[p] if s else 1)
    out={}
    for s in signs:
        A=defaultdict(int); B=defaultdict(int)
        for (V,b),a in keep(tmp[s]).items():
            for Z,z in straight(V):
                A[Z]+=z*a; B[Z]+=z*a*b
        out[s]=(keep(A),keep(B))
    return out
def block(lam):
    ss=sources(lam)
    inp=[{} for s in ss]
    allT=defaultdict(list)
    for s,S in enumerate(ss):
        for k in S: allT[k].append(s)
    for (w,T),signs in allT.items():
        for s,col in images(w,T,signs).items(): inp[s][(w,T)]=col
    ret=[]
    for s,S in enumerate(ss):
        rows=sorted({u for a,b in inp[s].values() for d in (a,b) for u in d})
        ri={u:i for i,u in enumerate(rows)}
        mats=[]
        for h in (0,1):
            r=[]; c=[]; v=[]
            for j,k in enumerate(S):
                for u,x in inp[s][k][h].items(): r.append(ri[u]);c.append(j);v.append(x)
            mats.append(csc_matrix((np.array(v,dtype=np.int64),(r,c)),shape=(len(rows),len(S))))
        ret.append((S,rows,*mats))
    straight.cache_clear()
    return ret
def piv(M):
    M=np.asarray(M,dtype=np.int64)%P
    nr,nc=M.shape; order=np.arange(nr); I=[]; J=[]; det=1
    for j in range(nc):
        k=len(I); h=np.flatnonzero(M[k:,j])
        if not len(h): continue
        i=k+int(h[0])
        if i!=k:
            M[[k,i]]=M[[i,k]]; order[[k,i]]=order[[i,k]]
        a=int(M[k,j]); I.append(int(order[k])); J.append(j); det=det*a%P
        h=k+np.flatnonzero(M[k+1:,j])+1
        if len(h):
            f=M[h,j]*pow(a,-1,P)%P
            M[h,j:]=(M[h,j:]-f[:,None]*M[k,j:])%P
    return I,J,det
def path(lam,s):
    return Path('h35_'+'_'.join(map(str,lam))+'_'+str(s)+'.pkl')
def run(lam):
    ret=[]
    for s,(S,rows,A,B) in enumerate(block(lam)):
        I,J,d=piv(A.toarray()); n=len(S); k=len(J); shells=defaultdict(list)
        for i,(w,T) in enumerate(S): shells[sum(x*x for x in w)].append(i)
        if k<n:
            sd=sum(len(h)-len(piv(A[:,h].toarray())[1]) for h in shells.values())
            with path(lam,s).open('wb') as f: pickle.dump((S,rows,A,B,I,J,d),f)
        else: sd=0
        ret.append((len(rows),n,k,sd,d))
    return ret
'''
Path('h35.py').write_text(src)
import h35, time, json
from pathlib import Path
checks={}
for lam in [(5,4,3,2,1),(13,1,1),(12,2,1),(11,3,1),(10,4,1)]:
    t=time.monotonic()
    checks[str(lam)]=h35.run(lam)
    print(lam,checks[str(lam)],'seconds',round(time.monotonic()-t,2),flush=True)
    Path('h35_done.json').write_text(json.dumps(checks))
```
