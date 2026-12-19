```python
from functools import lru_cache
from itertools import product, permutations
from collections import Counter
from math import gcd
from time import monotonic
import numpy as np
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

P = 65537
def comps(s,n):
    if n==1:
        yield (s,)
    else:
        for i in range(s+1):
            for u in comps(s-i,n-1): yield (i,)+u

def contents(t):
    return [tuple(j+4*x for j,x in enumerate(v)) for v in comps(t,4)]

@lru_cache(None)
def tabs(a,b):
    if not b: return ((),) if not any(a) else ()
    if len(b)<4 and any(a[len(b):]): return ()
    out=[]
    for u in product(*(range(y,x+1) for x,y in zip(a,a[1:]+(0,)))):
        if sum(a)-sum(u)!=b[-1]: continue
        added=[j for i in range(4) for j in range(u[i],a[i])]
        for old in tabs(u,b[:-1]):
            T=list(old)+[0]*(a[0]-u[0])
            for j in added: T[j] |= 1<<(len(b)-1)
            out.append(tuple(T))
    return tuple(out)

lab={c:tuple(j for j in range(4) if (c>>j)&1) for c in range(1,16)}
key={c:(-len(v),v) for c,v in lab.items()}
def digit(i,j): return 1<<(2*(15-4*i-j))
def sign(v): return (-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
det={c:{sum(digit(i,j) for i,j in enumerate(v)):sign(v) for v in permutations(L)}
     for c,L in lab.items()}
@lru_cache(None)
def pair(c,d):
    z=Counter()
    for x,s in det[c].items():
        for y,t in det[d].items(): z[x+y]+=s*t
    return {i:v for i,v in z.items() if v}
rules={}
for c in lab:
    for d in lab:
        if key[c]>key[d] or all(x<=y for x,y in zip(lab[c],lab[d])): continue
        rem=pair(c,d).copy()
        rules[c,d]=[]
        while rem:
            lead=max(rem)
            coef=rem[lead]
            cols=[0,0]
            for i in range(4):
                row=[j for j in range(4) for _ in range((lead//digit(i,j))%4)]
                for h,j in enumerate(row): cols[h]|=1<<j
            u,v=cols
            assert max(pair(u,v))==lead and pair(u,v)[lead]==1
            rules[c,d].append((u,v,coef))
            for x,s in pair(u,v).items():
                rem[x]=rem.get(x,0)-coef*s
                if not rem[x]: del rem[x]

@lru_cache(None)
def straight(T):
    for i,cd in enumerate(zip(T,T[1:])):
        if cd in rules:
            z=Counter()
            for u,v,h in rules[cd]:
                U=tuple(sorted(T[:i]+T[i+2:]+(u,v),key=key.__getitem__))
                for V,s in straight(U): z[V]+=h*s
            return tuple((V,s) for V,s in z.items() if s)
    return ((T,1),)

def matrix(t,a):
    rows=[]; slices={}
    for b in contents(t):
        i=len(rows)
        rows.extend(tabs(a,b))
        slices[b]=slice(i,len(rows))
    idx={v:i for i,v in enumerate(rows)}
    blocks=[(k,b,tabs(a,b+(4*k,))) for k in range(1,t+1) for b in contents(t-k)]
    C=np.zeros((len(rows),sum(len(S) for k,b,S in blocks)),dtype=np.int64)
    L=np.zeros_like(C)
    h=0; slots=[]
    for k,b,S in blocks:
        slots.append((k,b,slice(h,h+len(S))))
        for T in S:
            for j in range(4):
                U=[]; s=1
                for c in T:
                    if c&16:
                        if c&(1<<j): break
                        c^=16
                        s*=(-1)**((c>>(j+1)).bit_count())
                        c|=1<<j
                    U.append(c)
                else:
                    for V,n in straight(tuple(sorted(U,key=key.__getitem__))):
                        i=idx[V]; C[i,h]+=s*n; L[i,h]+=b[j]*s*n
            h+=1
    tabs.cache_clear(); straight.cache_clear()
    return C,L,slots,slices

def echelon(A,reduced=False):
    A=np.ascontiguousarray(A%P)
    nr,nc=A.shape
    J=[]
    for c in range(nc):
        r=len(J)
        if r==nr: break
        w=np.flatnonzero(A[r:,c])
        if not len(w): continue
        i=r+int(w[0])
        if i!=r: A[[i,r]]=A[[r,i]]
        A[r]=A[r]*pow(int(A[r,c]),-1,P)%P
        if reduced:
            ix=np.flatnonzero(A[:,c]); ix=ix[ix!=r]
        else:
            ix=np.flatnonzero(A[r+1:,c])+r+1
        if len(ix): A[ix]=(A[ix]-A[ix,c,None]*A[r])%P
        J.append(c)
    return A,J

def zzker(A):
    if not len(A): return np.eye(A.shape[1],dtype=object)
    K=DomainMatrix.from_list(A.tolist(),ZZ).nullspace().to_list()
    out=[]
    for row in K:
        row=list(map(int,row)); g=0
        for n in row: g=gcd(g,n)
        out.append([n//g for n in row])
    return np.array(out,dtype=object).reshape(-1,A.shape[1])

def firstker(A):
    E,J=echelon(A,True)
    free=sorted(set(range(A.shape[1]))-set(J))
    H=np.zeros((A.shape[1],len(free)),dtype=np.int64)
    H[free,range(len(free))]=1
    H[J]=((-E[:len(J),free]+P//2)%P)-P//2
    if np.any(A.astype(object)@H.astype(object)): H=zzker(A).T
    assert H.shape[1]==len(free) and not np.any(A.astype(object)@H.astype(object))
    return H

def reduced2(C,slots,slices,H):
    parts=[[] for _ in range(4)]
    for k,b,I in slots:
        if k!=2 or I.start==I.stop: continue
        G=[np.zeros((H.shape[1],I.stop-I.start),dtype=object) for _ in range(4)]
        for j in range(4):
            out=tuple(n+8*(j==i) for i,n in enumerate(b))
            S=slices[out]
            X=H[S].T.astype(object)@C[S,I].astype(object)
            f=[1]
            for i,n in enumerate(b):
                if i!=j:
                    f=[x+y*(n+4) for x,y in zip(f+[0],[0]+f)]
            for D,z in zip(G,f): D+=z*X
        for p,g in zip(parts,G): p.append(g)
    return [np.hstack(p) if p else np.zeros((H.shape[1],0),object) for p in parts]

def certify(G,s):
    h,n=G[0].shape
    if n<=s: return "source bound"
    def at(i): return ((G[3]*i+G[2])*i+G[1])*i+G[0]
    def piv(A): return echelon(np.array(A%P,dtype=np.int64))[1]
    # First try a constant left kernel for all coefficient matrices.
    M=np.hstack(G)
    J=piv(M)
    if len(J)<=s:
        K=zzker(M[:,J].T)
        if len(K)>=h-s and not np.any(K@M): return "constant kernel"
    J=piv(at(1))
    assert len(J)==s
    count=0
    for i in range(1,3*(s+1)+15):
        A=at(i)
        K=zzker(A[:,J].T)
        if len(K)==h-s and not np.any(K@A):
            count+=1
        else:
            Ji=piv(A)
            if len(Ji)>s: return "rank increase"
            K=zzker(A[:,Ji].T)
            if len(K)>=h-s and not np.any(K@A): count+=1
        if count>3*(s+1): return f"{count} exact samples"
    return "incomplete"

start=monotonic()
for t in (2,3,4):
    shapes=sorted((a for a in comps(6+4*t,4) if a[0]>=a[1]>=a[2]>=a[3]),
                  key=lambda a:(a[2]<2,a))
    summary=Counter(); deficient=[]
    for a in shapes:
        C,L,slots,slices=matrix(t,a)
        n,nc=C.shape
        ranks=[len(echelon(C+i*L)[1]) for i in (0,1,2)]
        if len(set(ranks))!=1:
            print("CANDIDATE",t,a,ranks,flush=True)
            raise SystemExit
        r=ranks[0]
        summary.update({"blocks":1,"target":n,"source":nc,"rank":r})
        if a[2]>=2:
            summary.update({"priority":1,"priority_target":n,"priority_rank":r})
        if r==n: continue
        end=max(I.stop for k,b,I in slots if k==1)
        H=firstker(C[:,:end].T)
        h=H.shape[1]
        s=h-(n-r)
        status=certify(reduced2(C,slots,slices,H),s)
        z=(a,n,nc,r,h,s,status)
        deficient.append(z)
        print("DEFICIENT",t,z,flush=True)
        if monotonic()-start>265:
            print("TIME LIMIT",flush=True); raise SystemExit
    print("CENSUS",t,dict(summary),"elapsed",round(monotonic()-start,1),flush=True)
```
