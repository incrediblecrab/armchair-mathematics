```python
import os, tempfile, pathlib, sys, time, zlib, base64, shutil, subprocess
import numpy as np
from collections import Counter
lib = r'''
from functools import lru_cache as cache
from itertools import combinations, product
from collections import Counter, defaultdict
from math import prod
import numpy as np
r=(0,0,1,1,2)
signs=((-1,1),(-1,-1),(1,1),(1,-1))
def comp(n,k):
    if k==1: yield (n,); return
    for i in range(n+1):
        for v in comp(n-i,k-1): yield (i,)+v
def shapes(n,cap=100,L=5):
    if not n: yield (); return
    if L:
        for i in range(min(n,cap),0,-1):
            for v in shapes(n-i,i,L-1): yield (i,)+v
@cache(None)
def weights(N,e):
    return tuple(w for a in comp((N-4)//3-e,5+e)
        if (w:=tuple(x+3*y for x,y in zip(r,a))+tuple(3+3*y for y in a[5:])) and w[0]<=w[1] and w[2]<=w[3] and (e!=2 or w[5]<=w[6]))
@cache(None)
def strip(L,k):
    if not L: return () if k else ((),)
    out=[]
    def f(i,k,v):
        if i==len(L):
            if k==0: out.append(tuple(x for x in v if x))
            return
        for t in range(min(k,L[i]-(L[i+1] if i+1<len(L) else 0))+1):
            f(i+1,k-t,v+(L[i]-t,))
    f(0,k,())
    return tuple(out)
@cache(None)
def tabs(L,w):
    if len(L)>sum(t>0 for t in w): return ()
    if not w: return ((),) if not L else ()
    if not w[-1]: return tabs(L,w[:-1])
    out=[]
    for s in strip(L,w[-1]):
        old=tabs(s,w[:-1])
        if not old: continue
        adds=[0]*L[0]
        for j,t in enumerate(L):
            for i in range(s[j] if j<len(s) else 0,t): adds[i]=1<<(len(w)-1)
        for T in old:
            out.append(tuple(x+y for x,y in zip(adds,T+(0,)*(len(adds)-len(T)))))
    return tuple(out)
bits=[tuple(j for j in range(7) if a>>j&1) for a in range(128)]
key=[(-len(x),x) for x in bits]
def canon(T): return tuple(sorted(T,key=key.__getitem__))
def parity(v): return (-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
@cache(None)
def pair(a,b):
    A,B=bits[a],bits[b]
    i=next((k for k,(x,y) in enumerate(zip(A,B)) if x>y),None)
    if i is None: return None
    t=A[i:]+B[:i+1]; u=len(A)-i; res=Counter()
    for I in combinations(range(len(t)),u):
        if I==tuple(range(u)): continue
        J=tuple(j for j in range(len(t)) if j not in I)
        C=A[:i]+tuple(t[j] for j in I); D=tuple(t[j] for j in J)+B[i+1:]
        if len(set(C))!=len(C) or len(set(D))!=len(D): continue
        v=canon((sum(1<<j for j in C),sum(1<<j for j in D)))
        res[v]-=parity(I+J)*parity(C)*parity(D)
    return tuple((v,c) for v,c in res.items() if c)
@cache(None)
def straight(T):
    for i,(a,b) in enumerate(zip(T,T[1:])):
        p=pair(a,b)
        if p is not None:
            res=Counter()
            for v,c in p:
                for U,d in straight(canon(T[:i]+v+T[i+2:])): res[U]+=c*d
            return tuple((U,c) for U,c in res.items() if c)
    return ((T,1),)
swaps=tuple((tuple(([1,0] if a else [0,1])+([3,2] if b else [2,3])+[4]),a,b)
    for a,b in product(range(2),repeat=2))
@cache(None)
def sub(p):
    M=[]; S=[]
    for v in bits[:1<<len(p)]:
        u=tuple(p[i] for i in v)
        M.append(sum(1<<i for i in u) if len(set(u))==len(u) else 0)
        S.append(parity(u))
    return M,S
def image(T,p):
    m,s=sub(p); U=tuple(map(m.__getitem__,T))
    if 0 in U: return ()
    return ((V,c*prod(map(s.__getitem__,T))) for V,c in straight(canon(U)))
def plans(w,e):
    for H in product(range(5),repeat=e):
        if e==2 and H[0]==H[1]: continue
        v=list(w[:5])
        for h,t in zip(H,w[5:]): v[h]+=t
        for p,a,b in swaps:
            if v[p[0]]<=v[p[1]] and v[p[2]]<=v[p[3]]:
                tags=tuple(p[h] for h in H)
                yield p+tags,a,b,tags
def setup(L):
    N=sum(L); W=weights(N,0)
    target=[T for w in W for T in tabs(L,w)]
    idx={T:i for i,T in enumerate(target)}
    dims=[0]*4
    for w in W:
        P=list(plans(w,0)); tr=[0]*4
        for p,a,b,_ in P:
            trace=len(tabs(L,w)) if not(a or b) else sum(c for T in tabs(L,w) for V,c in image(T,p) if V==T)
            for i,(s,t) in enumerate(signs): tr[i]+=s**a*t**b*trace
        assert all(x%len(P)==0 for x in tr)
        dims=[x+y//len(P) for x,y in zip(dims,tr)]
    return idx,dims
def entries(L,idx,e):
    # row / source / tag / two swap bits / integer coefficient / output column total
    data=[]; j=0
    for w in weights(sum(L),e):
        Ts=tabs(L,w)
        if not Ts: continue
        for p,a,b,H in plans(w,e):
            for k,T in enumerate(Ts):
                for V,c in image(T,p):
                    i=idx[V]
                    data.append((i,j+k,H[0],a,b,c,w[p[:5].index(H[0])]+w[5]))
                    if e==2: data.append((i,j+k,H[1],a,b,-c,0))
        j+=len(Ts)
    return np.array(data,dtype=np.int32).reshape(-1,7).T,j
def matrix(E,nrow,sg,q=0,tag=False):
    (i,j,h,a,b,c,u),ncol=E
    M=np.zeros((ncol,nrow*(5 if tag else 1)),dtype=np.int32)
    s,t=sg
    np.add.at(M,(j,5*i+h if tag else i),c*(1+(s-1)*a)*(1+(t-1)*b)*(1+q*u))
    return M
def clear():
    tabs.cache_clear(); straight.cache_clear()
'''
csrc=r'''
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
int rk(int32_t *X,int m,int n,int bound,int *ii,int *jj){
  if(bound==0)return 0;
  uint32_t **v=calloc(n,sizeof(*v)); int **nz=calloc(n,sizeof(*nz));
  uint32_t *a=malloc(n*sizeof(*a)); int rank=0;
  for(int j=0;j<m && rank<bound;j++){
    for(int k=0;k<n;k++){int32_t b=X[(size_t)j*n+k]%65537;a[k]=b<0?b+65537:b;}
    for(int k=0;k<n;k++)if(a[k]){
      if(v[k]){
        uint32_t d=65537-a[k]; for(int *p=nz[k];*p>=0;p++){int l=*p;
          a[l]=(a[l]+(uint64_t)d*v[k][l])%65537;}
      }else{
        uint32_t b=a[k],iv=1;for(int e=65535;e;e>>=1,b=(uint64_t)b*b%65537)if(e&1)iv=(uint64_t)iv*b%65537;
        v[k]=calloc(n,sizeof(**v));nz[k]=malloc((n-k+1)*sizeof(int));int z=0;
        for(int l=k+1;l<n;l++)if(a[l]){v[k][l]=(uint64_t)a[l]*iv%65537;nz[k][z++]=l;}
        nz[k][z]=-1;ii[rank]=k;jj[rank++]=j;break;
      }
    }
  }
  for(int k=0;k<n;k++){free(v[k]);free(nz[k]);}free(v);free(nz);free(a);return rank;
}
'''
wrap=r'''
import ctypes as ct, pathlib, tempfile, subprocess
def install(csrc):
    global dll
    with tempfile.TemporaryDirectory() as d:
        path=pathlib.Path(d)
        (path/"rank.c").write_text(csrc)
        subprocess.run(["cc","-O3","-shared","-fPIC",str(path/"rank.c"),"-o",str(path/"rank.so")],check=True)
        dll=ct.CDLL(str(path/"rank.so"))
def piv(M,bound=None):
    M=np.ascontiguousarray(M,dtype=np.int32)
    bound=min(M.shape) if bound is None else min(*M.shape,bound)
    i=np.empty(bound,np.int32);j=np.empty_like(i)
    p=lambda X:ct.c_void_p(X.ctypes.data)
    k=dll.rk(p(M),*M.shape,bound,p(i),p(j))
    return i[:k],j[:k]
'''
# The runner is stateless; print a self-contained, compressed library for later turns.
blob=base64.b85encode(zlib.compress(repr((lib,csrc,wrap)).encode(),9)).decode()
print("LIB",blob,flush=True)
exec(lib);exec(wrap);install(csrc)
from random import Random
import sympy as sp
rr=Random(81)
X=sp.Matrix(5,5,[rr.randrange(-7,8) for i in range(25)])
det={i:int(X[:len(bits[i]),list(bits[i])].det()) for i in range(1,32)}
for a,b in product(range(1,32),repeat=2):
    if canon((a,b))==(a,b):
        assert det[a]*det[b]==sum(c*det[u]*det[v] for (u,v),c in straight((a,b)))
for N in (16,19):
    start=time.monotonic(); counts=Counter(); survivors=[]
    for L in shapes(N):
        if len(L)<3: continue
        idx,dims=setup(L); E=entries(L,idx,1)
        for sg,dim in zip(signs,dims):
            rank=len(piv(matrix(E,len(idx),sg),dim)[0]) if dim else 0
            counts["empty" if not dim else "full" if rank==dim else "survives"]+=1
            if rank<dim: survivors.append((L,sg,dim,rank))
        clear()
        if time.monotonic()-start>210 and N==19:
            print("partial through",L); break
    print("DEG",N,"counts",counts,"seconds",round(time.monotonic()-start,1),
          "NONFULL",survivors,flush=True)
```
