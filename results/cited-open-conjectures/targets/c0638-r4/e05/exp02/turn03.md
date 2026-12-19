```python
import ctypes
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from sympy import prevprime

src = r"""
#include <cstdint>
#include <vector>
using U=uint32_t;
using W=uint64_t;
extern "C" void counts(U p,int N,int K,int nq,const int* ns,const int* js,U* out){
    int M=N+K-1;
    std::vector<U> a(M+1),f(M+1),b(M+1),g(M+1),h(M+1),rf(M+1),rg(M+1),
                   ra(M+1),iv(M+1),fac(M+1);
    a[0]=f[0]=fac[0]=iv[1]=1;
    for(int i=1;i<=M;i++){
        if(i>1) iv[i]=p-W(p/i)*iv[p%i]%p;
        f[i]=W(f[i-1])*iv[i]%p*iv[i]%p;
        fac[i]=W(fac[i-1])*i%p*i%p;
    }
    int q=0;
    for(int j=1;j<=K;j++){
        while(q<nq && js[q]==j){
            int n=ns[q]; out[q]=W(f[n])*fac[n]%p; ++q;
        }
        if(j==K) break;
        int d=M-j+1;
        for(int i=0;i<=d;i++){
            g[i]=W(i)*f[i]%p; h[i]=W(i)*g[i]%p;
            rf[M-i]=f[i]; rg[M-i]=g[i]; ra[M-i]=a[i];
        }
        for(int m=0;m<d;m++){
            W x=h[m+1],y=0;
            const U *u=rf.data()+M-m,*v=rg.data()+M-m,*w=ra.data()+M-m;
            for(int t=0;t<m;t++){
                x+=W(h[t+1])*u[t];
                y+=W(g[t+1])*v[t]+W(b[t])*w[t];
            }
            int64_t z=(int64_t(x)-int64_t(y))%int64_t(p);
            b[m]=z<0 ? z+p : z;
        }
        a.swap(f); f.swap(b);
    }
}
"""

def in_band(n,k):
    # Expand (k-2 sqrt(n))^6 <= 4096 n as a <= b sqrt(n), b>0.
    a=k**6+60*k**4*n+240*k*k*n*n+64*n**3-4096*n
    b=12*k**5+160*k**3*n+192*k*n*n
    return a<=0 or a*a<=n*b*b

band={(n,k) for n in range(512,1024) for k in range(2,82) if in_band(n,k)}
priority_r={}
priority_n={}
for m in range(23,46):
    for base,k,offsets in ((m*m,2*m-1,(-1,0,1)),(m*(m+1),2*m,(0,1))):
        for off in offsets:
            info=("odd" if k%2 else "even",off)
            priority_r[base+off-1,k]=info  # prescribed size is target row
            priority_n[base+off,k]=info    # prescribed size is parent row

def reconstruct(fn,targets):
    coords=sorted({(r,j) for n,k in targets for r in (n,n+1)
                   for j in range(k-2,k+2)},key=lambda t:(t[1],t[0]))
    N=max(n for n,j in coords); K=coords[-1][1]
    ns=np.array([n for n,j in coords],dtype=np.int32)
    js=np.array([j for n,j in coords],dtype=np.int32)
    res=np.empty(len(coords),dtype=np.uint32)
    facts={n:math.factorial(n) for n in set(ns.tolist())}
    M=1; p=1<<25; acc=[0]*len(coords); np_used=0
    assert 2*(N+K)*p*p < 2**63
    while M<=facts[N]:
        p=int(prevprime(p))
        assert p>N+K
        fn(p,N,K,len(coords),ns,js,res)
        u=pow(M,-1,p)
        acc=[a+M*((((int(b)-a%p)*u)%p)) for a,b in zip(acc,res.tolist())]
        M*=p; np_used+=1
    assert all(0<=a<=facts[n] for (n,j),a in zip(coords,acc))
    print("CRT: max row, max j, cumulatives, primes, product bits:",
          N,K,len(coords),np_used,M.bit_length(),flush=True)
    return dict(zip(coords,acc))

def independent(C):
    # Discrete Painleve II and Szego, modulo a prime unused in the CRT.
    p=65537; N=max(n for n,j in C); K=max(j for n,j in C); L=N+K+1
    def mul(a,b,s):
        return np.convolve(a[:s],b[:s])[:s]%p
    def inv(a,s):
        u=np.array([pow(int(a[0]),-1,p)],dtype=np.int64)
        while len(u)<s:
            h=min(s,2*len(u)); v=-mul(a,u,h); v[0]+=2
            u=mul(u,v,h)
        return u
    fac=[1]
    for i in range(1,L+1): fac.append(fac[-1]*i%p)
    iv=np.array([pow(x,-1,p) for x in fac],dtype=np.int64)
    F1=iv[:L]**2%p
    prev=np.zeros(L,dtype=np.int64); prev[0]=1
    b=mul(iv[:L]*iv[1:L+1]%p,inv(F1,L),L)
    F=U=F1[:N+1]
    byj=defaultdict(list)
    for n,j in C: byj[j].append(n)
    for j in range(1,K+1):
        for n in byj[j]:
            assert C[n,j]%p==int(F[n])*fac[n]**2%p,(n,j)
        if j==K: break
        w=np.zeros(L,dtype=np.int64); w[0]=1
        w[j:]=-mul(b,b,L-j)%p
        U=mul(U,w,N+1); F=mul(F,U,N+1)
        v=(j*mul(b,inv(w,L),L)-prev[:L])%p
        assert v[0]==0
        prev,b=b,v[1:]; L-=1
    print("Independent recurrence matched all",len(C),"cumulatives mod",p,flush=True)

def sgn(x): return (x>0)-(x<0)
def gap(x): return x[1]**2-x[0]*x[2]

def analyze(label,targets,C,groups=None):
    signs=Counter(); disc_change=Counter(); byrow=defaultdict(list)
    grouped=defaultdict(Counter); ext={}
    def track(name,a,b,r,k,minimum=True):
        assert b>0
        f=10**24*a//b
        if name in ext:
            floor,c,d,rr,kk,ties=ext[name]
            cmp=sgn(f-floor) if f!=floor else sgn(a*d-c*b)
            if cmp==0:
                ext[name]=(floor,c,d,rr,kk,ties+1)
                return
            if cmp!=( -1 if minimum else 1): return
        ext[name]=(f,a,b,r,k,1)
    for n,k in sorted(targets):
        r=n+1
        old=[C[n,j]-C[n,j-1] for j in range(k-1,k+2)]
        q=[C[r,j]-C[r,j-1] for j in range(k-1,k+2)]
        J=[r*C[n,j]-C[r,j] for j in range(k-2,k+2)]
        i=J[:-1]; s=[r*v-u for v,u in zip(old,J[1:])]
        assert all(x>=0 and y>=0 and x+y==z for x,y,z in zip(s,i,q))
        d=gap(q); base=r*r*gap(old); ds=gap(s); di=gap(i)
        x=2*s[1]*i[1]-s[0]*i[2]-s[2]*i[0]
        assert d==ds+di+x
        dc=sgn(d-base)
        signs[sgn(d),dc,sgn(x),sgn(ds),sgn(di),sgn(x*x-4*ds*di)]+=1
        disc_change[sgn((k+1)**2-4*r),dc]+=1
        byrow[r].append((k,dc))
        if groups is not None: grouped[groups[n,k]][dc]+=1
        if d<0:
            print("COUNTEREXAMPLE row,k,triple (hex):",r,k,[hex(v) for v in q],flush=True)
        track("min Dnew/Qk^2",d,q[1]**2,r,k)
        if base>0:
            track("min Dnew/base",d,base,r,k)
            track("max Dnew/base",d,base,r,k,False)
    print(label,":",len(targets),"centers in",len(byrow),"target rows")
    print("signs (Dnew,change,cross,Ds,Di,quadratic discriminant):",sorted(signs.items()))
    print("(target Charlier discriminant sign,change sign):",sorted(disc_change.items()))
    if groups is not None:
        print("priority groups (parity,offset) -> change signs:",
              [(g,sorted(v.items())) for g,v in sorted(grouped.items())])
    if label=="band":
        shapes=Counter()
        for r,v in byrow.items():
            seq=[s for k,s in sorted(v)]
            shapes[seq[0],sum(a!=b for a,b in zip(seq,seq[1:])),seq[-1]]+=1
        print("row change patterns (first sign, switches, last sign):",sorted(shapes.items()))
    for name,(f,a,b,r,k,ties) in ext.items():
        print(name,"floor at scale 10^24, target row, k, ties:",f,r,k,ties)
    print(flush=True)

with tempfile.TemporaryDirectory(prefix="lis_step_") as tmp:
    so=Path(tmp)/"counts.so"
    cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-O3","-march=native","-std=c++11","-shared","-fPIC",
                    "-x","c++","-","-o",str(so)],input=src,text=True,check=True)
    fn=ctypes.CDLL(str(so)).counts
    ip=np.ctypeslib.ndpointer(dtype=np.int32,ndim=1,flags="C_CONTIGUOUS")
    up=np.ctypeslib.ndpointer(dtype=np.uint32,ndim=1,flags="C_CONTIGUOUS")
    fn.argtypes=[ctypes.c_uint32,ctypes.c_int,ctypes.c_int,ctypes.c_int,ip,ip,up]
    fn.restype=None
    C=reconstruct(fn,band)
    independent(C)
    analyze("band",band,C)
    analyze("in-band target-size priorities",band&priority_r.keys(),C,priority_r)
    extras=(priority_r.keys()|priority_n.keys())-band
    extraC=reconstruct(fn,extras)
    independent(extraC)
    assert all(C[t]==v for t,v in extraC.items() if t in C)
    C.update(extraC)
    analyze("all target-size priorities",priority_r,C,priority_r)
    analyze("all parent-size priorities",priority_n,C,priority_n)
```
