```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from time import monotonic
from tempfile import TemporaryDirectory
from pathlib import Path
import ctypes as ct
import subprocess
import numpy as np

tmp = TemporaryDirectory()
src = Path(tmp.name)/"poly.cpp"
src.write_text(r'''
#include <array>
#include <vector>
#include <cstdint>
#include <algorithm>
using U=uint64_t;
using I=int64_t;
extern "C" int quotient(U*a,U*q,int n,int top,int s,int l,int*h,I*c){
    if(c[0]!=1 && c[0]!=-1)return 0;
    for(int i=0;i<s;i++)if(a[i])return 0;
    for(int i=0;i<n;i++){
        U z=a[i+s]*U(c[0]);
        q[i]=z;
        if(z)for(int j=1;j<l;j++)a[i+h[j]]-=z*U(c[j]);
    }
    for(int i=s+n;i<top;i++)if(a[i])return 0;
    return 1;
}
extern "C" void axpy(U*a,const U*b,int n,I c){
    if(c==1){for(int i=0;i<n;i++)a[i]+=b[i];}
    else if(c==-1){for(int i=0;i<n;i++)a[i]-=b[i];}
    else{for(int i=0;i<n;i++)a[i]+=U(c)*b[i];}
}
template<int L> int scan(const I*f,int size,int n,I*out){
    using V=std::array<U,L>;
    std::vector<V>a(size);
    for(int i=0;i<size;i++){
        a[i].fill(f[i]<0 ? ~U(0):0);a[i][0]=U(f[i]);
    }
    for(int j=0;j<n;j++,size--){
        V s{};
        for(int i=0;i<size;i++){
            U carry=0;
            for(int z=0;z<L;z++){
                __uint128_t v=__uint128_t(a[i][z])+s[z]+carry;
                s[z]=U(v);carry=U(v>>64);
            }
            a[i]=s;
        }
        for(U v:s)if(v)return -2;
    }
    int lo=-1,hi=-1,p=0;
    for(int i=0;i<size;i++){
        if(a[i][L-1]>>63){out[0]=i;return -1;}
        bool nz=false;for(U v:a[i])nz|=v!=0;
        if(nz){if(lo<0)lo=i;hi=i;p++;}
    }
    if(lo<0)return -3;
    out[0]=lo;out[1]=hi;out[2]=p;
    out[3]=I(a[lo][0]);out[4]=I(a[hi][0]);
    for(int j=1;j<L;j++){
        if(a[lo][j])out[3]=-1;
        if(a[hi][j])out[4]=-1;
    }
    return 1;
}
extern "C" int norm(const I*f,int size,int n,int limbs,I*out){
    switch(limbs){
    case 1:return scan<1>(f,size,n,out);case 2:return scan<2>(f,size,n,out);
    case 3:return scan<3>(f,size,n,out);case 4:return scan<4>(f,size,n,out);
    case 5:return scan<5>(f,size,n,out);case 6:return scan<6>(f,size,n,out);
    case 7:return scan<7>(f,size,n,out);case 8:return scan<8>(f,size,n,out);
    default:return -4;
    }
}
''')
so = src.with_suffix(".so")
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(src),"-o",str(so)],check=True)
lib = ct.CDLL(str(so))
ptr,ci,cl = ct.c_void_p,ct.c_int,ct.c_int64
lib.axpy.argtypes = [ptr,ptr,ci,cl]
lib.axpy.restype = None
lib.quotient.argtypes = [ptr,ptr,ci,ci,ci,ci,ptr,ptr]
lib.norm.argtypes = [ptr,ci,ci,ci,ptr]
def addr(a): return a.ctypes.data
def axpy(a,b,d,c):
    length = min(len(a)-d,len(b))
    if length>0:
        lib.axpy(addr(a)+8*d,addr(b),length,c)
def height(a): return max(-int(a.min()),int(a.max()))

@lru_cache(None)
def parts(n,m=100):
    if n==0: return ((),)
    return tuple((j,)+p for j in range(min(n,m),0,-1) for p in parts(n-j,j))

@lru_cache(None)
def cross(tau):
    C = Counter()
    for e in product(*(range(v+1) for v in tau)):
        s,h = sum(e),sum(v>0 for v in e)
        if not s: continue
        eta = tuple(sorted((a-b for a,b in zip(tau,e) if a>b),reverse=True))
        for j in range(h+1):
            C[s,eta,s-h+j] += (-1)**(h-j)*comb(h,j)
    return [(s,eta,b,c) for (s,eta,b),c in C.items() if c]

@lru_cache(None)
def hlmon(shape,content):
    if not content: return (int(not shape),)
    C = [0]*(1+comb(sum(shape),2))
    for v in product(*(range(lo,hi+1) for hi,lo in zip(shape,shape[1:]+(0,)))):
        if sum(v)+content[-1]!=sum(shape): continue
        nu = tuple(w for w in v if w)
        a = list(hlmon(nu,content[:-1]))
        new = {j for x,y in zip(shape,v) for j in range(y+1,x+1)}
        for j in set(nu):
            if j not in new and j+1 in new:
                b = nu.count(j)
                a = [x-y for x,y in zip(a+[0]*b,[0]*b+a)]
        for i,c in enumerate(a):
            if c: C[i]+=c
    while len(C)>1 and not C[-1]: C.pop()
    return tuple(C)

def structure(r):
    lam = (3*r,2*r,r)
    G = list(product(range(r+1),repeat=3))
    def head(g):
        a,b,c = g
        return (3*r-a,2*r+a-b,r+b-c)
    V = {(g,tau):tuple(sorted((w for w in head(g)+tau if w),reverse=True))
         for g in G for tau in parts(g[2])}
    targets = sorted({v for v in V.values() if v[0]<=3*r and sum(v[:2])<=5*r},reverse=True)
    ops = {}
    seen = {lam}
    for mu in targets[1:]:
        m = len(mu)
        delta = tuple(reversed(range(m)))
        lm = lam+(0,)*(m-3)
        E = list(zip(lm,delta))
        u,p = [0]*m,[0]*m
        C = Counter()
        def visit(i,avail,sign,largest,second):
            if i<0:
                nu = tuple(sorted((x for x in u if x),reverse=True))
                if nu==mu: return
                assert nu in seen,(mu,nu)
                for x,y in zip(u,p): C[nu,x,y] -= sign
                for x,y in E: C[nu,x,y] += sign
                return
            mask = avail & ((1 << (min(m-1,mu[i]+delta[i])+1))-1)
            while mask:
                bit = mask & -mask
                mask -= bit
                j = bit.bit_length()-1
                w = mu[i]+delta[i]-j
                if w>3*r or w+largest>5*r: continue
                u[i],p[i] = w,j
                parity = (avail & (bit-1)).bit_count() & 1
                visit(i-1,avail^bit,-sign if parity else sign,
                      max(largest,w),max(second,min(largest,w)))
        visit(m-1,(1<<m)-1,1,0,0)
        ops[mu] = [(v,x,y,c) for (v,x,y),c in C.items() if c]
        seen.add(mu)
    return lam,G,V,targets,ops,head

def run(r,k,st):
    lam,G,V,targets,ops,head = st
    D = k*sum(comb(w,2) for w in lam)+10*r
    full = D+3*r+comb(r,2)+1
    seed = np.array([1],dtype=np.int64)
    for i,w in enumerate(lam):
        for j in range(1,w+1):
            h=k*(w-j)+1+sum(x>=j for x in lam[i+1:])
            a=np.zeros(len(seed)+h,dtype=np.int64)
            a[:len(seed)]=seed
            a[h:]-=seed
            seed=a
    assert len(seed)==D+1 and 6*r<63
    J, ht = {lam:seed},{lam:height(seed)}
    for mu in targets[1:]:
        m=len(mu)
        den=Counter(k*w+m-1-i for i,w in enumerate(mu))
        den.subtract(k*w+m-1-i for i,w in enumerate(lam+(0,)*(m-3)))
        dd=sorted((d,c) for d,c in den.items() if c)
        ex=np.array([d for d,c in dd],dtype=np.int32)
        co=np.array([c for d,c in dd],dtype=np.int64)
        terms=Counter()
        for v,x,y,c in ops[mu]:
            terms[v,k*x+y]+=c
        rhs=np.zeros(D+1+max(int(ex[-1]),max(d for v,d in terms)),dtype=np.int64)
        bnd=0
        for (v,d),c in terms.items():
            if c:
                axpy(rhs,J[v],d,c)
                bnd+=abs(c)*ht[v]
        a=np.empty(D+1,dtype=np.int64)
        assert lib.quotient(addr(rhs),addr(a),len(a),len(rhs),int(ex[0]),len(ex),
                            addr(ex),addr(co))==1,(r,k,mu)
        J[mu]=a
        ht[mu]=height(a)
        assert bnd+ht[mu]*sum(abs(c) for _,c in dd)<1<<64,("identity bound",r,k,mu)
    P={}
    for key,v in V.items():
        a=np.zeros(full,dtype=np.int64)
        if v in J: a[:D+1]=J[v]
        P[key]=a
    J.clear()
    amp=max(ht.values())
    for i,j in ((0,1),(0,2),(1,2)):
        shift=tuple(int(i<=u<j) for u in range(3))
        edges=[(g,tuple(a-b for a,b in zip(g,shift))) for g in G if min(g[i:j])>0]
        assert amp*(2*r+1)<1<<63
        for g,g0 in reversed(edges):
            for tau in parts(g[2]): axpy(P[g,tau],P[g0,tau],0,-1)
        for g,g0 in edges:
            for tau in parts(g[2]): axpy(P[g,tau],P[g0,tau],1,1)
        amp=max(map(height,P.values()))
    for i in range(3):
        assert amp*3**r<1<<63,("cross bound",r,k,i,amp)
        for g in reversed(G):
            cap=min(g[i:])
            if not cap: continue
            prev=[None]+[g[:i]+tuple(x-s for x in g[i:]) for s in range(1,cap+1)]
            for tau in parts(g[2]):
                a=P[g,tau]
                for s,eta,b,c in cross(tau):
                    if s<=cap: axpy(a,P[prev[s],eta],b,c)
        amp=max(map(height,P.values()))
    n=6*r
    totals=[0,0,0,0]
    bylen=Counter()
    example=None
    for g in G:
        w=head(g)
        if w!=tuple(sorted(w,reverse=True)): continue
        tail={}
        for tau in parts(g[2]):
            f=P[g,tau]
            bnd=height(f)
            for sig,(a,hh) in tail.items():
                for j,c in enumerate(hlmon(sig,tau)):
                    if c:
                        axpy(f,a,j,-c)
                        bnd+=abs(c)*hh
            assert bnd<1<<63
            hh=height(f)
            tail[tau]=f,hh
            if tau and w[-1]<tau[0]: continue
            # At every partial-sum stage every coefficient is bounded by
            # ||f||_infty binom(full+n,n), so fixed limbs here are exact.
            L=((hh*comb(full+n,n)).bit_length()+1+63)//64
            ans=np.zeros(5,dtype=np.int64)
            res=lib.norm(addr(f),len(f),n,L,addr(ans))
            mu=tuple(x for x in w+tau if x)
            if res==-1:
                d=int(ans[0])
                cert=sum(int(f[i])*comb(d-i+n-1,n-1) for i in range(d+1))
                print("CANDIDATE",lam,mu,k,d,cert,flush=True)
                return False
            assert res==1,(r,k,mu,L,res)
            lo,hi,nn,vlo,vhi=map(int,ans)
            totals[0]+=1
            totals[1]+=full-n
            totals[2]+=nn
            totals[3]+=hi-lo+1-nn
            bylen[len(mu)]+=1
            if mu==(2*r,2*r,r)+(1,)*r:
                example=(lo,hi,vlo,vhi)
    assert totals[0]==len(targets)
    print("r,k",r,k,"targets/degrees/positive/holes",totals,"length counts",sorted(bylen.items()),
          "split-tail corner",example,"seconds",round(monotonic()-start,1),flush=True)
    return True

start=monotonic()
for r in (7,8):
    st=structure(r)
    print("prepared",r,len(st[3]),"time",round(monotonic()-start,1),flush=True)
    for k in sorted({2,3,4,r,r+1,2*r+1}):
        if not run(r,k,st): raise SystemExit
tmp.cleanup()
```
