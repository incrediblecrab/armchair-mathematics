```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import subprocess
import numpy as np

tmp = TemporaryDirectory()
src = Path(tmp.name)/"box.cpp"
src.write_text(r'''
#include <array>
#include <vector>
#include <algorithm>
#include <cstdint>
using U=__uint128_t;
using I=__int128_t;
using u=uint64_t;
using i=int64_t;
template<class A,class B> void add(A*a,const B*b,int n,i c){
    if(c==1){for(int j=0;j<n;j++)a[j]+=A(b[j]);}
    else if(c==-1){for(int j=0;j<n;j++)a[j]-=A(b[j]);}
    else{for(int j=0;j<n;j++)a[j]+=A(c)*A(b[j]);}
}
extern "C" void ax(void*a,int w,const void*b,int v,int n,i c){
    if(w==8)add((u*)a,(const i*)b,n,c);
    else if(v==8)add((U*)a,(const i*)b,n,c);
    else add((U*)a,(const I*)b,n,c);
}
extern "C" int bits(const U*a,int n){
    U M=0;
    for(int j=0;j<n;j++)M=std::max(M,(a[j]>>127)?U(0)-a[j]:a[j]);
    u hi=u(M>>64),lo=u(M);
    return hi?128-__builtin_clzll(hi):(lo?64-__builtin_clzll(lo):0);
}
extern "C" int divide(U*a,int n,int total,int nh,const int*h,const i*c){
    const int s=h[0];
    if(c[0]!=1 && c[0]!=-1)return 0;
    for(int j=0;j<s;j++)if(a[j])return 0;
    for(int j=0;j<n;j++){
        U z=c[0]==1?a[s+j]:U(0)-a[s+j];
        a[s+j]=z;
        if(z)for(int l=1;l<nh;l++){
            if(c[l]==1)a[j+h[l]]-=z; else a[j+h[l]]+=z;
        }
    }
    for(int j=s+n;j<total;j++)if(a[j])return 0;
    return 1;
}
template<int L> int norm(const void*f,int w,int size,int n,i*out){
    using V=std::array<u,L>;
    std::vector<V>a(size);
    for(int j=0;j<size;j++){
        I z=w==8?I(((const i*)f)[j]):((const I*)f)[j];
        a[j].fill(z<0?~u(0):0);a[j][0]=u(z);
        if constexpr(L>1)a[j][1]=u(U(z)>>64);
    }
    for(int q=0;q<n;q++,size--){
        V s{};
        for(int j=0;j<size;j++){
            u carry=0;
            for(int l=0;l<L;l++){
                U z=U(a[j][l])+s[l]+carry;
                s[l]=u(z);carry=u(z>>64);
            }
            a[j]=s;
        }
        for(u v:s)if(v)return -2;
    }
    int lo=-1,hi=-1,p=0;
    for(int j=0;j<size;j++){
        if(a[j][L-1]>>63){out[0]=j;return -1;}
        u nz=0;for(u v:a[j])nz|=v;
        if(nz){if(lo<0)lo=j;hi=j;p++;}
    }
    if(lo<0)return -3;
    out[0]=lo;out[1]=hi;out[2]=p;out[3]=i(a[lo][0]);out[4]=i(a[hi][0]);
    for(int l=1;l<L;l++){if(a[lo][l])out[3]=-1;if(a[hi][l])out[4]=-1;}
    return 1;
}
extern "C" int scan(const void*f,int w,int sz,int n,int L,i*out){
#define N(j) case j:return norm<j>(f,w,sz,n,out);
    switch(L){N(1) N(2) N(3) N(4) N(5) N(6) N(7) N(8) N(9) N(10) default:return -4;}
}
''')
so = src.with_suffix(".so")
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(src),"-o",str(so)],check=True)
lib=C.CDLL(str(so))
ptr,ci,cl=C.c_void_p,C.c_int,C.c_int64
lib.ax.argtypes=[ptr,ci,ptr,ci,ci,cl]
lib.ax.restype=None
lib.bits.argtypes=[ptr,ci]
lib.divide.argtypes=[ptr,ci,ci,ci,ptr,ptr]
lib.scan.argtypes=[ptr,ci,ci,ci,ci,ptr]
wide=np.dtype("V16")
def freeze(a):
    if a.itemsize==16:
        b=lib.bits(a.ctypes.data,len(a))
        if b>63: return a,(1<<b)-1
        a=a.view("<i8")[::2].copy()
    return a,max(-int(a.min()),int(a.max()))
def ax(a,b,d,c):
    n=min(len(a)-d,len(b))
    if n>0:
        assert a.itemsize>=b.itemsize
        lib.ax(a.ctypes.data+d*a.itemsize,a.itemsize,b.ctypes.data,b.itemsize,n,c)

@lru_cache(None)
def parts(n,m=100):
    if not n:return ((),)
    return tuple((j,)+p for j in range(min(n,m),0,-1) for p in parts(n-j,j))
@lru_cache(None)
def cross(tau):
    c=Counter()
    for e in product(*(range(v+1) for v in tau)):
        s,h=sum(e),sum(v>0 for v in e)
        if not s:continue
        eta=tuple(sorted((a-b for a,b in zip(tau,e) if a>b),reverse=True))
        for j in range(h+1):c[s,eta,s-h+j]+=(-1)**(h-j)*comb(h,j)
    return [(s,eta,b,v) for (s,eta,b),v in c.items() if v]
@lru_cache(None)
def hlmon(shape,content):
    if not content:return (int(not shape),)
    c=[0]*(1+comb(sum(shape),2))
    for v in product(*(range(lo,hi+1) for hi,lo in zip(shape,shape[1:]+(0,)))):
        if sum(v)+content[-1]!=sum(shape):continue
        nu=tuple(w for w in v if w)
        a=list(hlmon(nu,content[:-1]))
        strip={j for x,y in zip(shape,v) for j in range(y+1,x+1)}
        for j in set(nu):
            if j not in strip and j+1 in strip:
                z=nu.count(j)
                a=[x-y for x,y in zip(a+[0]*z,[0]*z+a)]
        for j,x in enumerate(a):
            if x:c[j]+=x
    while len(c)>1 and not c[-1]:c.pop()
    return tuple(c)

def structure(r):
    lam=(3*r,2*r,r)
    G=list(product(range(r+1),repeat=3))
    head={g:(3*r-g[0],2*r+g[0]-g[1],r+g[1]-g[2]) for g in G}
    V={(g,t):tuple(sorted((w for w in head[g]+t if w),reverse=True))
       for g in G for t in parts(g[2])}
    targets=sorted({v for v in V.values() if v[0]<=3*r and sum(v[:2])<=5*r},reverse=True)
    ops={}
    seen={lam}
    for mu in targets[1:]:
        m=len(mu)
        delta=tuple(reversed(range(m)))
        E=list(zip(lam+(0,)*(m-3),delta))
        u,p=[0]*m,[0]*m
        c=Counter()
        def visit(i,avail,sign,largest):
            if i<0:
                v=tuple(sorted((x for x in u if x),reverse=True))
                if v==mu:return
                assert v in seen
                for x,y in zip(u,p):c[v,x,y]-=sign
                for x,y in E:c[v,x,y]+=sign
                return
            mask=avail & ((1<<(min(m-1,mu[i]+delta[i])+1))-1)
            while mask:
                bit=mask & -mask
                mask-=bit
                j=bit.bit_length()-1
                w=mu[i]+delta[i]-j
                if w>3*r or w+largest>5*r:continue
                u[i],p[i]=w,j
                parity=(avail & (bit-1)).bit_count()&1
                visit(i-1,avail^bit,-sign if parity else sign,max(largest,w))
        visit(m-1,(1<<m)-1,1,0)
        ops[mu]=[(v,x,y,z) for (v,x,y),z in c.items() if z]
        seen.add(mu)
    return lam,G,head,V,targets,ops

def run(r,k,st):
    lam,G,head,V,targets,ops=st
    n=6*r
    D=k*sum(comb(w,2) for w in lam)+10*r
    full=D+3*r+comb(r,2)+1
    seed=np.array([1],dtype=np.int64)
    assert n<63
    for i,w in enumerate(lam):
        for j in range(1,w+1):
            h=k*(w-j)+1+sum(x>=j for x in lam[i+1:])
            a=np.zeros(len(seed)+h,dtype=np.int64)
            a[:len(seed)]=seed
            a[h:]-=seed
            seed=a
    assert len(seed)==D+1
    J={lam:freeze(seed)}
    for mu in targets[1:]:
        m=len(mu)
        den=Counter(k*w+m-1-i for i,w in enumerate(mu))
        den.subtract(k*w+m-1-i for i,w in enumerate(lam+(0,)*(m-3)))
        dd=sorted((d,c) for d,c in den.items() if c)
        assert all(abs(c)==1 for _,c in dd)
        ex=np.array([d for d,c in dd],dtype=np.int32)
        co=np.array([c for d,c in dd],dtype=np.int64)
        terms=Counter()
        for v,x,y,c in ops[mu]:terms[v,k*x+y]+=c
        a=np.zeros(D+1+max(dd[-1][0],max(d for v,d in terms)),dtype=wide)
        bound=0
        for (v,d),c in terms.items():
            if c:
                b,hh=J[v]
                ax(a,b,d,c)
                bound+=abs(c)*hh
        s=dd[0][0]
        assert lib.divide(a.ctypes.data,D+1,len(a),len(dd),ex.ctypes.data,co.ctypes.data)==1
        J[mu]=freeze(a[s:s+D+1])
        # Exact identity certificate after arithmetic modulo 2^128.
        assert bound+len(dd)*J[mu][1]<1<<128,("identity",r,k,mu,bound,J[mu][1])
    maxbits=max(h.bit_length() for _,h in J.values())
    zero=(np.zeros(1,dtype=np.int64),0)
    P={key:J.get(v,zero) for key,v in V.items()}
    J.clear()
    def lin(terms):
        bound=sum(abs(c)*hh for (b,hh),d,c in terms)
        assert bound<1<<127
        a=np.zeros(full,dtype=np.int64 if bound<1<<63 else wide)
        for (b,hh),d,c in terms:
            if hh and c:ax(a,b,d,c)
        return freeze(a)
    for i,j in ((0,1),(0,2),(1,2)):
        for g in reversed(G):
            cap=min(g[i:j])
            if not cap:continue
            pp=[g[:i]+tuple(z-s for z in g[i:j])+g[j:] for s in range(1,cap+1)]
            for tau in parts(g[2]):
                tt=[(P[g,tau],0,1)]
                for s,g0 in enumerate(pp,1):
                    tt.extend(((P[g0,tau],s,1),(P[g0,tau],s-1,-1)))
                P[g,tau]=lin(tt)
    for i in range(3):
        for g in reversed(G):
            cap=min(g[i:])
            if not cap:continue
            pp=[None]+[g[:i]+tuple(z-s for z in g[i:]) for s in range(1,cap+1)]
            for tau in parts(g[2]):
                tt=[(P[g,tau],0,1)]
                tt.extend((P[pp[s],eta],b,c) for s,eta,b,c in cross(tau) if s<=cap)
                P[g,tau]=lin(tt)
    totals=[0,0,0,0]
    bylen=Counter()
    example=None
    for g in G:
        w=head[g]
        if w!=tuple(sorted(w,reverse=True)):continue
        tail={}
        for tau in parts(g[2]):
            tt=[(P.pop((g,tau)),0,1)]
            for sig,poly in tail.items():
                tt.extend((poly,j,-c) for j,c in enumerate(hlmon(sig,tau)) if c)
            f,hh=tail[tau]=lin(tt)
            if tau and w[-1]<tau[0]:continue
            L=((hh*comb(full+n,n)).bit_length()+64)//64
            out=np.zeros(5,dtype=np.int64)
            res=lib.scan(f.ctypes.data,f.itemsize,len(f),n,L,out.ctypes.data)
            mu=tuple(x for x in w+tau if x)
            if res==-1:
                d=int(out[0])
                raw=f.tobytes()
                coef=sum(int.from_bytes(raw[i*f.itemsize:(i+1)*f.itemsize],"little",signed=True)
                         *comb(d-i+n-1,n-1) for i in range(d+1))
                print("CANDIDATE",lam,mu,k,d,coef,flush=True)
                return False
            assert res==1,(r,k,mu,L,res)
            lo,hi,nn,vlo,vhi=map(int,out)
            totals[0]+=1
            totals[1]+=full-n
            totals[2]+=nn
            totals[3]+=hi-lo+1-nn
            bylen[len(mu)]+=1
            if mu==(2*r,2*r,r)+(1,)*r:example=(lo,hi,vlo,vhi)
    assert totals[0]==len(targets)
    print("r,k",r,k,"targets/degrees/positive/holes",totals,"length counts",sorted(bylen.items()),
          "max J bits",maxbits,"split-tail corner",example,"seconds",round(monotonic()-start,1),flush=True)
    return True

start=monotonic()
for r in (7,8):
    st=structure(r)
    print("prepared",r,len(st[4]),round(monotonic()-start,1),flush=True)
    for k in sorted({2,3,4,r,r+1,2*r+1}):
        if not run(r,k,st):raise SystemExit
tmp.cleanup()
```
