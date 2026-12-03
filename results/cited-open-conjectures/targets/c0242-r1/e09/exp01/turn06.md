```python
import ctypes as C
import subprocess
import tempfile
from fractions import Fraction
from itertools import groupby
from math import comb
from pathlib import Path
from time import monotonic
from sympy import primerange

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t;
using I=uint32_t;
struct E { U k; I mask; };
struct Join {
    int p;
    U bias;
    Join(int p):p(p),bias(0x0001000100010001ULL*(32768-p)) {}
    U add(U x,U y) const {
        U s=x+y;
        return s-((((s+bias)&0x8000800080008000ULL)>>15)*p);
    }
    std::vector<E> tab(const U *c,int n,int shift){
        std::vector<E> v(1u<<n);
        for(int j=0;j<n;++j)
            for(I i=0;i<(1u<<j);++i)
                v[i+(1u<<j)]={add(v[i].k,c[j]),v[i].mask|(1u<<(shift+j))};
        return v;
    }
    struct Side { std::vector<E> a,b; std::vector<I> pos; };
    Side side(const U*c,int n){
        int h=n/2;
        Side v{tab(c,h,0),tab(c+h,n-h,h),std::vector<I>(p+1)};
        std::sort(v.b.begin(),v.b.end(),[](E x,E y){return (x.k&65535)<(y.k&65535);});
        I j=0;
        for(int i=0;i<=p;++i){
            while(j<v.b.size() && int(v.b[j].k&65535)<i)++j;
            v.pos[i]=j;
        }
        return v;
    }
    template<class F> void visit(const Side &v,int lo,int hi,U off,F f){
        for(E x:v.a){
            x.k=add(x.k,off);
            int i=lo-int(x.k&65535);
            if(i<0)i+=p;
            int j=i+hi-lo;
            f(x,v.pos[i],v.pos[std::min(j,p)]);
            if(j>p)f(x,v.pos[0],v.pos[j-p]);
        }
    }
    static U hash(U k){
        k^=k>>30;k*=0xbf58476d1ce4e5b9ULL;
        k^=k>>27;k*=0x94d049bb133111ebULL;
        return k^(k>>31);
    }
    int solve(int n,int m,const U*c,int nt,const U*off,U*out,int cap){
        auto l=side(c,m),r=side(c+m,n-m);
        int bins=std::min(p,1<<std::max(0,m-17)),count=0;
        for(int z=0;z<bins;++z){
            int lo=z*p/bins,hi=(z+1)*p/bins;
            size_t num=0;
            visit(l,lo,hi,0,[&](E,I i,I j){num+=j-i;});
            if(!num)continue;
            size_t size=2;
            while(size<2*num)size*=2;
            std::vector<U> keys(size,~U(0));
            std::vector<I> masks(size);
            visit(l,lo,hi,0,[&](E x,I i,I j){
                for(;i<j;++i){
                    E y=l.b[i];U k=add(x.k,y.k);size_t b=hash(k)&(size-1);
                    while(keys[b]!=~U(0))b=(b+1)&(size-1);
                    keys[b]=k;masks[b]=x.mask|y.mask;
                }
            });
            for(int t=0;t<nt && count<cap;++t)visit(r,lo,hi,off[t],[&](E x,I i,I j){
                for(;i<j && count<cap;++i){
                    E y=r.b[i];U k=add(x.k,y.k);size_t b=hash(k)&(size-1);
                    while(keys[b]!=~U(0) && count<cap){
                        if(keys[b]==k){
                            out[2*count]=t;
                            out[2*count+1]=U(masks[b])|(U(x.mask|y.mask)<<m);
                            ++count;
                        }
                        b=(b+1)&(size-1);
                    }
                }
            });
            if(count==cap)return -1;
        }
        return count;
    }
};
extern "C" int solve(int p,int n,int m,const U*c,int t,const U*off,U*out,int cap){
    return Join(p).solve(n,m,c,t,off,out,cap);
}
'''

def pos(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def intervals(K):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(pos(K)),lambda t:t[1]-t[0])
            for g in [[v for _,v in it]]]

def pack(v):
    return sum(int(x)<<(16*j) for j,x in enumerate(v))

def matches(p,cols,offs):
    n=len(cols)
    cand=range(max(0,n-30),min(n,30)+1)
    def cost(m):
        bins=min(p,1<<max(0,m-17))
        return (1<<m)+len(offs)*((1<<(n-m))+bins*(1<<((n-m)//2)))
    mid=min(cand,key=cost)
    enc=[pack([(x if i<mid else -x)%p for x in v]) for i,v in enumerate(cols)]
    neg=[pack([-x%p for x in v]) for v in offs]
    u=C.c_uint64
    cc=(u*n)(*enc)
    oo=(u*len(neg))(*neg)
    cap=4096
    while True:
        buf=(u*(2*cap))()
        ct=kernel(p,n,mid,cc,len(neg),oo,buf,cap)
        if ct>=0:
            return [(buf[2*j],buf[2*j+1]) for j in range(ct)]
        cap*=2

def run(n,deadline):
    m=n-3
    K=1
    states=[0]
    W=[1]
    for i in range(1,m+1):
        W.append((-W[-1]*(m-i+1))//i)
    assert W[-1]==(-1)**m and sum(W)==0
    def support(p):
        a,r=divmod(m,p)
        assert a<p and r+3<p
        return sum(((1<<(r+4))-1)<<(j*p) for j in range(a+1))
    ties=[]
    def step(p,sup):
        nonlocal states,K
        free=list(pos(sup&~K))
        def col(k):
            return tuple(W[k-s]%p if 0<=k-s<=m else 0 for s in range(4))
        groups={}
        for B in states:
            vs=[col(k) for k in pos(B&sup)]
            off=tuple(sum(v[s] for v in vs)%p for s in range(4))
            groups.setdefault(off,[]).append(B)
        offs=list(groups)
        cols=list(map(col,free))
        assert len(cols)<=60,(n,p,len(cols))
        K|=sup
        out=[]
        for t,mask in matches(p,cols,offs):
            ix=list(pos(mask))
            assert all((offs[t][s]+sum(cols[i][s] for i in ix))%p==0 for s in range(4))
            add=sum(1<<free[i] for i in ix)
            for B in groups[offs[t]]:
                G=B|add
                if all(any(not ((G^v)&K&tm) for v in opts) for tm,opts in ties):
                    out.append(G)
        states=out
        assert 0 in states and len(states)==len(set(states))
        if p in (8147,4111,4073,8123,3989,7963,3889,7759,6917,6911,3271,3259,3137,3121):
            print(n,p,"free",len(free),"matches",len(states),flush=True)

    for p0 in reversed(list(primerange(8147,n-2))):
        p=int(p0)
        step(p,support(p))
    pats=[b for b in range(512) if sum((-1)**j*comb(8,j)*(b>>j&1) for j in range(9))%1031==0]
    assert len(pats)==6
    for s in range(n-8248+1):
        def lift(b):
            return sum(1<<(s+1031*j) for j in pos(b))
        ties.append((lift(511),[lift(b) for b in pats]))
    states=[B for B in states if all(any(not ((B^v)&tm&K) for v in opts) for tm,opts in ties)]
    assert states==[0]
    for tm,opts in ties:
        compatible=[v for v in opts if not (v&K&tm)]
        assert compatible and 0 in compatible
        possibly_one=0
        for v in compatible:
            possibly_one|=v
        K|=tm&~possibly_one
    for p in (4111,4099,4093,4091,4079,4073,8123):
        step(p,support(p))

    specs={}
    for p0 in primerange(3000,8123):
        p=int(p0)
        a,r=divmod(m,p)
        if a in (1,2) and r+3<p:
            sup=support(p)
            if sup&~K:
                specs[p]=sup
    while specs:
        p=min(specs,key=lambda t:((specs[t]&~K).bit_count(),-t))
        sup=specs.pop(p)
        d=(sup&~K).bit_count()
        if d>60 or monotonic()>deadline:
            print("FRONTIER",n,p,d,len(states),intervals(K),flush=True)
            return
        if d or states!=[0]:
            step(p,sup)
        if states!=[0]:
            continue
        # For even n, the prefix through N=n-1 has degree <= n-4=N-3.
        # Its M0,M1 vanish too; the omitted bit F(n) is already known zero.
        N=n if n%2 else n-1
        assert (K>>n)&1
        T=N//2
        while T>=0 and K>>T&K>>(N-T)&1:
            T-=1
        if T<0:
            print("CLOSED complete constant",n,flush=True)
            return
        q=Fraction(T,N-T+1)
        bound=q/(1-q*q)+Fraction(2,N-2*T)*q*(1+q*q)/(1-q*q)**2
        if bound<1:
            print("CLOSED",n,"odd test row",N,"T",T,"bound",bound,"zeros",intervals(K),flush=True)
            return

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'j.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(path/'j.cpp'),'-o',str(path/'j.so')],check=True)
    lib=C.CDLL(str(path/'j.so'))
    kernel=lib.solve
    ptr=C.POINTER(C.c_uint64)
    kernel.argtypes=[C.c_int,C.c_int,C.c_int,ptr,C.c_int,ptr,ptr,C.c_int]
    kernel.restype=C.c_int
    cols=[(i%3,i%4,0,i%5) for i in range(12)]
    offs=[(a,b,0,(a+b)%7) for a in range(7) for b in range(5)]
    brute=[(t,x) for x in range(1<<len(cols))
           for v in [tuple(sum(cols[i][s] for i in pos(x))%7 for s in range(4))]
           for t,o in enumerate(offs) if all((a+b)%7==0 for a,b in zip(v,o))]
    assert sorted(matches(7,cols,offs))==sorted(brute)
    end=monotonic()+274
    for n in (8251,8248,8250):
        if monotonic()+58>end:
            print("DEFER",n,flush=True)
        else:
            run(n,end)
```
