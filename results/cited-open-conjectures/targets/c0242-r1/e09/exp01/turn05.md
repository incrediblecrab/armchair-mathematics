```python
import ctypes as C
import subprocess, tempfile
from pathlib import Path
from itertools import groupby
from math import comb
from fractions import Fraction
from time import monotonic
from sympy import primerange

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint64_t;
using I=uint32_t;
struct E { U k; I m; };
struct Join {
    int p;
    U bias;
    Join(int p):p(p),bias(0x0001000100010001ULL*(32768-p)) {}
    U add(U x,U y) const {
        U s=x+y;
        return s-((((s+bias)&0x8000800080008000ULL)>>15)*p);
    }
    std::vector<E> tab(const U *c,int n,int shift){
        std::vector<E> a(1u<<n);
        for(int j=0;j<n;++j)
            for(I i=0;i<(1u<<j);++i)
                a[i+(1u<<j)]={add(a[i].k,c[j]),a[i].m|(1u<<(j+shift))};
        return a;
    }
    struct Side { std::vector<E> a,b; std::vector<I> pos; };
    Side side(const U *c,int n){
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
    template<class F> void ranges(const Side &v,int lo,int hi,U off,F f){
        for(E x:v.a){
            x.k=add(x.k,off);
            int l=lo-int(x.k&65535);
            if(l<0)l+=p;
            int h=l+hi-lo;
            f(x,v.pos[l],v.pos[std::min(h,p)]);
            if(h>p)f(x,v.pos[0],v.pos[h-p]);
        }
    }
    static U hash(U k){
        k^=k>>30; k*=0xbf58476d1ce4e5b9ULL;
        k^=k>>27; k*=0x94d049bb133111ebULL;
        return k^(k>>31);
    }
    int solve(int n,const U*c,int nt,const U*off,U*out,int cap){
        int m=n/2, bins=std::min(p,1<<std::max(0,m-17));
        auto l=side(c,m),r=side(c+m,n-m);
        int count=0;
        for(int z=0;z<bins;++z){
            int lo=z*p/bins,hi=(z+1)*p/bins;
            size_t num=0;
            ranges(l,lo,hi,0,[&](E,I i,I j){num+=j-i;});
            if(!num)continue;
            size_t size=2;
            while(size<2*num)size*=2;
            std::vector<U> keys(size,~U(0));
            std::vector<I> masks(size);
            ranges(l,lo,hi,0,[&](E x,I i,I j){
                for(;i<j;++i){
                    E y=l.b[i]; U k=add(x.k,y.k); size_t b=hash(k)&(size-1);
                    while(keys[b]!=~U(0))b=(b+1)&(size-1);
                    keys[b]=k;masks[b]=x.m|y.m;
                }
            });
            for(int t=0;t<nt;++t)ranges(r,lo,hi,off[t],[&](E x,I i,I j){
                for(;i<j;++i){
                    E y=r.b[i]; U k=add(x.k,y.k); size_t b=hash(k)&(size-1);
                    while(keys[b]!=~U(0)){
                        if(keys[b]==k){
                            if(count>=cap)return;
                            out[2*count]=t;
                            out[2*count+1]=U(masks[b])|(U(x.m|y.m)<<m);
                            ++count;
                        }
                        b=(b+1)&(size-1);
                    }
                }
            });
            if(count>=cap)return -1;
        }
        return count;
    }
};
extern "C" int solve(int p,int n,const U*c,int nt,const U*off,U*out,int cap){
    return Join(p).solve(n,c,nt,off,out,cap);
}
'''

def pos(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def block(i,l):
    return ((1<<l)-1)<<i

def intervals(K):
    return [(v[0],v[-1]) for _,g in groupby(enumerate(pos(K)),lambda t:t[1]-t[0])
            for v in [[k for _,k in g]]]

def pack(v):
    return sum(x<<(16*s) for s,x in enumerate(v))

def matches(p,cols,offs):
    mid=len(cols)//2
    enc=[pack(tuple((v if i<mid else -v)%p for v in col)) for i,col in enumerate(cols)]
    neg=[pack(tuple(-v%p for v in off)) for off in offs]
    u=C.c_uint64
    cc=(u*len(enc))(*enc)
    oo=(u*len(neg))(*neg)
    cap=8192
    while True:
        buf=(u*(2*cap))()
        cnt=kernel(p,len(enc),cc,len(neg),oo,buf,cap)
        if cnt>=0:
            return [(buf[2*j],buf[2*j+1]) for j in range(cnt)]
        cap*=2

def run(n,deadline):
    K=(block(0,n-7789+1)|block(7789,n-7789+1)|block(3907,n-7814+1)
       |block(1031,n-8248+1)|block(7217,n-8248+1))
    states=[0]
    pats=[b for b in range(512) if sum((-1)**j*comb(8,j)*(b>>j&1) for j in range(9))==0]
    ties=[]
    for s in range(n-8248+1):
        lift=lambda b:sum(1<<(s+1031*j) for j in pos(b))
        ties.append((lift(511),[lift(b) for b in pats]))
    specs={}
    for p0 in primerange(3000,7789):
        p=int(p0)
        a,r=divmod(n-3,p)
        if a in (1,2) and r+3<p:
            sup=sum(block(j*p,r+4) for j in range(a+1))
            if sup&~K: specs[p]=sup
    while specs:
        p=min(specs,key=lambda t:((specs[t]&~K).bit_count(),-t))
        sup=specs.pop(p)
        free=list(pos(sup&~K))
        d=len(free)
        a,r=divmod(n-3,p)
        c=[1]
        for j in range(1,r+1):
            c.append(-c[-1]*(r-j+1)*pow(j,-1,p)%p)
        def col(k):
            j,i=divmod(k,p)
            b=(-1)**j*comb(a,j)
            return tuple(b*c[i-s]%p if 0<=i-s<=r else 0 for s in range(4))
        groups={}
        for B in states:
            vs=list(map(col,pos(B&sup)))
            off=tuple(sum(v[s] for v in vs)%p for s in range(4))
            groups.setdefault(off,[]).append(B)
        work=(1<<(d//2))+len(groups)*(1<<((d+1)//2))
        if d>60 or work>2_500_000_000 or monotonic()+max(2,work/12_000_000)>deadline:
            print("FRONTIER",n,"p",p,"free",d,"offsets",len(groups),"known",intervals(K),
                  "states",len(states),"one supports",[intervals(B) for B in states[:3]],flush=True)
            return
        cols=list(map(col,free))
        offs=list(groups)
        before=monotonic()
        hit=matches(p,cols,offs)
        K|=sup
        out=[]
        for t,mask in hit:
            ix=list(pos(mask))
            off=offs[t]
            assert all((off[s]+sum(cols[i][s] for i in ix))%p==0 for s in range(4))
            add=sum(1<<free[i] for i in ix)
            for B in groups[off]:
                G=B|add
                if all(any(not ((G^opt)&K&tm) for opt in opts) for tm,opts in ties):
                    out.append(G)
        prev=len(states)
        states=out
        assert 0 in states and len(set(states))==len(states)
        if d or len(states)!=prev:
            print(n,p,"free",d,"parents",prev,"offsets",len(offs),"matches",len(states),
                  "seconds",round(monotonic()-before,2),flush=True)
        if states==[0]:
            t=n//2
            while t>=0 and K>>t&K>>(n-t)&1: t-=1
            if t<0:
                print("CLOSED constant",n,flush=True)
                return
            q=Fraction(t,n-t+1)
            bound=q/(1-q*q)+Fraction(2,n-2*t)*q*(1+q*q)/(1-q*q)**2
            if bound<1:
                print("CLOSED",n,"T",t,"bound",bound,"zeros",intervals(K),flush=True)
                return

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'j.cpp').write_text(src)
    subprocess.run(['c++','-O3','-std=c++17','-shared','-fPIC',str(path/'j.cpp'),'-o',str(path/'j.so')],check=True)
    lib=C.CDLL(str(path/'j.so'))
    kernel=lib.solve
    ptr=C.POINTER(C.c_uint64)
    kernel.argtypes=[C.c_int,C.c_int,ptr,C.c_int,ptr,ptr,C.c_int]
    kernel.restype=C.c_int
    p=7
    cols=[(i%3,i%4,0,i%5) for i in range(13)]
    offs=[(0,0,0,0),(2,3,0,4),(1,5,0,2)]
    brute=[(t,m) for m in range(1<<len(cols)) for t,v in enumerate(offs)
           if all((v[s]+sum(cols[j][s] for j in pos(m)))%p==0 for s in range(4))]
    assert sorted(matches(p,cols,offs))==sorted(brute)
    end=monotonic()+272
    run(8249,end)
    if monotonic()+95<end:
        run(8251,end)
```
