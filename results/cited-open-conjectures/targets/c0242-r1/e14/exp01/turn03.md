```python
import ctypes as ct
import subprocess, tempfile, time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
from sympy import primerange

# The preceding exact seed run left just the all-zero assignment on every
# exposed bit, on all four rows. Continue from those bits, not from a
# hypothesis about any unexposed bit.
work = tempfile.TemporaryDirectory()
libpath = Path(work.name) / "join.so"
src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
#include <cmath>
using U=uint64_t;
using I=uint32_t;
using namespace std;
static const U lanes=0x0001000100010001ULL;
static inline U add(U x,U y,unsigned p){
    U z=x+y, f=((z+(32768-p)*lanes)&(32768*lanes))>>15;
    return z-f*p;
}
static inline U neg(U x,unsigned p){
    U y=0;
    for(int s=0;s<64;s+=16){U v=(x>>s)&65535; if(v)y|=U(p-v)<<s;}
    return y;
}
static inline U hashkey(U x){
    x^=x>>29; x*=0x9e3779b97f4a7c15ULL; return x^(x>>32);
}
static vector<U> sums(const U* c,int n,unsigned p,bool negative){
    vector<U> v(size_t(1)<<n);
    for(int j=0;j<n;j++){
        U z=negative?neg(c[j],p):c[j]; size_t h=size_t(1)<<j;
        for(size_t i=0;i<h;i++)v[h+i]=add(v[i],z,p);
    }
    return v;
}
struct E {U key,mask; int next;};
struct Item {U key; I mask;};
struct Buckets{
    vector<I> start;
    vector<Item> data;
    Buckets(const vector<U>& v,int p):start(p+1),data(v.size()){
        for(auto x:v)start[(x&65535)+1]++;
        for(int i=1;i<=p;i++)start[i]+=start[i-1];
        auto pos=start;
        for(I i=0;i<v.size();i++)data[pos[v[i]&65535]++]={v[i],i};
    }
};
using emit=void(*)(int,U);
extern "C" void join(int n,const U* c,unsigned p,int ng,const U* ts,emit output){
    int g=0;while((1ULL<<g)<(unsigned)ng)g++;
    int l=min(n,(n+g+1)/2);
    if(ng>=8)l=min(l,23);
    int r=n-l;
    if(n<=39 || (ng>=8 && r<=24)){
        auto left=sums(c,l,p,false),right=sums(c+l,r,p,true);
        size_t h=1;while(h<left.size()*2)h*=2;
        vector<int> heads(h,-1),link(left.size());
        for(I i=0;i<left.size();i++){
            auto b=hashkey(left[i])&(h-1);link[i]=heads[b];heads[b]=i;
        }
        for(int t=0;t<ng;t++)for(I j=0;j<right.size();j++){
            U z=add(right[j],ts[t],p);
            for(int i=heads[hashkey(z)&(h-1)];i!=-1;i=link[i])
                if(left[i]==z)output(t,U(i)|(U(j)<<l));
        }
        return;
    }
    // Shard the full meet-in-the-middle by the first residue, without
    // discarding collisions. The other three residues are exact hash keys.
    int a=l/2,b=l-a,d=r/2,e=r-d;
    auto A=sums(c,a,p,false),C=sums(c+l,d,p,true);
    Buckets B(sums(c+a,b,p,false),p),D(sums(c+l+d,e,p,true),p);
    size_t avg=(size_t(1)<<l)/p+1,h=16;while(h<avg*2)h*=2;
    vector<int> heads(h);vector<E> tab;tab.reserve(avg*2+128);
    for(unsigned z=0;z<p;z++){
        fill(heads.begin(),heads.end(),-1);tab.clear();
        for(I i=0;i<A.size();i++){
            U x=A[i];int v=int(z)-int(x&65535);if(v<0)v+=p;
            for(I j=B.start[v];j<B.start[v+1];j++){
                auto it=B.data[j];U key=add(x,it.key,p)>>16;
                auto k=hashkey(key)&(h-1);
                tab.push_back({key,U(i)|(U(it.mask)<<a),heads[k]});
                heads[k]=int(tab.size())-1;
            }
        }
        for(int t=0;t<ng;t++)for(I i=0;i<C.size();i++){
            U x=add(C[i],ts[t],p);int v=int(z)-int(x&65535);if(v<0)v+=p;
            for(I j=D.start[v];j<D.start[v+1];j++){
                auto it=D.data[j];U key=add(x,it.key,p)>>16;
                for(int u=heads[hashkey(key)&(h-1)];u!=-1;u=tab[u].next)
                    if(tab[u].key==key)
                        output(t,tab[u].mask|(U(i)<<l)|(U(it.mask)<<(l+d)));
            }
        }
    }
}
'''
subprocess.run(["c++","-x","c++","-std=c++17","-O3","-shared","-fPIC",
                "-o",str(libpath),"-"],input=src,text=True,check=True)
native = ct.CDLL(str(libpath)).join
U = ct.c_uint64
P = ct.POINTER(U)
CB = ct.CFUNCTYPE(None,ct.c_int,U)
native.argtypes=[ct.c_int,P,ct.c_uint,ct.c_int,P,CB]
native.restype=None

def interval(a,b):
    return ((1<<(b-a+1))-1)<<a if a<=b else 0

def indices(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask ^= b

def support(n,p):
    a,r=divmod(n-3,p)
    assert a in (1,2) and r+3<p
    return sum(interval(i*p,i*p+r+3) for i in range(a+1))

def seeded(n):
    k=interval(0,n-8147)|interval(8147,n)|interval(4111,n-4111)
    for s in range(n-8276+1):
        for j in range(5): k |= 1<<(s+j*2069)
    return k

def cubic_bound(n,T,a=6,K=128):
    # At the innermost 1, reflect to F(t)=1 and put u=n-2t.
    # Test (n-t-k)*((n-2k)^2-(u+2a)^2), normalized at t.
    # The partner n-t has weight zero. At t-j the relative polynomial
    # value is (1+j/u)*(1-j/a)*(1+j/(u+a)); at n-t+j replace
    # (1+j/u) by -j/u. Bound only adverse signs on the left, both on
    # the right; replace t by the worst-case T in each upper bound.
    u=n-2*T
    q=Q(T,n-T+1)
    v=Q(0)
    for j in range(1,K+1):
        left=int((-1)**j*(a-j)<0)
        v += q**j*Q(abs(a-j),a)*(1+Q(j,u+a))*(left*(1+Q(j,u))+Q(j,u))
    # Both terms together are <=2*(j+1)^3*q^j, with decreasing ratio.
    J=K+1
    ratio=q*Q(J+2,J+1)**3
    assert ratio<1
    return v+2*(J+1)**3*q**J/(1-ratio)

T=3500
B=cubic_bound(8276,T)
print("cubic closure T",T,"upper bound rounded UP in millionths",
      -((-B.numerator*10**6)//B.denominator),flush=True)
assert B<1

def pack(v):
    return sum(int(x)<<(16*j) for j,x in enumerate(v))

def extend(n,p,free,parents,exact):
    a,r=divmod(n-3,p)
    coeff=np.zeros(n+1,dtype=np.int64)
    for b in range(a+1):
        start=b*p
        coeff[start:start+r+1]=[v%p for v in exact[start:start+r+1]]
    cols=np.zeros((n+1,4),dtype=np.int64)
    for s in range(4): cols[s:,s]=coeff[:n+1-s]
    groups={}
    for bits in parents:
        target=pack((-cols[list(bits)].sum(axis=0))%p) if bits else 0
        groups.setdefault(target,[]).append(bits)
    keys=list(groups)
    srcs=list(groups.values())
    F=(U*len(free))(*(pack(cols[k]) for k in free))
    K=(U*len(keys))(*keys)
    out=[]
    @CB
    def emit(t,mask):
        ext=tuple(free[i] for i in indices(mask))
        out.extend(s+ext for s in srcs[t])
    native(len(free),F,p,len(keys),K,emit)
    return out

def validate_join():
    from itertools import product
    for p,w,ng in ((17,12,4),(4133,15,1)):
        rng=np.random.default_rng(42)
        cols=rng.integers(0,p,size=(w,4))
        cols[1]=cols[0]
        F=(U*w)(*(pack(x) for x in cols))
        targets=[pack(cols[:i].sum(axis=0)%p) for i in range(ng)]
        got=[]
        @CB
        def emit(t,x): got.append((t,x))
        native(w,F,p,ng,(U*ng)(*targets),emit)
        expect=[]
        for x in range(1<<w):
            k=pack(cols[list(indices(x))].sum(axis=0)%p)
            expect.extend((i,x) for i,t in enumerate(targets) if t==k)
        assert sorted(got)==sorted(expect)
validate_join()

def search(n):
    m=n-3
    exact=[1]
    for i in range(m): exact.append(-exact[-1]*(m-i)//(i+1))
    known=seeded(n)
    parents=[()]
    ps=list(primerange(3100,8147))
    queues=[[p for p in ps if m//p==a and m%p+3<p and (a==1 or p<4111)]
            for a in (1,2)]
    sup={p:support(n,p) for q in queues for p in q}
    block=interval(T+1,n-T-1)
    closed=0
    peak=0
    for step in range(sum(map(len,queues))):
        w,negp=min(((sup[q[-1]]&~known).bit_count(),-q[-1]) for q in queues if q)
        p=-negp
        queues[m//p-1].pop()
        free=list(indices(sup[p]&~known))
        assert w==len(free) and w<=60
        start=time.monotonic()
        old=len(parents)
        parents=extend(n,p,free,parents,exact)
        known |= sup[p]
        peak=max(peak,len(parents))
        before=len(parents)
        if not block & ~known:
            parents=[b for b in parents if any(T<k<n-T for k in b)]
            closed += before-len(parents)
        if w>=43 or old>=50 or before>=50 or p in (4099,4001,3907,3499) or before!=len(parents) or not parents:
            print("step",step,n,p,"width",w,"parents",old,"matches",before,
                  "open",len(parents),"seconds",round(time.monotonic()-start,2),flush=True)
        if not parents:
            print("EXCLUDED",n,"last_prime",p,"closed",closed,"peak",peak,flush=True)
            return
        if before==1 and not parents[0] and w>=43:
            print("zero checkpoint",n,step,p,flush=True)
    print("INCOMPLETE",n,"open",len(parents),flush=True)

search(8276)
```
