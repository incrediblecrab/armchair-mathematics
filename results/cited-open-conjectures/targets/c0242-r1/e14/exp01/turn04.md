```python
from ctypes import CDLL, CFUNCTYPE, POINTER, c_int, c_uint, c_uint64
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import numpy as np
from sympy import primerange

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using namespace std;
using U=uint64_t;
using I=uint32_t;
constexpr U lanes=0x0001000100010001ULL;
U add(U x,U y,unsigned p){
    U z=x+y, f=((z+(32768-p)*lanes)&(32768*lanes))>>15;
    return z-f*p;
}
U neg(U x,unsigned p){
    U y=0;
    for(int s=0;s<64;s+=16){U v=(x>>s)&65535;if(v)y|=U(p-v)<<s;}
    return y;
}
U hashkey(U x){x^=x>>29;x*=0x9e3779b97f4a7c15ULL;return x^(x>>32);}
vector<U> sums(const U* c,int n,unsigned p,bool minus){
    vector<U> v(size_t(1)<<n);
    for(int j=0;j<n;j++){
        U z=minus?neg(c[j],p):c[j];size_t h=size_t(1)<<j;
        for(size_t i=0;i<h;i++)v[h+i]=add(v[i],z,p);
    }
    return v;
}
struct Item{U key;I mask;};
struct Buckets{
    vector<I> start;vector<Item> data;
    Buckets(const vector<U>& v,int p):start(p+1),data(v.size()){
        for(U x:v)start[(x&65535)+1]++;
        for(int i=1;i<=p;i++)start[i]+=start[i-1];
        auto pos=start;
        for(I i=0;i<v.size();i++)data[pos[v[i]&65535]++]={v[i],i};
    }
};
struct Entry{U key,mask;int next;};
extern "C" void join4(int n,const U* c,unsigned p,int ng,const U* ts,
                     int force_shard,void(*emit)(int,U)){
    int g=0;while((1ULL<<g)<(unsigned)ng)g++;
    int l=min(n,(n+g+1)/2);if(ng>=8)l=min(l,23);
    int r=n-l;
    if(!force_shard && (n<=39 || (ng>=8 && r<=24))){
        auto L=sums(c,l,p,false),R=sums(c+l,r,p,true);
        size_t h=1;while(h<L.size()*2)h*=2;
        vector<int> heads(h,-1),link(L.size());
        for(I i=0;i<L.size();i++){
            auto b=hashkey(L[i])&(h-1);link[i]=heads[b];heads[b]=i;
        }
        for(int t=0;t<ng;t++)for(I j=0;j<R.size();j++){
            U z=add(R[j],ts[t],p);
            for(int i=heads[hashkey(z)&(h-1)];i!=-1;i=link[i])
                if(L[i]==z)emit(t,U(i)|(U(j)<<l));
        }
        return;
    }
    int a=l/2,b=l-a,d=r/2,e=r-d;
    auto A=sums(c,a,p,false),C=sums(c+l,d,p,true);
    Buckets B(sums(c+a,b,p,false),p),D(sums(c+l+d,e,p,true),p);
    size_t avg=(size_t(1)<<l)/p+1,h=16;while(h<avg*2)h*=2;
    vector<int> heads(h);vector<Entry> tab;tab.reserve(avg*2+128);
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
                        emit(t,tab[u].mask|(U(i)<<l)|(U(it.mask)<<(l+d)));
            }
        }
    }
}
'''

U = c_uint64
CB = CFUNCTYPE(None,c_int,U)

def pack(v):
    return sum(int(x) << (16*j) for j,x in enumerate(v))

def matches(native, cols, p, keys, force_shard=0):
    F=(U*len(cols))(*(pack(v) for v in cols))
    K=(U*len(keys))(*keys)
    hits=[]
    cb=CB(lambda t,x: hits.append((t,x)))
    native(len(cols),F,p,len(keys),K,force_shard,cb)
    assert len(set(hits))==len(hits)
    return hits

def check(native):
    p=17
    c=np.random.default_rng(42).integers(0,p,(14,4))
    c[0]=0
    c[2]=c[1]
    direct=np.zeros((1<<len(c),4),dtype=np.int64)
    for j,col in enumerate(c):
        h=1<<j
        direct[h:2*h]=(direct[:h]+col)%p
    keys=list(dict.fromkeys(pack(direct[i]) for i in (0,2,37,77,997,8642)))
    expected=sorted((t,int(i)) for t,k in enumerate(keys)
                    for i in np.flatnonzero(np.all(direct==[(k>>(16*s))&65535
                                                           for s in range(4)],axis=1)))
    for force in (0,1):
        assert sorted(matches(native,c,p,keys,force))==expected

def interval(a,b):
    return ((1<<(b-a+1))-1)<<a if a<=b else 0

def indices(mask):
    while mask:
        bit=mask&-mask
        yield bit.bit_length()-1
        mask ^= bit

def seed(n):
    k=interval(0,n-8147)|interval(8147,n)|interval(4111,n-4111)
    for d,p in ((4,2069),(2,4139)):
        for s in range(n-d*p+1):
            for j in range(d+1):
                k |= 1<<(s+j*p)
    return k

def support(n,p):
    a,r=divmod(n-3,p)
    assert a in (1,2) and r+3<p
    return sum(interval(b*p,b*p+r+3) for b in range(a+1))

def closure_bound(n,T):
    u=n-2*T
    q=Q(T,n-T+1)
    a,J=6,129
    v=Q(0)
    for j in range(1,J):
        adverse=int((-1)**j*(a-j)<0)
        v+=q**j*Q(abs(a-j),a)*(1+Q(j,u+a))*(adverse*(1+Q(j,u))+Q(j,u))
    ratio=q*Q(J+2,J+1)**3
    assert ratio<1
    return v+2*(J+1)**3*q**J/(1-ratio)

def search(native,n):
    T=3500
    bound=closure_bound(n,T)
    assert bound<1
    print("closure",n,"ceil(10^6 B)",-((-bound.numerator*10**6)//bound.denominator),
          flush=True)
    m=n-3
    exact=[1]
    for i in range(m):
        exact.append(-exact[-1]*(m-i)//(i+1))
    # Turn 1 exhaustively determined the normalized assignment on this set.
    known=seed(n)
    parents=[()]
    ps=list(primerange(3100,8147))
    queues=[[p for p in ps if m//p==a and m%p+3<p and (a==1 or p<4111)]
            for a in (1,2)]
    supports={p:support(n,p) for q in queues for p in q}
    block=interval(T+1,n-T-1)
    peak=closed=0
    for step in range(sum(map(len,queues))):
        w,negp=min(((supports[q[-1]]&~known).bit_count(),-q[-1]) for q in queues if q)
        p=-negp
        a,r=divmod(m,p)
        queues[a-1].pop()
        free=list(indices(supports[p]&~known))
        assert w==len(free) and w<=60
        coeff=np.zeros(n+1,dtype=np.int64)
        for b in range(a+1):
            start=b*p
            coeff[start:start+r+1]=[v%p for v in exact[start:start+r+1]]
        cols=np.zeros((n+1,4),dtype=np.int64)
        for s in range(4):
            cols[s:,s]=coeff[:n+1-s]
        groups={}
        for bits in parents:
            k=pack(-cols[list(bits)].sum(axis=0)%p) if bits else 0
            groups.setdefault(k,[]).append(bits)
        keys=list(groups)
        sources=list(groups.values())
        out=[]
        for t,mask in matches(native,cols[free],p,keys):
            ext=tuple(free[i] for i in indices(mask))
            assert pack(cols[list(ext)].sum(axis=0)%p)==keys[t]
            out.extend(b+ext for b in sources[t])
        if () in parents:
            assert () in out
        known |= supports[p]
        peak=max(peak,len(out))
        before=len(out)
        if not block & ~known:
            out=[b for b in out if any(T<k<n-T for k in b)]
            closed+=before-len(out)
        if p in (8123,4027,3989,7963,3889,7759,7757,3499) or before!=len(out) or not out:
            print("join",n,p,"step",step,"new",w,"parents",len(parents),
                  "matches",before,"open",len(out),flush=True)
        parents=out
        if not parents:
            print("EXCLUDED",n,"last_prime",p,"closed",closed,"peak",peak,flush=True)
            return
    print("INCOMPLETE",n,"open",len(parents),flush=True)

with TemporaryDirectory() as tmp:
    so=Path(tmp)/"join.so"
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-shared","-fPIC",
                    "-o",str(so),"-"],input=src,text=True,check=True)
    native=CDLL(str(so)).join4
    native.argtypes=[c_int,POINTER(U),c_uint,c_int,POINTER(U),c_int,CB]
    native.restype=None
    check(native)
    for n in (8277,8278,8279):
        search(native,n)
```
