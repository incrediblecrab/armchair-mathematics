```python
from math import comb, isqrt
from time import monotonic
from collections import Counter
import numpy as np

ns=[8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
    8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
    8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]
primes=[p for p in range(2,max(ns)+1) if all(p%i for i in range(2,isqrt(p)+1))]
# Exact closure on the reflection DIFFERENCE word, which any profile must
# satisfy: no binary/sparsity restriction on the profile. A sparse prime
# can reach the middle as well as the two ends. Reuse earlier zero proofs
# when the hypothesized first nonzero radius is moved inward.
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
from ctypes import CDLL, POINTER, c_int, c_longlong

src=r'''
#include <algorithm>
#include <vector>
#include <array>
#include <cstdint>
using namespace std;
struct H{int x,y;uint32_t mask;};
int mod(int x,int p){return x<0?x+p:(x>=p?x-p:x);}
vector<H> half(int a,int e,const int*x,const int*y,int p,int s){
    vector<H> v(1,{0,0,0});
    for(int k=a;k<e;k++){
        int n=v.size();v.resize(3*n);
        for(int i=0;i<n;i++)for(int t=1;t<=2;t++){
            int u=s*(t==1?1:-1);
            v[t*n+i]={mod(v[i].x+u*x[k],p),mod(v[i].y+u*y[k],p),v[i].mask|(1u<<k)};
        }
    }
    return v;
}
// OR over the supports of ALL solutions, including collisions. A full
// result can be short-circuited; a zero bit always certifies impossibility.
extern "C" int live(int m,const int*x,const int*y,int p){
    auto l=half(0,m/2,x,y,p,1),r=half(m/2,m,x,y,p,-1);
    int sz=1;while(sz<2*int(r.size()))sz*=2;
    vector<int> key(sz,-1),val(sz,0);
    auto slot=[&](int k){
        uint32_t v=k;v^=v>>16;v*=0x7feb352dU;v^=v>>15;
        int b=v&(sz-1);
        while(key[b]!=-1&&key[b]!=k)b=(b+1)&(sz-1);
        return b;
    };
    for(auto h:r){
        int k=h.x*p+h.y,b=slot(k);key[b]=k;val[b]|=h.mask;
    }
    int out=0,full=(1<<m)-1;
    for(auto h:l){
        int k=h.x*p+h.y,b=slot(k);
        if(key[b]==k){out|=val[b]|h.mask;if(out==full)break;}
    }
    return out;
}
'''
def lucas(n,p):
    z=[(0,1)];t=1
    while n:
        n,d=divmod(n,p)
        ws=[1]
        for j in range(1,d+1):
            ws.append(-ws[-1]*(d+1-j)*pow(j,-1,p)%p)
        z=[(k+i*t,v*w%p) for k,v in z for i,w in enumerate(ws)]
        t*=p
    return z

with TemporaryDirectory() as loc:
    q=Path(loc)/"join.cpp";q.write_text(src)
    so=Path(loc)/"join.so"
    subprocess.run(["g++","-O3","-shared","-fPIC",str(q),"-o",str(so)],check=True)
    lib=CDLL(str(so));ptr=POINTER(c_int)
    lib.live.argtypes=[c_int,ptr,ptr,c_int];lib.live.restype=c_int
    from itertools import product
    for p in (2,3,7,8191):
        m=8
        X=[(i*i+3)%p for i in range(m)];Y=[(i*i*i+7)%p for i in range(m)]
        v=0
        for word in product((-1,0,1),repeat=m):
            if sum(t*x for t,x in zip(word,X))%p==sum(t*y for t,y in zip(word,Y))%p==0:
                v|=sum(bool(t)<<i for i,t in enumerate(word))
        assert lib.live(m,(c_int*m)(*X),(c_int*m)(*Y),p)==v

    def go(n,cap=19):
        # Raw centered powers, reduced only after computing the integer
        # coefficient. Order j0,j0+2 is the difference sector.
        m=(n-1)//2;j0=(n+1)%2
        rows=[]
        for p in primes:
            if p>n:break
            # The rightmost support for p>n/2 is n-p; generate those rows
            # only if the moving frontier makes a short suffix relevant.
            if p>n//2:continue
            entries=[]
            for k,w in lucas(n,p):
                if k>m:continue
                x=(2*k-n)%p
                u=w*(x if j0 else 1)%p
                if u:entries.append((k,u,u*x*x%p))
            if entries:rows.append((p,sorted(entries)))
        rows.sort(key=lambda t:len(t[1]))
        endpr=[(n-p,p) for p in reversed(primes) if n//2<p<=n]
        # Stateless columns for end rows, populated lazily only for actual
        # joins. Store progressively computed factorial tables for each p.
        fact={}
        def endcols(h,p,K):
            if p not in fact:
                f=[1]*(h+1);g=[1]*(h+1)
                for i in range(1,h+1):f[i]=f[i-1]*i%p
                g[h]=pow(f[h],-1,p)
                for i in range(h,0,-1):g[i-1]=g[i]*i%p
                fact[p]=(f[h],g)
            fh,g=fact[p]
            E=[]
            for k in K:
                x=(2*k-n)%p
                u=(-1 if k%2 else 1)*fh*g[k]%p*g[h-k]%p*(x if j0 else 1)%p
                if u:E.append((k,u,u*x*x%p))
            return E
        dead=0;full=(1<<(m+1))-1
        data=[(p,dict((k,(x,y)) for k,x,y in E),sum(1<<k for k,x,y in E)) for p,E in rows]
        last={};calls=0
        def step(p,E):
            nonlocal calls,dead
            if not E:return
            k,x,y=zip(*E);sz=len(k);ar=c_int*sz
            live=lib.live(sz,ar(*x),ar(*y),p);calls+=1
            for i,t in enumerate(k):
                if not live>>i&1:dead|=1<<t
        def closure():
            nonlocal dead
            while True:
                old=dead
                for p,E,mask in data:
                    z=mask&~dead
                    if not z or z.bit_count()>cap or last.get(p)==z:continue
                    last[p]=z;items=[]
                    while z:
                        l=z&-z;k=l.bit_length()-1;z^=l;items.append((k,*E[k]))
                    step(p,items)
                for h,p in endpr:
                    z=((1<<(min(h,m)+1))-1)&~dead
                    if not z:continue
                    if z.bit_count()>cap:break
                    if last.get(p)==z:continue
                    last[p]=z;K=[]
                    while z:
                        l=z&-z;K.append(l.bit_length()-1);z^=l
                    step(p,endcols(h,p,K))
                if dead==old:return
        # We branch on the very first nonzero D entry, allowing both signs:
        # only when homogeneous propagation cannot exclude it do we mark
        # that first-coordinate case unresolved, then assume it zero for
        # the remaining cases. No assumption is reused in the other direction.
        unknown=[];initial=None
        while dead!=full:
            closure()
            if initial is None:initial=dead.bit_count()
            if dead==full:break
            k=((full^dead)&-(full^dead)).bit_length()-1
            unknown.append(k);dead|=1<<k
        print(n,"unconditional D zeros",initial,"joins",calls,"unresolved first D",
              len(unknown),unknown if len(unknown)<=40 else unknown[:20],flush=True)

    for n in ns:go(n)
```
