```python
import ctypes as C
import random
import shutil
import subprocess
import tempfile
from fractions import Fraction
from itertools import groupby, product
from math import comb
from pathlib import Path
from time import monotonic
from sympy import primerange

src = r'''
#include <algorithm>
#include <cstdint>
#include <vector>
using U = uint64_t;
using I = uint32_t;
const U ONE=0x0001000100010001ULL, HI=ONE*32768;
struct E { U k; I m; };
struct QuarterPair {
    int p;
    U bias;
    std::vector<E> a,b;
    std::vector<I> pos;
    U add(U x,U y) const {
        U s=x+y;
        return s-((((s+bias)&HI)>>15)*p);
    }
    std::vector<E> table(const U *c,int n,int shift,U off) {
        std::vector<E> t(1u<<n);
        t[0]={off,0};
        for(int j=0;j<n;j++)
            for(I i=0;i<(1u<<j);i++)
                t[i+(1u<<j)]={add(t[i].k,c[j]),t[i].m|(1u<<(shift+j))};
        return t;
    }
    QuarterPair(int prime,const U *c,int n,U off):p(prime),bias(ONE*(32768-p)) {
        int h=n/2;
        a=table(c,h,0,off); b=table(c+h,n-h,h,0);
        std::sort(b.begin(),b.end(),[](E x,E y){return (x.k&65535)<(y.k&65535);});
        pos.resize(p+1);
        I i=0;
        for(int v=0;v<=p;v++){
            while(i<b.size() && int(b[i].k&65535)<v) ++i;
            pos[v]=i;
        }
    }
    template<class F> void ranges(int low,int high,F f) const {
        for(auto x:a){
            int l=low-int(x.k&65535);
            if(l<0) l+=p;
            int h=l+high-low;
            f(x,pos[l],pos[std::min(h,p)]);
            if(h>p) f(x,pos[0],pos[h-p]);
        }
    }
};
static U hashkey(U x){
    x^=x>>30; x*=0xbf58476d1ce4e5b9ULL;
    x^=x>>27; x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
extern "C" int matches(int p,int n,const U *c,U off,U *out,int cap){
    int mid=n/2;
    QuarterPair l(p,c,mid,0),r(p,c+mid,n-mid,off);
    int bins=std::min(p,1<<std::max(0,mid-17));
    int cnt=0;
    for(int z=0;z<bins;z++){
        int low=z*p/bins,high=(z+1)*p/bins;
        size_t count=0;
        l.ranges(low,high,[&](E,I i,I j){count+=j-i;});
        if(!count) continue;
        size_t size=2;
        while(size<2*count)size*=2;
        std::vector<U> keys(size,~U(0));
        std::vector<I> masks(size);
        l.ranges(low,high,[&](E x,I i,I j){
            for(;i<j;i++){
                E y=l.b[i]; U k=l.add(x.k,y.k);
                size_t at=hashkey(k)&(size-1);
                while(keys[at]!=~U(0))at=(at+1)&(size-1);
                keys[at]=k; masks[at]=x.m|y.m;
            }
        });
        r.ranges(low,high,[&](E x,I i,I j){
            for(;i<j;i++){
                E y=r.b[i]; U k=r.add(x.k,y.k);
                size_t at=hashkey(k)&(size-1);
                while(keys[at]!=~U(0)){
                    if(keys[at]==k){
                        if(cnt<cap)out[cnt]=U(masks[at])|(U(x.m|y.m)<<mid);
                        ++cnt;
                    }
                    at=(at+1)&(size-1);
                }
            }
        });
    }
    return cnt;
}
'''

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def block(k, length):
    return ((1 << length)-1) << k

def intervals(mask):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(positions(mask)),lambda a:a[1]-a[0])
            for g in [[v for _,v in it]]]

def pack(v):
    return sum(int(x) << (16*j) for j,x in enumerate(v))

def subsets(p, cols, off):
    mid = len(cols)//2
    enc = [pack([v % p if i < mid else -v % p for v in col]) for i,col in enumerate(cols)]
    u = C.c_uint64
    args = (p,len(cols),(u*len(cols))(*enc),pack([-x % p for x in off]))
    cap = 4096
    while True:
        buf = (u*cap)()
        count = kernel(*args,buf,cap)
        assert count >= 0
        if count <= cap:
            return buf[:count]
        cap = count

def run(n, budget):
    start = monotonic()
    K = (block(0,n-7993+1) | block(7993,n-7993+1) | block(4001,n-8002+1)
         | block(1031,n-8248+1) | block(7217,n-8248+1))
    states = [0]
    pats = [b for b in product((0,1),repeat=9)
            if sum((-1)**j*comb(8,j)*v for j,v in enumerate(b)) == 0]
    ties = []
    for s in range(n-8248+1):
        ix = [s+j*1031 for j in range(9)]
        ties.append((sum(1<<k for k in ix),[sum(v<<k for k,v in zip(ix,b)) for b in pats]))
    specs = {}
    for p0 in primerange(3000,7993):
        p = int(p0)
        a,r = divmod(n-3,p)
        if a in (1,2) and r+3 < p:
            sup = sum(block(j*p,r+4) for j in range(a+1))
            if sup & ~K:
                specs[p] = sup
    while specs:
        p = min(specs,key=lambda t:((specs[t]&~K).bit_count(),-t))
        sup = specs.pop(p)
        free = list(positions(sup & ~K))
        d = len(free)
        a,r = divmod(n-3,p)
        c = [1]
        for j in range(1,r+1):
            c.append((-c[-1]*(r-j+1)*pow(j,-1,p)) % p)
        def col(k):
            j,i = divmod(k,p)
            m = (-1)**j*comb(a,j)
            return tuple(m*c[i-s] % p if 0 <= i-s <= r else 0 for s in range(4))
        offsets = {}
        for B in states:
            vs = [col(k) for k in positions(B & sup)]
            off = tuple(sum(v[s] for v in vs) % p for s in range(4))
            offsets.setdefault(off,[]).append(B)
        if d > 56 or (1<<((d+1)//2))*len(offsets) > 160_000_000 or monotonic()-start > budget:
            print("FRONTIER",n,"p",p,"free",d,"parents",len(states),"offsets",len(offsets),
                  "known",intervals(K),"one supports",[intervals(B) for B in states[:4]],flush=True)
            return
        cols = [col(k) for k in free]
        K |= sup
        out = []
        prev = len(states)
        for off,parents in offsets.items():
            for mask in subsets(p,cols,off):
                inds = list(positions(mask))
                assert all((off[s]+sum(cols[i][s] for i in inds)) % p == 0 for s in range(4))
                add = sum(1 << free[i] for i in inds)
                for B in parents:
                    G = B | add
                    if all(any(((G ^ opt) & K & tm) == 0 for opt in opts) for tm,opts in ties):
                        out.append(G)
        states = out
        assert 0 in states and len(states)==len(set(states))
        if d or prev!=len(states):
            print(n,p,"free",d,"matches",len(states),flush=True)
        if states==[0]:
            t=n//2
            while t >= 0 and ((K>>t)&(K>>(n-t))&1):
                t-=1
            if t < 0:
                print("CLOSED: complete constant",n,flush=True)
                return
            q=Fraction(t,n-t+1)
            bound=q/(1-q*q)+Fraction(2,n-2*t)*q*(1+q*q)/(1-q*q)**2
            if bound < 1:
                print("CLOSED",n,"T",t,"bound",bound,"forced zero",intervals(K),flush=True)
                return

with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'kernel.cpp').write_text(src)
    cc=shutil.which('c++') or shutil.which('g++') or shutil.which('clang++')
    assert cc, "no local C++ compiler"
    subprocess.run([cc,'-O3','-std=c++17','-shared','-fPIC',str(path/'kernel.cpp'),
                    '-o',str(path/'kernel.so')],check=True)
    lib=C.CDLL(str(path/'kernel.so'))
    kernel=lib.matches
    ptr=C.POINTER(C.c_uint64)
    kernel.argtypes=[C.c_int,C.c_int,ptr,C.c_uint64,ptr,C.c_int]
    kernel.restype=C.c_int
    rng=random.Random(1031)
    for d in (0,1,7,12):
        p=7
        cols=[tuple(rng.randrange(p) for _ in range(4)) for i in range(d)]
        if d>=7:
            cols[1]=cols[0]
            cols[3]=(0,0,0,0)
        mask=rng.randrange(1<<d)
        off=tuple(-sum(cols[i][s] for i in positions(mask)) % p for s in range(4))
        brute=[m for m in range(1<<d) if all((off[s]+sum(cols[i][s] for i in positions(m)))%p==0 for s in range(4))]
        assert sorted(subsets(p,cols,off))==brute
    for n in (8249,8251):
        run(n,115)
```
