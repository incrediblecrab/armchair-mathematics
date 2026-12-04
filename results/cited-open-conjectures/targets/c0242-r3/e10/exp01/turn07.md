```python
from math import comb, isqrt
from collections import defaultdict
from itertools import product, groupby
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import shutil
import subprocess
import numpy as np

n, mid = 8278, 4139
free = set(range(1332, 2069)) | set(range(2072, 3491))
assert len(free) == 2156

def band(p):
    a,h = divmod(n,p)
    return {k for b in range(a+1) for k in range(b*p, min(mid,b*p+h+1))}

def cols(p,ks):
    a,h = divmod(n,p)
    out = []
    for k in ks:
        b,u = divmod(k,p)
        w = (-1)**k*comb(a,b)*comb(h,u)%p if u<=h else 0
        out.append(tuple(w*pow(n-2*k,j,p)%p for j in range(4)))
    return out

# S_k=F(k)+F(n-k) is ternary. At the first two primes impose both
# even moments jointly, testing the second signature at each first-prime
# match before storing anything. The second band has only six extra pairs.
p0,p1,p2 = 6917,6911,6907
assert all(all(p%d for d in range(2,isqrt(p)+1)) for p in (p0,p1,p2))
K = sorted(free & band(p0))
H = sorted((free & band(p1))-set(K))
J = sorted((free & band(p2))-set(K+H))
assert (len(K),len(H),len(J)) == (30,6,4)
assert set(K) <= band(p1) and set(K+H) <= band(p2)

src = r'''
#include <stdint.h>
#include <vector>
#include <unordered_map>
using U=uint32_t;
struct E{U key,second,id,next;};
struct V{int a,b,c,d;};
static int P,Q;
static const int *W;
static inline int add(int a,int b,int p){int c=a+b;return c<p?c:c-p;}
static inline int neg(int a,int p){return a?p-a:0;}
static inline U bucket(U key){return (key*2654435761u)>>(32-22);}
template<class Fn> static void gen(int i,int end,V v,U id,Fn &fn){
    if(i==end){fn(v,id);return;}
    const int *w=W+4*i;
    gen(i+1,end,v,3*id,fn);
    v={add(v.a,w[0],P),add(v.b,w[1],P),add(v.c,w[2],Q),add(v.d,w[3],Q)};
    gen(i+1,end,v,3*id+1,fn);
    v={add(v.a,w[0],P),add(v.b,w[1],P),add(v.c,w[2],Q),add(v.d,w[3],Q)};
    gen(i+1,end,v,3*id+2,fn);
}
extern "C" int sieve(int p,int q,const int *w,int cut,int m,int total,
                     int cap,U *out,uint64_t *stats){
    P=p;Q=q;W=w;
    std::vector<U> head(1u<<22,0);
    std::vector<E> tab;
    U L=1;for(int i=0;i<cut;i++)L*=3;
    tab.reserve(L+1);tab.push_back({0,0,0,0});
    auto left=[&](V v,U id){
        U key=v.a*P+v.b, h=bucket(key);
        tab.push_back({key,(U(v.c)<<16)|U(v.d),id,head[h]});
        head[h]=U(tab.size()-1);
    };
    gen(0,cut,{0,0,0,0},0,left);
    std::unordered_multimap<U,U> tail;
    auto extra=[&](V v,U id){tail.emplace(v.c*Q+v.d,id);};
    gen(m,total,{0,0,0,0},0,extra);
    uint64_t hits=0,pass=0;
    auto right=[&](V v,U id){
        U key=neg(v.a,P)*P+neg(v.b,P);
        for(U j=head[bucket(key)];j;j=tab[j].next){
            const auto &e=tab[j];
            if(e.key!=key)continue;
            ++hits;
            int c=add(e.second>>16,v.c,Q),d=add(e.second&65535,v.d,Q);
            auto it=tail.equal_range(neg(c,Q)*Q+neg(d,Q));
            for(auto t=it.first;t!=it.second;++t){
                if(pass<uint64_t(cap)){
                    out[3*pass]=e.id;out[3*pass+1]=id;out[3*pass+2]=t->second;
                }
                ++pass;
            }
        }
    };
    gen(cut,m,{0,0,0,0},0,right);
    stats[0]=hits;stats[1]=pass;
    return pass<=uint64_t(cap);
}
'''
start = monotonic()
cut, cap = 14, 20000
allks = K+H
W = np.array([(a[0],a[2],b[0],b[2])
              for a,b in zip(cols(p0,allks),cols(p1,allks))],np.int32)
out = np.zeros((cap,3),np.uint32)
stats = np.zeros(2,np.uint64)
with TemporaryDirectory() as d:
    path=Path(d)
    (path/"pair.cpp").write_text(src)
    cc=shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++14","-fPIC","-shared",str(path/"pair.cpp"),
                    "-o",str(path/"pair.so")],check=True)
    lib=C.CDLL(str(path/"pair.so"))
    f=lib.sieve
    ptr=lambda dt: np.ctypeslib.ndpointer(dt,flags="C_CONTIGUOUS")
    f.argtypes=[C.c_int,C.c_int,ptr(np.int32),C.c_int,C.c_int,C.c_int,
                C.c_int,ptr(np.uint32),ptr(np.uint64)]
    assert f(p0,p1,W,cut,len(K),len(allks),cap,out,stats)
print("even ternary assignments satisfying first prime, then both:",list(map(int,stats)),
      "seconds:",round(monotonic()-start,1),flush=True)

def digits(code,length):
    v=[0]*length
    for i in reversed(range(length)):
        code,v[i]=divmod(code,3)
    assert code==0
    return tuple(v)

words=[digits(int(a),cut)+digits(int(b),len(K)-cut)+digits(int(c),len(H))
       for a,b,c in out[:int(stats[1])]]
assert len(set(words))==len(words) and (0,)*len(allks) in words
def sig(c,v,p):
    return tuple(sum(col[j]*b for col,b in zip(c,v))%p for j in (0,2))
for p in (p0,p1):
    c=cols(p,allks)
    assert all(sig(c,v,p)==(0,0) for v in words)
extra=defaultdict(list)
cs,cj=cols(p2,allks),cols(p2,J)
for v in product(range(3),repeat=len(J)):
    extra[sig(cj,v,p2)].append(v)
words=[v+t for v in words for t in extra[tuple(-x%p2 for x in sig(cs,v,p2))]]
allks+=J
print("after third prime:",len(words),"ternary assignments on",len(allks),"pairs")
assert (0,)*len(allks) in words
free.difference_update(k for i,k in enumerate(allks) if not any(v[i] for v in words))

def small(p,ks):
    m=len(ks)
    rows=np.zeros((4,1<<m),np.int16)
    for i,col in enumerate(cols(p,ks)):
        u=1<<i
        rows[:,u:2*u]=(rows[:,:u]+np.array(col,np.int16)[:,None])%p
    def pack():
        key=rows[0].astype(np.int64)
        for t in rows[1:]:
            key=key*p+t
        return key
    key=pack()
    for j in (0,2):
        rows[j]=(-rows[j])%p
    good=np.flatnonzero(np.isin(pack(),key,kind="sort"))
    assert good.size and good[0]==0
    mask=int(np.bitwise_or.reduce(good))
    return {k for i,k in enumerate(ks) if not (mask>>i)&1}

primes=[p for p in range(n//3+1,n) if n%p>=3 and
        all(p%d for d in range(2,isqrt(p)+1))]
bands={p:band(p) for p in primes}
tried={}
steps=0
while monotonic()-start<225:
    todo=[(len(s),-p,s) for p,b in bands.items() if (s:=b&free) and tried.get(p)!=s]
    if not todo: break
    m,neg,s=min(todo)
    if m>20: break
    p=-neg
    tried[p]=s
    free-=small(p,sorted(s))
    steps+=1
def runs(v):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(sorted(v)),lambda a:a[1]-a[0])
            for g in [[x for _,x in it]]]
print("small joins:",steps,"remaining pairs:",len(free),"inclusive intervals:",runs(free))
print("next:",sorted((len(s),p) for p,b in bands.items() if (s:=b&free) and tried.get(p)!=s)[:14])
```
