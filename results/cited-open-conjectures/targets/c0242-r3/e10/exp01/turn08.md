```python
from collections import defaultdict
from itertools import groupby
from math import comb, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import ctypes as C
import shutil
import subprocess
import numpy as np

n, mid = 8278, 4139
free = set(range(1518, 2069)) | set(range(2072, 3491))
assert len(free) == 1970
states = [frozenset()]

def column(p, k):
    a, h = divmod(n, p)
    b, u = divmod(k, p)
    w = (-1)**k * comb(a, b) * comb(h, u) % p if u <= h else 0
    return tuple(w * pow(n-2*k, j, p) % p for j in range(4))

bands = {}
for p in range(n//3+1, n):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    a, h = divmod(n, p)
    if h >= 3:
        bands[p] = {k for b in range(a+1)
                    for k in range(b*p, min(mid, b*p+h+1))}

# First join the ternary pair sums on both even moments. For each match,
# partition its singleton pairs between left and right on both odd moments.
src = r'''
#include <cstdint>
#include <vector>
#include <chrono>
#include <algorithm>
using U=uint32_t;
using Clock=std::chrono::steady_clock;
struct E{U key,one,two,next;};
struct V{int x,y;};
static int P,M,A,CAP,found;
static U ticks,stamp;
static const int *W,*T;
static U *OUT;
static Clock::time_point deadline;
static std::vector<U> heads,oddhead,version,linkA;
static std::vector<E> tab;
static std::vector<V> oa,ob;
static inline int add(int a,int b){int x=a+b;return x>=P?x-P:x;}
static inline int sub(int a,int b){int x=a-b;return x<0?x+P:x;}
static inline int half(int a){return (a+(a%2)*P)/2;}
static inline U key(int a,int b){return U(a)*P+b;}
static inline U hash(U k){k^=k>>16;k*=0x7feb352du;k^=k>>15;return k;}
template<class Fn> static void gen(int pos,int end,int from,int a,int b,U one,U two,Fn &fn){
    if(found<0)return;
    if(pos==end){fn(a,b,one,two);return;}
    U bit=U(1)<<(pos-from);
    gen(pos+1,end,from,a,b,one,two,fn);
    a=add(a,W[4*pos]);b=add(b,W[4*pos+2]);
    gen(pos+1,end,from,a,b,one|bit,two,fn);
    a=add(a,W[4*pos]);b=add(b,W[4*pos+2]);
    gen(pos+1,end,from,a,b,one,two|bit,fn);
}
static std::vector<V> subsets(int from,int end){
    std::vector<V> v(U(1)<<(end-from),{0,0});
    for(int j=from;j<end;++j){
        U b=U(1)<<(j-from);
        for(U i=0;i<b;++i)
            v[b+i]={add(v[i].x,W[4*j+1]),add(v[i].y,W[4*j+3])};
    }
    return v;
}
static void orient(const E &e,U b1,U b2){
    U a1=e.one,a2=e.two;
    int x=half(add(T[1],add(oa[a1].x,ob[b1].x)));
    int y=half(add(T[3],add(oa[a1].y,ob[b1].y)));
    if(++stamp==0){std::fill(version.begin(),version.end(),0);stamp=1;}
    for(U s=a1;;s=(s-1)&a1){
        U h=hash(key(oa[s].x,oa[s].y))&(oddhead.size()-1);
        linkA[s]=version[h]==stamp?oddhead[h]:UINT32_MAX;
        version[h]=stamp;oddhead[h]=s;
        if(!s)break;
    }
    for(U s=b1;;s=(s-1)&b1){
        int u=sub(x,ob[s].x),v=sub(y,ob[s].y);
        U h=hash(key(u,v))&(oddhead.size()-1);
        if(version[h]==stamp)
            for(U t=oddhead[h];t!=UINT32_MAX;t=linkA[t]){
                if(oa[t].x!=u||oa[t].y!=v)continue;
                if(found==CAP){found=-1;return;}
                OUT[2*found]=(a2|t)|((b2|s)<<A);
                OUT[2*found+1]=(a2|(a1^t))|((b2|(b1^s))<<A);
                ++found;
            }
        if(!s)break;
    }
}
extern "C" int join4(int p,int m,const int*w,const int*t,int cap,U*out,int ms){
    P=p;M=m;A=m/2;W=w;T=t;CAP=cap;OUT=out;found=0;ticks=stamp=0;
    deadline=Clock::now()+std::chrono::milliseconds(ms);
    oa=subsets(0,A);ob=subsets(A,M);
    size_t cnt=1;for(int i=0;i<A;++i)cnt*=3;
    size_t nh=1;while(nh<cnt)nh*=2;
    heads.assign(nh,0);tab.clear();tab.reserve(cnt+1);tab.push_back({0,0,0,0});
    oddhead.resize(oa.size());version.assign(oa.size(),0);linkA.resize(oa.size());
    auto left=[&](int a,int b,U one,U two){
        U k=key(a,b),h=hash(k)&(nh-1);
        tab.push_back({k,one,two,heads[h]});heads[h]=U(tab.size()-1);
    };
    gen(0,A,0,0,0,0,0,left);
    auto right=[&](int a,int b,U one,U two){
        if((++ticks&2047)==0 && Clock::now()>=deadline){found=-2;return;}
        U k=key(sub(T[0],a),sub(T[2],b));
        for(U j=heads[hash(k)&(nh-1)];j && found>=0;j=tab[j].next)
            if(tab[j].key==k)orient(tab[j],one,two);
    };
    gen(A,M,A,0,0,0,0,right);
    return found;
}
'''

def positions(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def runs(v):
    return [(g[0],g[-1]) for _,it in groupby(enumerate(sorted(v)),lambda a:a[1]-a[0])
            for g in [[x for _,x in it]]]

start = monotonic()
used, deferred = set(), set()
cap = 12000
out = np.empty((cap,2),np.uint32)
with TemporaryDirectory() as d:
    path = Path(d)
    (path/"join.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++")
    assert cc
    subprocess.run([cc,"-O3","-std=c++14","-fPIC","-shared",str(path/"join.cpp"),
                    "-o",str(path/"join.so")],check=True)
    lib = C.CDLL(str(path/"join.so"))
    f = lib.join4
    ptr = lambda dt: np.ctypeslib.ndpointer(dt,flags="C_CONTIGUOUS")
    f.argtypes = [C.c_int,C.c_int,ptr(np.int32),ptr(np.int32),C.c_int,ptr(np.uint32),C.c_int]
    f.restype = C.c_int

    # Compare against all 4^6 binary pair assignments at a nonzero target.
    from itertools import product
    control = [3469+i for i in range(6)]
    c = np.array([column(3469,k) for k in control],np.int32)
    groups = defaultdict(set)
    for word in product(range(4),repeat=6):
        L = sum((x&1)<<i for i,x in enumerate(word))
        R = sum((x>>1)<<i for i,x in enumerate(word))
        sig = tuple(sum(int(c[i,j])*((x&1)+(-1)**j*(x>>1))
                        for i,x in enumerate(word))%3469 for j in range(4))
        groups[sig].add((L,R))
    for target in list(groups)[::251]:
        count = f(3469,6,c,np.array(target,np.int32),cap,out,2000)
        assert count >= 0 and set(map(tuple,out[:count].tolist())) == groups[target]

    while monotonic()-start < 215:
        touched = set().union(*states)
        folded = {min(k,n-k) for k in touched}
        todo = []
        for p,b in bands.items():
            if p in used:
                continue
            s = b & free
            if len(s)>28 or not (s or b & folded):
                continue
            token = (p,len(free),len(states))
            if token not in deferred:
                todo.append((len(s),-len(b&folded),-p,s))
        if not todo:
            break
        m,_,neg,s = min(todo)
        p = -neg
        ks = sorted(s)
        oldcols = {k:column(p,k) for k in touched if min(k,n-k) in bands[p]}
        groups = defaultdict(list)
        for old in states:
            sig = tuple(-sum(oldcols[k][j] for k in old if k in oldcols)%p for j in range(4))
            groups[sig].append(old)
        cs = np.array([column(p,k) for k in ks],np.int32).reshape(m,4)
        after = []
        complete = True
        for target,olds in groups.items():
            if not m:
                if not any(target):
                    after.extend(olds)
                continue
            if monotonic()-start >= 230:
                complete = False
                break
            count = f(p,m,cs,np.array(target,np.int32),cap,out,16000)
            if count<0 or len(after)+len(olds)*count > 30000:
                complete = False
                break
            for L,R in out[:count].tolist():
                ext = frozenset([ks[i] for i in positions(L)]+[n-ks[i] for i in positions(R)])
                after.extend(old|ext for old in olds)
        if not complete:
            deferred.add((p,len(free),len(states)))
            print("deferred without elimination:",p,m,len(groups),flush=True)
            continue
        assert frozenset() in after and len(set(after))==len(after)
        for sample in after[:32]:
            csample = [column(p,k) for k in sample]
            assert all(sum(c[j] for c in csample)%p==0 for j in range(4))
        used.add(p)
        free -= s
        before,states = len(states),after
        if before!=len(states) or m>=20 or len(used)%12==0:
            print("prime",p,"new pairs",m,"old signatures",len(groups),
                  "states",len(states),"unassigned",len(free),flush=True)

possible = free | {min(k,n-k) for old in states for k in old}
print("remaining possible pairs:",len(possible),"inclusive intervals:",runs(possible))
print("assigned states:",len(states),"unassigned intervals:",runs(free))
if len(states)<=12:
    print("assigned supports:",[sorted(s) for s in states])
print("seconds:",round(monotonic()-start,1))
```
