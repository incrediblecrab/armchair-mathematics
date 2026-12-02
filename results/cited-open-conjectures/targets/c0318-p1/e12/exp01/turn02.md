```python
from functools import cache, lru_cache
from collections import Counter
from math import comb, factorial
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes as ct
import shutil
import subprocess

edges = [(a,b) for a in range(10) for b in range(a+2,10)]
bits = {e:1<<i for i,e in enumerate(edges)}

@cache
def tri(a,b):
    if b-a <= 1:
        return (0,)
    return tuple(x | y | bits.get((a,k),0) | bits.get((k,b),0)
                 for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))

raw = tri(0,10)
assert len(raw) == len(set(raw)) == 4862 and 0 in raw
M = sorted(set(raw)-{0}, key=lambda m:(m.bit_count(),m))
R = [9-m.bit_count() for m in M]
A = Counter(R)
S = Counter(r for m,r in zip(M,R) if m&1)

# Coefficients in t=q-6, after common positive scaling by
# 2(q-1)!(q+9)!/(2q-1)!.
def polynomial(r):
    a = [2*(r+1)]
    for h,k in ([(12+j,2) for j in range(r-1)] +
                [(6+j,1) for j in range(r+1,10)]):
        a = [h*x+k*y for x,y in zip(a+[0],[0]+a)]
    return a
rows = [[0]*9]+[polynomial(r) for r in range(1,9)]
target = [sum(S[r]*rows[r][j] for r in range(1,9)) for j in range(9)]
assert max(sum(A[r]*rows[r][j] for r in A) for j in range(9)) < 2**62

def W(q,r):
    return (r+1)*comb(2*q+r-2,q-1)//(q+r)
def cat(k):
    return comb(2*k,k)//(k+1)
def ev(a,t):
    v = 0
    for x in reversed(a):
        v = t*v+x
    return v
for q in range(6,16):
    for r in range(1,9):
        assert ev(rows[r],q-6)*factorial(2*q-1) == (
            2*factorial(q-1)*factorial(q+9)*W(q,r))
    assert sum(S[r]*W(q,r) for r in S) == cat(q+7)

@lru_cache(65536)
def nonnegative(a):
    if next((x for x in reversed(a) if x),0) < 0:
        return False
    while min(a)<0:
        if a[0]<0:
            return False
        a = tuple(sum(comb(i,j)*a[i] for i in range(j,9)) for j in range(9))
    return True

src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstring>
using U=uint64_t;
using I=int64_t;
constexpr int N=4861, D=36, K=(N+63)/64;
using B=std::array<U,K>;
using P=std::array<I,9>;
static B stars[D],adj[N],levels[9];
static P weights[9],goal;
static int rankv[N],firstv[9],low[9],high[9],path[N],answer[N],anslen;
static int (*slow)(const I*);
static long long nodes,totals,colors,branches,mixed;
static int deep,rootcount,finished;
static std::chrono::steady_clock::time_point deadline;

static bool ok(const P &v){
    if(v[0]<0 || v[8]<0) return false;
    I signs=0;
    for(I x:v) signs|=x;
    if(signs>=0) return true;
    ++mixed;
    return slow(v.data())!=0;
}
static P sub(P a,const P &b){
    for(int j=0;j<9;++j)a[j]-=b[j];
    return a;
}
static P mass(const B &p){
    P a{};
    for(int r=1;r<=8;++r){
        int count=0;
        for(int k=low[r];k<=high[r];++k)
            count+=__builtin_popcountll(p[k]&levels[r][k]);
        for(int j=0;j<9;++j)a[j]+=count*weights[r][j];
    }
    return a;
}
// Greedy independent color. Each chosen trace is disjoint from all earlier
// ones in this color. If anchored, do not add a trace heavier than the anchor.
static void fill(B &rem,int anchor,int from,int &lo){
    int used[D+1],n=0;
    if(anchor>=0)used[n++]=anchor;
    for(int k=std::max(lo,from>>6);k<K;++k){
        U x=rem[k];
        if(!x)continue;
        if(k==(from>>6))x&=(~U(0)<<(from&63));
        for(int j=0;j<n && x;++j)x&=~adj[used[j]][k];
        while(x){
            int b=__builtin_ctzll(x),i=64*k+b;
            used[n++]=i;
            rem[k]^=U(1)<<b;
            x&=~adj[i][k];
        }
    }
    while(lo<K && !rem[lo])++lo;
}
static void visit(B &p,const P &budget,int depth){
    ++nodes;
    if((nodes&511)==1 && std::chrono::steady_clock::now()>deadline)throw 2;
    deep=std::max(deep,depth);
    if(ok(sub(budget,mass(p)))){++totals;return;}
    int best=-1,which=0;
    for(int d=0;d<D;++d){
        int count=0;
        for(int k=0;k<K;++k)count+=__builtin_popcountll(stars[d][k]&p[k]);
        if(count>best){best=count;which=d;}
    }
    B s,rem;
    for(int k=0;k<K;++k){s[k]=p[k]&stars[which][k];rem[k]=p[k]^s[k];}
    P free=sub(budget,mass(s));
    if(!ok(free)){
        anslen=depth;
        std::copy(path,path+depth,answer);
        for(int k=0;k<K;++k)for(U x=s[k];x;x&=x-1)
            answer[anslen++]=64*k+__builtin_ctzll(x);
        throw 1;
    }
    int lo=0;
    while(lo<K && !rem[lo])++lo;
    for(int k=0;k<K && lo<K;++k)for(U x=s[k];x && lo<K;x&=x-1){
        int i=64*k+__builtin_ctzll(x);
        fill(rem,i,firstv[rankv[i]],lo);
    }
    while(lo<K){
        int i=lo*64+__builtin_ctzll(rem[lo]);
        P left=sub(free,weights[rankv[i]]);
        if(!ok(left))break;
        free=left;
        fill(rem,-1,i,lo);
    }
    if(lo==K){++colors;return;}
    ++branches;
    if(!depth){
        for(U x:rem)rootcount+=__builtin_popcountll(x);
        std::printf("root branches %d\n",rootcount);std::fflush(stdout);
    }
    for(int k=lo;k<K;++k)for(U x=rem[k];x;x&=x-1){
        int b=__builtin_ctzll(x),i=64*k+b;
        p[k]^=U(1)<<b;
        B child;
        for(int h=0;h<K;++h)child[h]=p[h]&adj[i][h];
        path[depth]=i;
        visit(child,sub(budget,weights[rankv[i]]),depth+1);
        if(!depth)++finished;
    }
}
extern "C" int run(const U *m,const I *rows,const I *tg,
                   int (*cb)(const I*),int *out,int *nout){
    slow=cb;
    std::memcpy(goal.data(),tg,sizeof(P));
    std::memcpy(weights,rows,9*sizeof(P));
    std::fill(firstv,firstv+9,N);
    std::fill(low,low+9,K);
    B all{};
    for(int i=0;i<N;++i){
        int r=rankv[i]=9-__builtin_popcountll(m[i]),k=i>>6;
        U z=U(1)<<(i&63);
        all[k]|=z;levels[r][k]|=z;
        firstv[r]=std::min(firstv[r],i);
        low[r]=std::min(low[r],k);high[r]=std::max(high[r],k);
        for(U x=m[i];x;x&=x-1)stars[__builtin_ctzll(x)][k]|=z;
    }
    for(int i=0;i<N;++i)for(U x=m[i];x;x&=x-1){
        const B &s=stars[__builtin_ctzll(x)];
        for(int k=0;k<K;++k)adj[i][k]|=s[k];
    }
    deadline=std::chrono::steady_clock::now()+std::chrono::seconds(265);
    int status=0;
    try{visit(all,goal,0);}catch(int code){status=code;}
    std::printf("nodes %lld total_bounds %lld color_bounds %lld branching_nodes %lld "
                "depth %d mixed_sign_tests %lld completed_root_branches %d/%d\n",
                nodes,totals,colors,branches,deep,mixed,finished,rootcount);
    std::fflush(stdout);
    *nout=anslen;
    std::copy(answer,answer+anslen,out);
    return status;
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("NO C++ COMPILER; finite search not run")
else:
    with TemporaryDirectory() as d:
        cpp,lib = (Path(d)/x for x in ("window.cpp","window.so"))
        cpp.write_text(src)
        subprocess.run([compiler,"-O3","-march=native","-std=c++17","-fPIC","-shared",
                        str(cpp),"-o",str(lib)],check=True)
        I,U,J = ct.c_int64,ct.c_uint64,ct.c_int
        cbtype = ct.CFUNCTYPE(J,ct.POINTER(I))
        cb = cbtype(lambda p:int(nonnegative(tuple(p[:9]))))
        run = ct.CDLL(str(lib)).run
        run.argtypes = [ct.POINTER(U),ct.POINTER(I),ct.POINTER(I),cbtype,
                        ct.POINTER(J),ct.POINTER(J)]
        out,nout = (J*len(M))(),J()
        status = run((U*len(M))(*M),(I*81)(*sum(rows,[])),(I*9)(*target),cb,
                     out,ct.byref(nout))
    if status==0:
        print("CERTIFIED all integer q>=6; scaled ear-star polynomial, constant first:",target)
        print("q=6,7,8,12,24 exact maxima:",[cat(q+7) for q in (6,7,8,12,24)])
    elif status==1:
        F = [M[i] for i in out[:nout.value]]
        assert len(set(F))==len(F) and all(x&y for i,x in enumerate(F) for y in F[:i])
        h = Counter(9-m.bit_count() for m in F)
        q = 6
        while sum(c*W(q,r) for r,c in h.items())<=cat(q+7):
            q+=1
        print("WITNESS n",q+10,"size",sum(c*W(q,r) for r,c in h.items()),
              "ear",cat(q+7),"disjoint pairs 0; masks",list(map(hex,F)))
    else:
        print("INCOMPLETE all finite q; subdivision needed")
```
