```python
import ctypes as ct
import hashlib
import shutil
import subprocess
import tempfile
import time
from functools import lru_cache
from pathlib import Path

import numpy as np

start = time.monotonic()
n, M = 16, 742900
# Length-major encoding: bits 0..15 are ears, with bit i denoting tip i.
ch = [tuple(sorted(((i-1)%16,(i+1)%16))) for i in range(16)]
ch += [tuple(sorted((i,(i+d)%16))) for d in range(3,8) for i in range(16)]
ch += [(i,i+8) for i in range(8)]
bit = {e:k for k,e in enumerate(ch)}
assert len(bit)==104
def mask(es):
    a = [0,0]
    for e in es:
        k = bit[e]
        a[k//64] |= 1<<(k%64)
    return np.array(a,np.uint64)
@lru_cache(None)
def triang(i,j):
    if j-i<=2:
        return np.zeros((1,2),np.uint64)
    out = []
    for k in range(i+1,j):
        m = mask(e for e in ((i,k),(k,j)) if e in bit)
        out.append((triang(i,k)[:,None,:]|triang(k,j)[None,:,:]|m).reshape(-1,2))
    return np.concatenate(out)
T = triang(0,15)
triang.cache_clear()
assert len(T)==2674440
ear = (T[:,0]&np.uint64(65535)).astype(np.uint16)
counts = np.fromiter((i.bit_count() for i in range(65536)),np.uint8)
ne = counts[ear]
dist = np.zeros(65536,np.uint8)
for i in range(16):
    for j in range(i+1,16):
        dist[(1<<i)|(1<<j)] = min(j-i,16-j+i)
two_d = dist[ear]
active = two_d!=2
assert np.count_nonzero(~active)==16 and np.count_nonzero(ne==2)==32768
def ids(x):
    return np.flatnonzero(x).astype(np.int32)

src = r"""
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
using U=uint64_t;
struct X{U a,b;};
static U randu(U &s){
    U z=(s+=0x9e3779b97f4a7c15ULL);
    z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
    z=(z^(z>>27))*0x94d049bb133111ebULL;
    return z^(z>>31);
}
static bool hit(X x,X y){return (x.a&y.a)|(x.b&y.b);}
template<class F> void bits(X v,F f){
    for(U t=v.a;t;t&=t-1)f(__builtin_ctzll(t));
    for(U t=v.b;t;t&=t-1)f(64+__builtin_ctzll(t));
}
struct Idx{
    int N,W;std::vector<U> v;
    Idx(int n):N(n),W((n+63)/64),v(104*W){}
    void toggle(int i,X x){
        bits(x,[&](int k){v[k*W+(i>>6)]^=1ULL<<(i&63);});
    }
};
struct Query {
    const U *p[13];int W,N;
    Query(const Idx& idx,X x):W(idx.W),N(idx.N){
        int n=0;bits(x,[&](int k){p[n++]=idx.v.data()+k*W;});
    }
    U ok(int w) const{
        U v=~(p[0][w]|p[1][w]|p[2][w]|p[3][w]|p[4][w]|p[5][w]|
              p[6][w]|p[7][w]|p[8][w]|p[9][w]|p[10][w]|p[11][w]|p[12][w]);
        if(w==W-1 && (N&63))v&=(1ULL<<(N&63))-1;
        return v;
    }
    template<class F> bool visit(U &s,int lim,const U* avail,F f) const{
        int w=randu(s)%W;const int shift=randu(s)&63;
        for(int t=0;t<std::min(lim,W);t++,w=(w+1==W?0:w+1)){
            U v=ok(w);if(avail)v&=avail[w];
            if(!v)continue;
            U a=(v>>shift)|(v<<((-shift)&63));
            while(a){
                int j=(__builtin_ctzll(a)+shift)&63;a&=a-1;
                if(f(64*w+j))return true;
            }
        }
        return false;
    }
};
extern "C" int pairup(int N,const X*l,const X*r,int*m,U s){
    Idx idx(N);std::vector<U> free(idx.W,~0ULL);std::vector<int> inv(N,-1),left,right;
    for(int j=0;j<N;j++)idx.toggle(j,r[j]);
    for(int i=0;i<N;i++){
        m[i]=-1;Query q(idx,l[i]);
        q.visit(s,idx.W,free.data(),[&](int b){
            m[i]=b;inv[b]=i;free[b>>6]^=1ULL<<(b&63);return true;
        });
        if(m[i]<0)left.push_back(i);
    }
    for(int j=0;j<N;j++)if(inv[j]<0)right.push_back(j);
    for(int i:left){
        int t=right.back();
        if(!hit(l[i],r[t])){m[i]=t;inv[t]=i;right.pop_back();continue;}
        Query q(idx,l[i]);
        q.visit(s,idx.W,nullptr,[&](int b){
            int k=inv[b];if(k<0 || hit(l[k],r[t]))return false;
            m[k]=t;inv[t]=k;m[i]=b;inv[b]=i;right.pop_back();return true;
        });
    }
    return (int)right.size();
}
extern "C" void assign(int N,int M,const X*x,const X*seeds,int *m,int stage,
                       int*st,U s,double limit){
    auto begin=std::chrono::steady_clock::now();
    auto timeout=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>limit;};
    Idx base(M);for(int b=0;b<M;b++)base.toggle(b,seeds[b]);
    Idx live=base;
    std::vector<X> u(seeds,seeds+M);
    std::vector<int> first(M,-1),next(N,-1),todo;
    auto add=[&](int i,int b){
        m[i]=b;next[i]=first[b];first[b]=i;live.toggle(b,x[i]);
        u[b].a^=x[i].a;u[b].b^=x[i].b;
    };
    for(int i=0;i<N;i++){int b=m[i];if(b<0)todo.push_back(i);else add(i,b);}
    if(stage==0){
        std::vector<int> score(N);
        for(int i:todo){
            Query q(base,x[i]);int z=0;
            for(int j=0;j<48;j++)z+=__builtin_popcountll(q.ok(randu(s)%q.W));
            int ears=__builtin_popcount((unsigned)x[i].a&65535);
            score[i]=z*8-ears*48;
        }
        std::stable_sort(todo.begin(),todo.end(),[&](int i,int j){return score[i]<score[j];});
    }
    int num=0;
    for(int i:todo){
        if(((num++)&1023)==0 && timeout())break;
        Query q(live,x[i]);int best=-1,score=-100;
        int rounds=stage==0?4:1;
        for(int a=0;a<rounds;a++){
            q.visit(s,stage==0?24:q.W,nullptr,[&](int b){
                int z=__builtin_popcount((unsigned)u[b].a&65535);
                if(z>score){best=b;score=z;}return true;
            });
        }
        if(best<0 && stage==0)
            q.visit(s,384,nullptr,[&](int b){best=b;return true;});
        if(best>=0){add(i,best);st[0]++;continue;}
        if(!stage)continue;
        Query qb(base,x[i]);int trials=0;
        qb.visit(s,qb.W,nullptr,[&](int b){
            int victim=-1;
            for(int k=first[b];k>=0;k=next[k])if(hit(x[i],x[k])){
                if(victim>=0)return false;victim=k;
            }
            if(victim<0){add(i,b);st[0]++;return true;}
            Query qv(live,x[victim]);int dest=-1;
            qv.visit(s,stage==1?96:768,nullptr,[&](int d){dest=d;return true;});
            if(dest<0)return ++trials>=(stage==1?48:192);
            int *ptr=&first[b];while(*ptr!=victim)ptr=&next[*ptr];*ptr=next[victim];
            live.toggle(b,x[victim]);u[b].a^=x[victim].a;u[b].b^=x[victim].b;
            add(victim,dest);add(i,b);st[1]++;return true;
        });
    }
    st[2]=num;
}
"""
work = tempfile.TemporaryDirectory(prefix="kalai4-")
p = Path(work.name)
(p/"solve.cc").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
subprocess.run([cc,"-O3","-std=c++17","-march=native","-shared","-fPIC",
                str(p/"solve.cc"),"-o",str(p/"solve.so")],check=True)
lib = ct.CDLL(str(p/"solve.so"))
I,P,S = ct.c_int,ct.c_void_p,ct.c_uint64
lib.pairup.argtypes=[I,P,P,P,S]
lib.pairup.restype=I
lib.assign.argtypes=[I,I,P,P,P,I,P,S,ct.c_double]
lib.assign.restype=None

for d in range(3,9):
    if time.monotonic()-start>225:
        break
    # Every chord of an anchor with tips 0,d crosses (0,d). Test the
    # whole class together, using the union of its actual chord masks.
    anchors = ids(active & (ear==((1<<0)|(1<<d))))
    union = np.bitwise_or.reduce(T[anchors],axis=0)
    pool = active & np.any(T&union,axis=1)
    k = bit[0,d]
    assert np.array_equal(pool,active & ((T[:,k//64]&np.uint64(1<<(k%64)))==0))
    A,B = (ear&1)!=0,(ear&(1<<d))!=0
    C,L,R,D = map(ids,(pool&A&B,pool&A&~B,pool&B&~A,pool&~A&~B))
    assert len(L)==len(R) and np.all(pool[active&(A|B)])
    print("distance",d,"anchors",len(anchors),"joint pool",pool.sum(),
          "common/exclusive/extras",len(C),len(L),len(D),"spare bins",M-len(C)-len(L),flush=True)
    rng = np.random.default_rng(164000+d)
    rng.shuffle(L);rng.shuffle(R);rng.shuffle(D)
    left,right = T[L],T[R]
    m = np.empty(len(L),np.int32)
    miss = lib.pairup(len(L),left.ctypes.data,right.ctypes.data,m.ctypes.data,164100+d)
    if miss:
        print("matching heuristic stalled",miss,"not a Hall certificate",flush=True)
        break
    assert np.array_equal(np.sort(m),np.arange(len(R))) and not np.any(left&right[m])
    print("exclusive matching verified",len(m),"seconds",round(time.monotonic()-start,1),flush=True)
    seeds=np.zeros((M,2),np.uint64)
    perm=rng.permutation(np.arange(M,dtype=np.int32))
    common=perm[:len(C)]
    pair=perm[len(C):len(C)+len(L)]
    seeds[common]=T[C]
    seeds[pair]=left|right[m]
    x=T[D]
    own=np.full(len(x),-1,np.int32)
    for stage in range(4):
        remaining=270-(time.monotonic()-start)
        if remaining<3:
            break
        st=np.zeros(3,np.int32)
        lib.assign(len(x),M,x.ctypes.data,seeds.ctypes.data,own.ctypes.data,stage,
                   st.ctypes.data,164200+10*d+stage,min(remaining,85.0))
        print("stage",stage,"direct / relocation / visited",st.tolist(),"missing",
              int((own<0).sum()),"seconds",round(time.monotonic()-start,1),flush=True)
        if np.all(own>=0) or (stage>1 and not st[:2].sum()):
            break
    owner=np.full(len(T),-1,np.int32)
    owner[C]=common
    owner[L]=owner[R[m]]=pair
    owner[D]=own
    covered=ids(owner>=0)
    assert np.all(pool[covered])
    s=covered[np.argsort(owner[covered],kind="stable")]
    sizes=np.bincount(owner[s],minlength=M)
    starts=sizes.cumsum()-sizes
    checks=0
    for j in range(1,int(sizes.max())):
        v=starts[sizes>j]
        for i in range(j):
            assert not np.any(T[s[v+i]]&T[s[v+j]])
            checks+=len(v)
    print("verified bins histogram",np.bincount(sizes).tolist(),"pair checks",checks,
          "owner SHA256",hashlib.sha256(owner.astype("<i4",copy=False).tobytes()).hexdigest(),flush=True)
    if np.any(own<0):
        h=D[own<0]
        hits=[int(np.any(T[h]&T[t],axis=1).sum()) for t in anchors]
        print("uncovered by ear count",np.bincount(ne[h],minlength=9).tolist(),
              "min/max uncovered in individual anchor pools",min(hits),max(hits),
              "anchors individually covered",hits.count(0),flush=True)
        break
    assert np.array_equal(owner>=0,pool)
    peel=active&(two_d==d)
    print("CERTIFIED distance class",d,"peeled",int(peel.sum()),flush=True)
    active[peel]=False
print("remaining active two-ear",int(np.count_nonzero(active&(ne==2))),
      "three-ear",int(np.count_nonzero(active&(ne==3))),flush=True)
```
