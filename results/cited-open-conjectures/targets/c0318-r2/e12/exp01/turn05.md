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
M = 742900
ch = [tuple(sorted(((i-1)%16,(i+1)%16))) for i in range(16)]
ch += [tuple(sorted((i,(i+d)%16))) for d in range(3,8) for i in range(16)]
ch += [(i,i+8) for i in range(8)]
bit = {e:k for k,e in enumerate(ch)}
def mask(es):
    z = [0,0]
    for e in es:
        k = bit[e]
        z[k//64] |= 1<<(k%64)
    return np.array(z,np.uint64)
@lru_cache(None)
def triang(i,j):
    if j-i<=2:
        return np.zeros((1,2),np.uint64)
    parts = []
    for k in range(i+1,j):
        m = mask(e for e in ((i,k),(k,j)) if e in bit)
        parts.append((triang(i,k)[:,None,:]|triang(k,j)[None,:,:]|m).reshape(-1,2))
    return np.concatenate(parts)
T = triang(0,15)
triang.cache_clear()
assert len(T)==2674440
def ids(x):
    return np.flatnonzero(x).astype(np.int32)
def meets(X,u):
    return ((X[:,0]&u[0])|(X[:,1]&u[1]))!=0
ear = (T[:,0]&np.uint64(65535)).astype(np.uint16)
dist = np.zeros(65536,np.uint8)
for i in range(16):
    for j in range(i+1,16):
        dist[(1<<i)|(1<<j)]=min(j-i,16-j+i)
td = dist[ear]
active = (td==0)|(td>=4)
assert np.count_nonzero(~active)==208

src = r"""
#include <cstdint>
#include <vector>
#include <algorithm>
#include <chrono>
using U=uint64_t;
struct X{U a,b;};
static U rnd(U &s){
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
    void tog(int i,X x){
        bits(x,[&](int k){v[k*W+(i>>6)]^=1ULL<<(i&63);});
    }
};
struct Query {
    const U *p[13];int W,N;
    Query(const Idx& idx,X x):W(idx.W),N(idx.N){
        int n=0;bits(x,[&](int k){p[n++]=idx.v.data()+k*W;});
    }
    U ok(int w)const{
        U v=~(p[0][w]|p[1][w]|p[2][w]|p[3][w]|p[4][w]|p[5][w]|
              p[6][w]|p[7][w]|p[8][w]|p[9][w]|p[10][w]|p[11][w]|p[12][w]);
        if(w==W-1 && (N&63))v&=(1ULL<<(N&63))-1;
        return v;
    }
    template<class F> bool visit(U &s,int lim,const U* avail,F f)const{
        int w=rnd(s)%W,shift=rnd(s)&63;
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
    int find(U &s,int lim)const{
        int b=-1;visit(s,lim,nullptr,[&](int j){b=j;return true;});return b;
    }
};
extern "C" int pairs(int N,const X*l,const X*r,int*m,U s){
    Idx idx(N);std::vector<U> free(idx.W,~0ULL);
    std::vector<int> inv(N,-1),left,right;
    for(int j=0;j<N;j++)idx.tog(j,r[j]);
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
    return right.size();
}
extern "C" void assign(int N,int M,const X*x,const X*seeds,int *m,int stage,
                       U s,double limit){
    auto begin=std::chrono::steady_clock::now();
    auto timeout=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()>limit;};
    Idx base(M);for(int b=0;b<M;b++)base.tog(b,seeds[b]);
    Idx live=base;
    std::vector<X> u(seeds,seeds+M);
    std::vector<int> first(M,-1),next(N,-1),todo;
    auto add=[&](int i,int b){
        m[i]=b;next[i]=first[b];first[b]=i;live.tog(b,x[i]);
        u[b].a^=x[i].a;u[b].b^=x[i].b;
    };
    auto drop=[&](int i,int b){
        int *a=&first[b];while(*a!=i)a=&next[*a];*a=next[i];
        live.tog(b,x[i]);u[b].a^=x[i].a;u[b].b^=x[i].b;m[i]=-1;
    };
    for(int i=0;i<N;i++){int b=m[i];if(b<0)todo.push_back(i);else add(i,b);}
    if(stage==0){
        std::vector<int> score(N);
        for(int i:todo){
            Query q(live,x[i]);int z=0;
            for(int j=0;j<48;j++)z+=__builtin_popcountll(q.ok(rnd(s)%q.W));
            score[i]=z*8-48*__builtin_popcount((unsigned)x[i].a&65535);
        }
        std::stable_sort(todo.begin(),todo.end(),[&](int i,int j){return score[i]<score[j];});
    }
    int num=0;
    for(int i:todo){
        if(((num++)&255)==0 && timeout())break;
        Query q(live,x[i]);int best=-1,score=-100;
        if(!stage){
            for(int a=0;a<4;a++){
                int b=q.find(s,24);if(b<0)continue;
                int z=__builtin_popcount((unsigned)u[b].a&65535);
                if(z>score){best=b;score=z;}
            }
            if(best<0)best=q.find(s,512);
        }else best=q.find(s,q.W);
        if(best>=0){add(i,best);continue;}
        if(!stage)continue;
        Query qb(base,x[i]);int trials=0;
        qb.visit(s,qb.W,nullptr,[&](int b){
            int a=-1,c=-1;
            for(int k=first[b];k>=0;k=next[k])if(hit(x[i],x[k])){
                if(a<0)a=k;else if(c<0 && stage>=3)c=k;else return false;
            }
            if(a<0){add(i,b);return true;}
            int lim=stage==1?96:(stage==2?600:1600);
            Query qa(live,x[a]);int da=qa.find(s,lim);
            if(da>=0){
                int dc=-1;
                if(c>=0){
                    Query qc(live,x[c]);
                    qc.visit(s,lim,nullptr,[&](int j){
                        if(j==da)return false;dc=j;return true;
                    });
                }
                if(c<0 || dc>=0){
                    drop(a,b);add(a,da);
                    if(c>=0){drop(c,b);add(c,dc);}
                    add(i,b);return true;
                }
            }
            return ++trials>=(stage==1?32:(stage==2?160:450));
        });
    }
}
extern "C" int verify(int N,int M,const X*x,const int*m,int *loads){
    std::vector<X> u(M,X{0,0});
    for(int i=0;i<N;i++)if(m[i]>=0){
        int b=m[i];if(b>=M || hit(u[b],x[i]))return i;
        u[b].a|=x[i].a;u[b].b|=x[i].b;loads[b]++;
    }
    return -1;
}
"""
tmp = tempfile.TemporaryDirectory(prefix="kalai5-")
w = Path(tmp.name)
(w/"s.cc").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-march=native","-std=c++17","-fPIC","-shared",str(w/"s.cc"),"-o",str(w/"s.so")],check=True)
lib = ct.CDLL(str(w/"s.so"))
I,P,S = ct.c_int,ct.c_void_p,ct.c_uint64
lib.pairs.argtypes=[I,P,P,P,S]
lib.pairs.restype=I
lib.assign.argtypes=[I,I,P,P,P,I,S,ct.c_double]
lib.assign.restype=None
lib.verify.argtypes=[I,I,P,P,P]
lib.verify.restype=I

def elapsed():
    return time.monotonic()-start
class Budget(Exception):
    pass
dig = hashlib.sha256()
for d in range(4,9):
    if elapsed()>270:
        break
    anchorids = ids(ear==((1<<0)|(1<<d)))
    # A two-ear anchor is a lattice path: at layer s=(a-1)+(15-b)
    # it has exactly one chord (a,b) with 1<=a<d<b<=15.
    paths = {}
    for t in anchorids:
        v = [-1]*13
        for a in range(1,d):
            for b in range(d+1,16):
                k=bit[a,b]
                if int(T[t,k//64])>>(k%64)&1:
                    s=a-1+15-b
                    assert v[s]<0
                    v[s]=a
        assert min(v)>=1
        paths[tuple(v)]=int(t)
    maps = [(s,r) for s in (-1,1) for r in range(16)
            if {r,(s*d+r)%16}=={0,d}]
    unseen = set(paths.values())
    reps, feats, multiplicity = [],[],[]
    for v,t in sorted(paths.items(),key=lambda z:(sum(z[0]),z[0])):
        if t not in unseen:
            continue
        edges=[(a,15-(s-a+1)) for s,a in enumerate(v)]
        orbit=set()
        for sg,r in maps:
            e=[tuple(sorted(((sg*a+r)%16,(sg*b+r)%16))) for a,b in edges]
            pv=[-1]*13
            for a,b in e:
                assert 1<=a<d<b
                pv[a-1+15-b]=a
            orbit.add(paths[tuple(pv)])
        assert orbit<=unseen
        unseen-=orbit
        reps.append(t)
        feats.append([sum(v),*v[1:-1],sum(v[:7]),sum(v[6:]),sum(v[3:10])])
        multiplicity.append(len(orbit)*(8 if d==8 else 16))
    assert not unseen and sum(multiplicity)==int(np.count_nonzero(td==d))
    reps=np.array(reps,np.int32)
    feats=np.array(feats,np.int32)
    mult=np.array(multiplicity,np.int32)
    rng=np.random.default_rng(165000+d)
    A,B=(ear&1)!=0,(ear&(1<<d))!=0
    C,L,R=map(ids,(active&A&B,active&A&~B,active&B&~A))
    rng.shuffle(L);rng.shuffle(R)
    left,right=T[L],T[R]
    match=np.empty(len(L),np.int32)
    assert len(L)==len(R)
    miss=lib.pairs(len(L),left.ctypes.data,right.ctypes.data,match.ctypes.data,165100+d)
    if miss:
        print("exclusive matching stalled; no Hall claim",d,miss,flush=True)
        break
    assert np.array_equal(np.sort(match),np.arange(len(R))) and not np.any(left&right[match])
    perm=rng.permutation(np.arange(M,dtype=np.int32))
    common=perm[:len(C)]
    pair=perm[len(C):len(C)+len(L)]
    seeds=np.zeros((M,2),np.uint64)
    seeds[common]=T[C]
    seeds[pair]=left|right[match]
    seed_owner=np.full(len(T),-1,np.int32)
    seed_owner[C]=common
    seed_owner[L]=seed_owner[R[match]]=pair
    rootmask=np.bitwise_or.reduce(T[reps],axis=0)
    D=ids(active&~A&~B&meets(T,rootmask))
    rng.shuffle(D)
    proved=np.zeros(len(reps),bool)
    stats=[0,0,0,0]
    print("distance",d,"physical class",int(mult.sum()),"representatives",len(reps),
          "oriented root pool",len(D)+len(C)+len(L)+len(R),"seconds",round(elapsed(),1),flush=True)

    def visit(g,rows,own,node):
        if elapsed()>278:
            raise Budget
        x=T[rows]
        stats[0]+=1
        for stage in range(6):
            missing=int(np.count_nonzero(own<0))
            if not missing:
                break
            if elapsed()>278:
                raise Budget
            if stage==1 and len(g)>1 and missing>90000:
                break
            if stage==2 and len(g)>1 and missing>8000:
                break
            if stage==3 and len(g)>1 and missing>1200:
                break
            cap=16 if len(g)==1 else (6 if stage==0 else 3.5)
            lib.assign(len(x),M,x.ctypes.data,seeds.ctypes.data,own.ctypes.data,min(stage,3),
                       165000000+100000*d+17*node+stage,min(cap,280-elapsed()))
        bad=ids(own<0)
        if not len(bad):
            owner=seed_owner.copy()
            owner[rows]=own
            target=active&meets(T,np.bitwise_or.reduce(T[reps[g]],axis=0))
            assert np.array_equal(target,owner>=0)
            loads=np.zeros(M,np.int32)
            assert lib.verify(len(T),M,T.ctypes.data,owner.ctypes.data,loads.ctypes.data)==-1
            members=int(target.sum())
            assert loads.sum()==members
            checks=int(np.dot(loads.astype(np.int64),loads-1)//2)
            h=hashlib.sha256(owner.astype("<i4",copy=False).tobytes()).digest()
            dig.update(reps[g].astype("<i4").tobytes()+h)
            assert not np.any(proved[g])
            proved[g]=True
            stats[1]+=1;stats[2]+=members;stats[3]+=checks
            if stats[1]<=2 or stats[1]%16==0:
                print(" verified node",node,"anchors",len(g),"pool",members,"histogram",
                      np.bincount(loads).tolist(),"owner",h.hex()[:24],
                      "class members certified",int(mult[proved].sum()),flush=True)
            return
        if len(g)==1:
            print("single anchor stalled",int(reps[g[0]]),"unplaced",len(bad),flush=True)
            return
        # Select a balanced path cut by estimated loss of hard as well as
        # ordinary rows from the two child pools. Parents need not certify.
        sm=x[bad[::max(1,len(bad)//1800)]]
        sn=x[::max(1,len(x)//1800)]
        best=None
        seen=set()
        for j in range(feats.shape[1]):
            z=feats[g,j]
            for cut in np.unique(np.quantile(z,[.33,.5,.67],method="nearest")):
                choose=z<=cut
                size=int(choose.sum())
                if min(size,len(g)-size)<max(1,len(g)//8):
                    continue
                tag=choose.tobytes()
                if tag in seen:
                    continue
                seen.add(tag)
                gg=(g[choose],g[~choose])
                us=[np.bitwise_or.reduce(T[reps[a]],axis=0) for a in gg]
                costs=[.70*meets(sm,u).mean()+.30*meets(sn,u).mean() for u in us]
                val=max(costs)+.45*min(costs)+.025*abs(2*size/len(g)-1)
                if best is None or val<best[0]:
                    best=(val,gg,us)
        if best is None:
            gg=np.array_split(g,2)
            us=[np.bitwise_or.reduce(T[reps[a]],axis=0) for a in gg]
        else:
            _,gg,us=best
        if node==1:
            print(" root missing",len(bad),"splitting into",[len(a) for a in gg],flush=True)
        for k,(a,u) in enumerate(zip(gg,us)):
            take=meets(x,u)
            visit(a,rows[take],own[take],node*2+k)

    try:
        visit(np.arange(len(reps),dtype=np.int32),D,np.full(len(D),-1,np.int32),1)
    except Budget:
        pass
    print("distance result",d,"proved members / orbits",int(mult[proved].sum()),int(proved.sum()),
          "of",int(mult.sum()),len(reps),"nodes / certificates / covered incidence / pair checks",stats,
          "seconds",round(elapsed(),1),"replay digest",dig.hexdigest(),flush=True)
    if not proved.all():
        print("not certified representatives",reps[~proved][:24].tolist(),flush=True)
        break
    active[td==d]=False
    print("PEELED distance",d,"remaining two-ear",int(np.count_nonzero(active&(td!=0))),flush=True)
```
