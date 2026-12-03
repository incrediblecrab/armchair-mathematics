```python
import ctypes as ct
import hashlib
import itertools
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
@lru_cache(None)
def triang(i,j):
    if j-i<=2:
        return np.zeros((1,2),np.uint64)
    parts=[]
    for k in range(i+1,j):
        m=[0,0]
        for e in ((i,k),(k,j)):
            if e in bit:
                h=bit[e];m[h//64]|=1<<(h%64)
        parts.append((triang(i,k)[:,None,:]|triang(k,j)[None,:,:]|np.array(m,np.uint64)).reshape(-1,2))
    return np.concatenate(parts)
T=triang(0,15)
triang.cache_clear()
assert len(T)==2674440
def ids(x):
    return np.flatnonzero(x).astype(np.int32)
def meets(x,y):
    return ((x[:,0]&y[0])|(x[:,1]&y[1]))!=0
ear=(T[:,0]&np.uint64(65535)).astype(np.uint16)
pc=np.fromiter((i.bit_count() for i in range(65536)),np.uint8)
ne=pc[ear]
active=ne>=3
assert np.count_nonzero(~active)==32768
classes=sorted({tuple(sorted((j-i,k-j,16+i-k)))
                for i,j,k in itertools.combinations(range(16),3)
                if min(j-i,k-j,16+i-k)>=2})
ecode=np.full(65536,-1,np.int16)
for i,j,k in itertools.combinations(range(16),3):
    key=tuple(sorted((j-i,k-j,16+i-k)))
    if key in classes:
        ecode[(1<<i)|(1<<j)|(1<<k)]=classes.index(key)
cl=ecode[ear]
assert np.count_nonzero(cl>=0)==360448
print("three-ear inventory",[(g,int(np.count_nonzero(cl==i))) for i,g in enumerate(classes)],flush=True)

src=r"""
#include <cstdint>
#include <vector>
#include <algorithm>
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
struct Index{
    int N,W;std::vector<U> v;
    Index(int n):N(n),W((n+63)/64),v(104*W){}
    void tog(int i,X x){
        bits(x,[&](int k){v[k*W+(i>>6)]^=1ULL<<(i&63);});
    }
};
struct Query {
    const U *p[104];int W,N,n=0;
    Query(const Index& idx,X x):W(idx.W),N(idx.N){
        bits(x,[&](int k){p[n++]=idx.v.data()+k*W;});
    }
    U ok(int w)const{
        U v=0;
        if(n==13 || n==26){
            v=p[0][w]|p[1][w]|p[2][w]|p[3][w]|p[4][w]|p[5][w]|p[6][w]|
              p[7][w]|p[8][w]|p[9][w]|p[10][w]|p[11][w]|p[12][w];
            if(n==26)v|=p[13][w]|p[14][w]|p[15][w]|p[16][w]|p[17][w]|p[18][w]|p[19][w]|
                         p[20][w]|p[21][w]|p[22][w]|p[23][w]|p[24][w]|p[25][w];
        }else for(int i=0;i<n;i++)v|=p[i][w];
        v=~v;
        if(w==W-1 && (N&63))v&=(1ULL<<(N&63))-1;
        return v;
    }
    template<class F> bool visit(U &s,int lim,const U* avail,F f)const{
        int w=rnd(s)%W,shift=rnd(s)&63;
        for(int t=0;t<std::min(lim,W);t++,w=(w+1==W?0:w+1)){
            if(avail && !avail[w])continue;
            U v=ok(w);if(avail)v&=avail[w];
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
extern "C" int pairup(int N,int R,const X*l,const X*r,int*m,U s){
    Index idx(R);std::vector<U> avail(idx.W,~0ULL);
    std::vector<int> inv(R,-1),left,right;
    for(int j=0;j<R;j++)idx.tog(j,r[j]);
    for(int i=0;i<N;i++){
        m[i]=-1;Query q(idx,l[i]);
        q.visit(s,idx.W,avail.data(),[&](int b){
            m[i]=b;inv[b]=i;avail[b>>6]^=1ULL<<(b&63);return true;
        });
        if(m[i]<0)left.push_back(i);
    }
    for(int j=0;j<R;j++)if(inv[j]<0)right.push_back(j);
    for(int pass=0;pass<2 && !right.empty();pass++){
        for(int i:left)if(m[i]<0 && !right.empty()){
            int h=rnd(s)%right.size(),t=right[h];
            auto take=[&](){right[h]=right.back();right.pop_back();};
            if(!hit(l[i],r[t])){m[i]=t;inv[t]=i;take();continue;}
            Query q(idx,l[i]);
            q.visit(s,384,nullptr,[&](int b){
                int k=inv[b];if(k<0 || hit(l[k],r[t]))return false;
                m[k]=t;inv[t]=k;m[i]=b;inv[b]=i;take();return true;
            });
        }
    }
    return std::count(m,m+N,-1);
}
extern "C" void assign(int N,int M,const X*x,const X*seeds,int *m,int stage,U s){
    Index base(M);for(int b=0;b<M;b++)base.tog(b,seeds[b]);
    Index live=base;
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
    if(stage==0 && todo.size()>30000){
        std::vector<int> score(N);
        for(int i:todo){
            Query q(live,x[i]);int z=0;
            for(int j=0;j<32;j++)z+=__builtin_popcountll(q.ok(rnd(s)%q.W));
            score[i]=z*8-32*__builtin_popcount((unsigned)x[i].a&65535);
        }
        std::stable_sort(todo.begin(),todo.end(),[&](int i,int j){return score[i]<score[j];});
    }
    for(int i:todo){
        Query q(live,x[i]);int best=-1,score=-100;
        if(!stage){
            for(int a=0;a<4;a++){
                int b=q.find(s,24);if(b<0)continue;
                int z=__builtin_popcount((unsigned)u[b].a&65535);
                if(z>score){best=b;score=z;}
            }
            if(best<0)best=q.find(s,384);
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
            return ++trials>=(stage==1?32:(stage==2?128:400));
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
tmp=tempfile.TemporaryDirectory(prefix="kalai6-")
w=Path(tmp.name)
(w/"s.cc").write_text(src)
cc=shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
subprocess.run([cc,"-O3","-std=c++17","-march=native","-shared","-fPIC",str(w/"s.cc"),"-o",str(w/"s.so")],check=True)
lib=ct.CDLL(str(w/"s.so"))
I,P,S=ct.c_int,ct.c_void_p,ct.c_uint64
lib.pairup.argtypes=[I,I,P,P,P,S];lib.pairup.restype=I
lib.assign.argtypes=[I,I,P,P,P,I,S];lib.assign.restype=None
lib.verify.argtypes=[I,I,P,P,P];lib.verify.restype=I
def elapsed():
    return round(time.monotonic()-start,1)
def match(l,r,seed):
    l=np.ascontiguousarray(l);r=np.ascontiguousarray(r)
    m=np.empty(len(l),np.int32)
    miss=lib.pairup(len(l),len(r),l.ctypes.data,r.ctypes.data,m.ctypes.data,seed)
    good=m>=0
    assert miss==np.count_nonzero(~good) and len(np.unique(m[good]))==good.sum()
    assert not np.any(l[good]&r[m[good]])
    free=np.ones(len(r),bool);free[m[good]]=False
    return m,free
class Budget(Exception):
    pass
for ci,(a,b,c) in enumerate(classes):
    if elapsed()>264:
        break
    rng=np.random.default_rng(166000+ci)
    tips=(0,a,a+b)
    em=sum(1<<j for j in tips)
    anchors=ids(ear==em)
    key=lambda t: (int(T[t,0]),int(T[t,1]))
    lookup={key(t):int(t) for t in anchors}
    stabil=[(s,r) for s in (-1,1) for r in range(16)
            if {(s*j+r)%16 for j in tips}==set(tips)]
    perms=[[bit[tuple(sorted(((s*i+r)%16,(s*j+r)%16)))] for i,j in ch] for s,r in stabil]
    unseen=set(lookup.values())
    reps=[];mult=[]
    for t in sorted(unseen):
        if t not in unseen:continue
        lo,hi=key(t)
        ks=[k for k in range(104) if ((lo if k<64 else hi)>>(k%64))&1]
        orb=set()
        for perm in perms:
            z=sum(1<<perm[k] for k in ks)
            orb.add(lookup[z&((1<<64)-1),z>>64])
        assert orb<=unseen
        unseen-=orb;reps.append(t);mult.append(len(orb)*32//len(stabil))
    reps=np.array(reps,np.int32);mult=np.array(mult,np.int32)
    assert not unseen and int(mult.sum())==np.count_nonzero(cl==ci)
    flags=sum((((ear>>j)&1).astype(np.uint8)<<h) for h,j in enumerate(tips))
    groups=[ids(active&(flags==k)) for k in range(1,8)]
    for v in groups:rng.shuffle(v)
    one,two,ab,four,ac,bc,abc=groups
    owner0=np.full(len(T),-1,np.int32)
    seeds=np.zeros((M,2),np.uint64)
    nb=0
    def new(v):
        global nb
        ix=np.arange(nb,nb+len(v),dtype=np.int32);nb+=len(v)
        assert nb<=M
        seeds[ix]=T[v];owner0[v]=ix
        return ix
    new(abc)
    for double,single,h in [(ac,two,0),(bc,one,1)]:
        q=new(double)
        m,free=match(T[double],T[single],166100+10*ci+h)
        g=m>=0
        owner0[single[m[g]]]=q[g];seeds[q[g]]|=T[single[m[g]]]
        if h: one=single[free]
        else: two=single[free]
    qab=new(ab)
    qa=new(one)
    m,free=match(T[one],T[two],166102+10*ci)
    g=m>=0
    owner0[two[m[g]]]=qa[g];seeds[qa[g]]|=T[two[m[g]]]
    qb=new(two[free])
    need=np.concatenate((qa,qb,qab))
    # Leave easy one-triangulation AB seeds last for the greedy pass.
    m,free=match(seeds[need],T[four],166103+10*ci)
    g=m>=0
    owner0[four[m[g]]]=need[g];seeds[need[g]]|=T[four[m[g]]]
    if nb+free.sum()>M:
        print("three-star seed attempt stalled",ci,nb,int(free.sum()),"not a deficiency",flush=True)
        break
    new(four[free])
    perm=rng.permutation(np.arange(M,dtype=np.int32))
    seeds[perm]=seeds.copy()
    pos=owner0>=0
    owner0[pos]=perm[owner0[pos]]
    assert np.array_equal(pos,active&(flags!=0))
    sv=np.zeros(M,np.int32)
    assert lib.verify(len(T),M,T.ctypes.data,owner0.ctypes.data,sv.ctypes.data)==-1
    print("class",ci,(a,b,c),"physical/reps",int(mult.sum()),len(reps),
          "verified seed histogram",np.bincount(sv).tolist(),"seconds",elapsed(),flush=True)
    u=np.bitwise_or.reduce(T[reps],axis=0)
    D=ids(active&(flags==0)&meets(T,u));rng.shuffle(D)
    # Features are the two endpoints of successive cuts along each of the
    # three dual-tree arms. Repeat the last cut after an arm terminates.
    feats=[]
    for t in reps:
        lo,hi=key(t);branches=[[] for _ in tips]
        for k,(i,j) in enumerate(ch):
            if not (((lo if k<64 else hi)>>(k%64))&1):continue
            for u,v in ((i,j),(j,i)):
                length=(v-u)%16
                inside=[q for q,tip in enumerate(tips) if 0<(tip-u)%16<length]
                if len(inside)==1:
                    q=inside[0];branches[q].append((length,(tips[q]-u)%16))
        fv=[]
        for br in branches:
            br.sort()
            assert br and br[0]==(2,1) and len({l for l,_ in br})==len(br)
            p=[z for _,z in br]
            fv.extend([len(p),sum(p),*[(p[min(i,len(p)-1)]) for i in range(1,12)]])
        feats.append(fv)
    feats=np.array(feats,np.int16)
    proved=np.zeros(len(reps),bool);dig=hashlib.sha256();stat=[0,0,0,0]
    def visit(g,rows,own,node):
        if elapsed()>274:raise Budget
        stat[0]+=1;x=T[rows]
        for stage in range(5):
            n=int((own<0).sum())
            if not n:break
            if len(g)>1 and ((stage==1 and n>48000) or (stage==2 and n>7000) or (stage==3 and n>600)):break
            if elapsed()>274:raise Budget
            lib.assign(len(x),M,x.ctypes.data,seeds.ctypes.data,own.ctypes.data,min(stage,3),
                       1660000000+1000000*ci+31*node+stage)
        bad=ids(own<0)
        if not len(bad):
            owner=owner0.copy();owner[rows]=own
            target=active&meets(T,np.bitwise_or.reduce(T[reps[g]],axis=0))
            assert np.array_equal(owner>=0,target)
            loads=np.zeros(M,np.int32)
            assert lib.verify(len(T),M,T.ctypes.data,owner.ctypes.data,loads.ctypes.data)==-1
            members=int(target.sum());assert loads.sum()==members
            checks=int(np.dot(loads.astype(np.int64),loads-1)//2)
            h=hashlib.sha256(owner.astype("<i4",copy=False).tobytes()).digest()
            dig.update(reps[g].astype("<i4").tobytes()+h)
            assert not np.any(proved[g]);proved[g]=True
            stat[1]+=1;stat[2]+=members;stat[3]+=checks
            if stat[1]==1 or stat[1]%16==0:
                print(" verified",ci,node,"anchors",len(g),"pool",members,"histogram",
                      np.bincount(loads).tolist(),"digest",h.hex()[:24],flush=True)
            return
        if len(g)==1:
            print("singleton stall",int(reps[g[0]]),"unplaced",len(bad),flush=True)
            return
        sm=x[bad[::max(1,len(bad)//768)]]
        sn=x[::max(1,len(x)//768)]
        best=None;seen=set()
        for j in range(feats.shape[1]):
            z=feats[g,j]
            for cut in np.unique(np.quantile(z,[.33,.50,.67],method="nearest")):
                choose=z<=cut;sz=int(choose.sum())
                if min(sz,len(g)-sz)<max(1,len(g)//10):continue
                tag=choose.tobytes()
                if tag in seen:continue
                seen.add(tag)
                gg=(g[choose],g[~choose])
                us=[np.bitwise_or.reduce(T[reps[h]],axis=0) for h in gg]
                costs=[.70*meets(sm,u).mean()+.30*meets(sn,u).mean() for u in us]
                val=max(costs)+.45*min(costs)+.03*abs(2*sz/len(g)-1)
                if best is None or val<best[0]:best=(val,gg,us)
        if best is None:
            gg=np.array_split(g,2)
            us=[np.bitwise_or.reduce(T[reps[h]],axis=0) for h in gg]
        else:_,gg,us=best
        if node==1:print(" root missing",len(bad),"children",[len(z) for z in gg],flush=True)
        for k,(h,u) in enumerate(zip(gg,us)):
            take=meets(x,u);visit(h,rows[take],own[take],2*node+k)
    try:
        visit(np.arange(len(reps),dtype=np.int32),D,np.full(len(D),-1,np.int32),1)
    except Budget:
        pass
    print("class result",ci,"physical",int(mult[proved].sum()),"/",int(mult.sum()),
          "orbits",int(proved.sum()),"/",len(reps),"nodes/certs/incidences/pairs",stat,
          "digest",dig.hexdigest(),"seconds",elapsed(),flush=True)
    if not proved.all():
        print("unproved representatives",reps[~proved][:12].tolist(),flush=True)
        break
    active[cl==ci]=False
    print("PEELED",ci,"remaining three-ear",int(np.count_nonzero(active&(ne==3))),flush=True)
    if np.count_nonzero(active&(ne==3))<=3439:
        print("TERMINAL RESIDUAL THRESHOLD REACHED",flush=True)
        break
```
