```python
import base64, ctypes as ct, subprocess, tempfile, time, zlib
from functools import cache
from pathlib import Path
import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory()
p = Path(tmp.name)
(p/"hk.cpp").write_text(r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <vector>
using U=uint64_t;
struct Pool {
    int w;
    std::vector<U> v;
    std::vector<int> jump;
    Pool(int w):w(w),v(w),jump(w+1){}
    void add(int j){v[j>>6]|=U(1)<<(j&63);}
    void ready(){
        jump[w]=w;
        for(int i=w-1;i>=0;i--)jump[i]=v[i]?i:jump[i+1];
    }
    int next(int i){
        int j=i;while(j!=jump[j])j=jump[j];
        while(j!=i){int k=jump[i];jump[i]=j;i=k;}return j;
    }
    void erase(int j){
        int i=j>>6; v[i]&=~(U(1)<<(j&63));
        if(!v[i])jump[i]=next(i+1);
    }
};
struct Graph {
    int w;
    std::vector<std::array<const U*,6>> row;
    std::array<std::vector<U>,6> tab;
    Graph(int n,int m,const U*a,const U*h,const U*b,const U*g):
        w((m+63)/64),row(n){
        for(int k=0;k<6;k++){
            const U *x=k<3?a:h,*y=k<3?b:g;
            int sh=(k%3)*15;
            std::vector<int> id(32768,-1),val;
            for(int i=0;i<n;i++){
                int z=(x[i]>>sh)&32767;
                if(id[z]<0){id[z]=val.size();val.push_back(z);}
            }
            std::vector<U> single(15*w);
            for(int j=0;j<m;j++){
                int z=(y[j]>>sh)&32767;
                while(z){int t=__builtin_ctz(z);z&=z-1;single[t*w+(j>>6)]|=U(1)<<(j&63);}
            }
            auto &v=tab[k]; v.assign(val.size()*size_t(w),~U(0));
            for(size_t t=0;t<val.size();t++){
                int z=val[t];
                while(z){
                    int b=__builtin_ctz(z);z&=z-1;
                    for(int l=0;l<w;l++)v[t*w+l]&=~single[b*w+l];
                }
            }
            for(int i=0;i<n;i++)row[i][k]=v.data()+size_t(id[(x[i]>>sh)&32767])*w;
        }
    }
    int find(int i,Pool& p,int& pos){
        auto &r=row[i];
        for(int k=p.next(pos);k<w;k=p.next(k+1)){
            U z=p.v[k]&r[0][k]&r[1][k]&r[2][k]&r[3][k]&r[4][k]&r[5][k];
            if(z){pos=k;return 64*k+__builtin_ctzll(z);}
        }
        pos=w;return -1;
    }
};
extern "C" void survives(int n,int m,const U*a,const U*h,const U*b,const U*g,
                         unsigned char*keep){
    Graph G(n,m,a,h,b,g);Pool p(G.w);
    for(int j=0;j<m;j++)p.add(j);p.ready();
    for(int i=0;i<n;i++){int k=0;keep[i]=G.find(i,p,k)<0;}
}
extern "C" int solve(int n,int m,const U*a,const U*h,const U*b,const U*g,
                     int*ma,unsigned char*ca,unsigned char*cb,int*ph){
    Graph G(n,m,a,h,b,g);
    std::vector<int> mb(m,-1);
    int size=0;*ph=0;
    Pool un(G.w);
    for(int j=0;j<m;j++)un.add(j);un.ready();
    for(int i=0;i<n;i++){
        int pos=0,j=G.find(i,un,pos);ma[i]=j;
        if(j>=0){un.erase(j);mb[j]=i;++size;}
    }
    for(;;){
        std::fill(ca,ca+n,1);std::fill(cb,cb+m,0);
        std::vector<int> roots;
        for(int i=0;i<n;i++)if(ma[i]<0){roots.push_back(i);ca[i]=0;}
        if(roots.empty())break;
        Pool unseen(G.w),free(G.w);
        for(int j=0;j<m;j++)(mb[j]<0?free:unseen).add(j);
        unseen.ready();free.ready();
        std::vector<Pool> layers;
        std::vector<int> cur=roots;
        bool found=false;
        while(!cur.empty()){
            for(int i:cur){int k=0;if(G.find(i,free,k)>=0){found=true;break;}}
            if(found)break;
            std::vector<int> next;
            layers.emplace_back(G.w);
            for(int i:cur){
                int pos=0,j;
                while((j=G.find(i,unseen,pos))>=0){
                    unseen.erase(j);cb[j]=1;
                    int v=mb[j];assert(v>=0 && ca[v]);ca[v]=0;
                    next.push_back(v);layers.back().add(j);
                }
            }
            layers.back().ready();cur.swap(next);
        }
        if(!found)break;
        ++*ph;
        auto dfs=[&](auto&& self,int i,size_t d)->bool{
            Pool &p=d==layers.size()?free:layers[d];
            int pos=0,j;
            while((j=G.find(i,p,pos))>=0){
                p.erase(j);
                if(d==layers.size() || self(self,mb[j],d+1)){
                    ma[i]=j;mb[j]=i;return true;
                }
            }
            return false;
        };
        int aug=0;for(int i:roots)aug+=dfs(dfs,i,0);
        assert(aug);size+=aug;
    }
    Pool cert(G.w);
    int cover=0;
    for(int j=0;j<m;j++){cover+=cb[j];if(!cb[j])cert.add(j);}
    cert.ready();
    for(int i=0;i<n;i++){cover+=ca[i];if(!ca[i]){int k=0;assert(G.find(i,cert,k)<0);}}
    assert(size==cover);return size;
}
''')
subprocess.run(["c++","-O3","-std=c++17","-fPIC","-shared",str(p/"hk.cpp"),"-o",str(p/"hk.so")],check=True)
lib=ct.CDLL(str(p/"hk.so"))
def ar(t): return np.ctypeslib.ndpointer(t,ndim=1,flags="C_CONTIGUOUS")
sig=[ct.c_int]*2+[ar(np.uint64)]*4
lib.solve.argtypes=sig+[ar(np.int32),ar(np.uint8),ar(np.uint8),ct.POINTER(ct.c_int)]
lib.solve.restype=ct.c_int
lib.survives.argtypes=sig+[ar(np.uint8)]
lib.survives.restype=None

n=15; mask=(1<<45)-1; wrap=sum(1<<(15*k+14) for k in range(6))
def bit(i,j):
    i,j=sorted((i%n,j%n));d=j-i
    if d>7: i,d=j,15-d
    return 0 if d<2 else 1<<((d-2)*15+i)
def rot(x): return ((x&~wrap)<<1)|((x&wrap)>>14)
@cache
def tri(i,j):
    if j-i<=1: return (0,)
    return tuple(x|y|b for k in range(i+1,j) for b in (bit(i,k)|bit(k,j),)
                 for x in tri(i,k) for y in tri(k,j))
ts=tri(0,14);tri.cache_clear()
ea,eb=bit(14,1),bit(0,2)
aa=[x for x in ts if x&ea];bb=[rot(x) for x in aa];oo=[x for x in ts if not x&(ea|eb)]
assert len(ts)==742900 and len(aa)==208012 and set(bb)=={x for x in ts if x&eb}
assert all(not(a&b) for a,b in zip(aa,bb))
del ts
def split(v):
    return (np.fromiter((x&mask for x in v),np.uint64,len(v)),
            np.fromiter((x>>45 for x in v),np.uint64,len(v)))
a,h=split(aa);b,g=split(bb);o,t=split(oo);u,v=a|b,h|g
def allow(x,y,c):return ((x&np.uint64(c&mask))|(y&np.uint64(c>>45)))==0
def faces(x,y,cyclic):
    F={(i,1):np.ones(len(x),np.uint32) for i in (range(15) if cyclic else range(1,14))}
    for d in range(2,14):
        for i in (range(15) if cyclic else range(1,15-d)):
            s=np.zeros(len(x),np.uint32)
            for k in range(1,d):s+=F[i,k]*F[(i+k)%15,d-k]
            c=bit(i,i+d);F[i,d]=s*allow(x,y,c if cyclic else c|rot(c))
    return F
cases=[(d,s) for d in (3,4,5,6,7,2) for s in range(15) if s<=(1-s-d)%15
       and not(d==2 and s in (0,14))]
L=np.empty(len(oo),np.int32)
R=np.empty((len(cases),len(aa)),np.int32)
for i in range(0,len(L),8192):
    k=slice(i,i+8192);L[k]=faces(o[k],t[k],False)[1,13]
for i in range(0,len(aa),8192):
    k=slice(i,i+8192);F=faces(u[k],v[k],True)
    for j,(d,s) in enumerate(cases):R[j,k]=F[s,d]*F[(s+d)%15,15-d]
del F

def maximum(x,y,b,g):
    ca=np.empty(len(x),np.uint8);cb=np.empty(len(b),np.uint8)
    ma=np.empty(len(x),np.int32);ph=ct.c_int()
    nu=lib.solve(len(x),len(b),x,y,b,g,ma,ca,cb,ct.byref(ph))
    ok=ma>=0;j=ma[ok]
    assert len(np.unique(j))==len(j)==nu==int(ca.sum()+cb.sum())
    assert not np.any((x[ok]&b[j])|(y[ok]&g[j]))
    return nu,ca,cb,ph.value
def survivors(x,y,z,c):
    keep=~allow(x,y,c)
    non=np.flatnonzero(~keep)
    k=np.empty(len(non),np.uint8)
    lib.survives(len(non),len(z),x[non],y[non],o[z],t[z],k)
    keep[non]=k
    return np.flatnonzero(keep)

print("Z = all left vertices alternating-reachable from free left vertices of a MAXIMUM rotation-bin matching.")
print("(s,d) |Q| binMatching |Z| |N(Z)| |A_Z| |B_Z| completionMatching optimum phases1/2 elapsed",flush=True)
for j,(d,s) in enumerate(cases):
    c=bit(s,s+d);q=np.flatnonzero(~allow(o,t,c))
    if not len(q):
        print((s,d),"Q empty: 208012",flush=True);continue
    ix=q[L[q]>0];ix=ix[np.argsort(L[ix],kind="stable")]
    r=np.flatnonzero(R[j]>0);r=r[np.argsort(R[j,r],kind="stable")]
    assert int(L[q].sum())==int(R[j].sum())
    m,ca,cb,ph=maximum(o[ix],t[ix],u[r],v[r])
    z=np.concatenate((q[L[q]==0],ix[ca==0]))
    nz=int(cb.sum())
    assert len(z)-nz==len(q)-m>0
    ia=survivors(a,h,z,c);ib=survivors(b,g,z,c)
    nu,da,db,p2=maximum(a[ia],h[ia],b[ib],g[ib])
    total=len(z)+len(ia)+len(ib)-nu
    print((s,d),len(q),m,len(z),nz,len(ia),len(ib),nu,total,(ph,p2),round(time.monotonic()-start,1),flush=True)
    if total>len(aa):
        ja,jb=ia[da==0],ib[db==0]
        for x,y,ix0,w,w2,ix1 in ((a,h,ja,o,t,z),(b,g,jb,o,t,z),(a,h,ja,b,g,jb)):
            ok=np.empty(len(ix0),np.uint8)
            lib.survives(len(ix0),len(ix1),x[ix0],y[ix0],w[ix1],w2[ix1],ok)
            assert ok.all()
        fam=[oo[i] for i in z]+[aa[i] for i in ja]+[bb[i] for i in jb]
        assert len(set(fam))==len(fam)==total and all(x.bit_count()==12 for x in fam)
        print("COUNTEREXAMPLE selection vectors on oo,aa,bb:",flush=True)
        for pool,ids in ((oo,z),(aa,ja),(bb,jb)):
            w=np.zeros(len(pool),np.uint8);w[ids]=1
            print(base64.b85encode(zlib.compress(np.packbits(w,bitorder="little").tobytes())).decode(),flush=True)
        break
    if time.monotonic()-start>235:
        print("Checkpoint",flush=True);break
```
