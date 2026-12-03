```python
import ctypes as ct
import subprocess
import tempfile
import time
from functools import cache
from pathlib import Path
import numpy as np

start = time.monotonic()
tmp = tempfile.TemporaryDirectory()
p = Path(tmp.name)
(p/"m.cpp").write_text(r'''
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
    Pool(int w): w(w),v(w),jump(w+1){}
    void reset(){std::fill(v.begin(),v.end(),0);}
    void add(int j){v[j>>6]|=U(1)<<(j&63);}
    void ready(){
        jump[w]=w;
        for(int i=w-1;i>=0;i--)jump[i]=v[i]?i:jump[i+1];
    }
    int next(int i){
        int j=i;
        while(j!=jump[j])j=jump[j];
        while(i!=j){int k=jump[i];jump[i]=j;i=k;}
        return j;
    }
    void erase(int j){
        int i=j>>6;
        v[i]&=~(U(1)<<(j&63));
        if(!v[i])jump[i]=next(i+1);
    }
};
extern "C" int match(int n,int m,const U*al,const U*ah,const U*bl,const U*bh,
                     const int*seed,int*ma,unsigned char*ca,unsigned char*cb,int*ph){
    const int w=(m+63)/64;
    std::vector<int> mb(m,-1), freepos(n),usedpos(n),xs,ys;
    std::vector<std::array<const U*,6>> row(n);
    std::vector<std::vector<U>> table(6);
    for(int g=0;g<6;g++){
        const U* x=g<3?al:ah;
        const U* y=g<3?bl:bh;
        const int shift=(g%3)*15;
        std::vector<int> id(32768,-1),vals;
        for(int i=0;i<n;i++){
            int z=(x[i]>>shift)&32767;
            if(id[z]<0){id[z]=vals.size();vals.push_back(z);}
        }
        std::vector<U> single(15*w);
        for(int j=0;j<m;j++){
            int z=(y[j]>>shift)&32767;
            while(z){int h=__builtin_ctz(z);z&=z-1;single[h*w+(j>>6)]|=U(1)<<(j&63);}
        }
        auto &v=table[g];
        v.assign(vals.size()*size_t(w),~U(0));
        for(size_t k=0;k<vals.size();k++){
            int z=vals[k];
            while(z){
                int h=__builtin_ctz(z);z&=z-1;
                for(int l=0;l<w;l++)v[k*w+l]&=~single[h*w+l];
            }
        }
        for(int i=0;i<n;i++)row[i][g]=v.data()+size_t(id[(x[i]>>shift)&32767])*w;
    }
    auto find=[&](int i,Pool& p,int& pos){
        auto &r=row[i];
        for(int h=p.next(pos);h<w;h=p.next(h+1)){
            U z=p.v[h]&r[0][h]&r[1][h]&r[2][h]&r[3][h]&r[4][h]&r[5][h];
            if(z){pos=h;return 64*h+__builtin_ctzll(z);}
        }
        pos=w;return -1;
    };
    int size=0;
    for(int i=0;i<n;i++){
        int j=ma[i]=seed[i];
        if(j>=0){
            assert(j<m && mb[j]<0 && !((al[i]&bl[j])|(ah[i]&bh[j])));
            mb[j]=i;++size;
        }
    }
    Pool f(w),u(w);
    *ph=0;
    for(;;){
        if(size==n || size==m){
            std::fill(ca,ca+n,(unsigned char)(size==n));
            std::fill(cb,cb+m,(unsigned char)(size!=n));
            break;
        }
        ++*ph;
        f.reset();u.reset();
        for(int j=0;j<m;j++)(mb[j]<0?f:u).add(j);
        f.ready();u.ready();
        std::fill(ca,ca+n,1);std::fill(cb,cb+m,0);
        std::fill(freepos.begin(),freepos.end(),0);
        std::fill(usedpos.begin(),usedpos.end(),0);
        int aug=0;
        for(int root=0;root<n;root++)if(ma[root]<0){
            xs.clear();ys.clear();xs.push_back(root);ca[root]=0;
            while(!xs.empty()){
                int i=xs.back();
                int j=find(i,f,freepos[i]);
                if(j>=0){
                    f.erase(j);ys.push_back(j);assert(xs.size()==ys.size());
                    for(size_t h=0;h<xs.size();h++){ma[xs[h]]=ys[h];mb[ys[h]]=xs[h];}
                    ++aug;break;
                }
                j=find(i,u,usedpos[i]);
                if(j<0){xs.pop_back();if(!ys.empty())ys.pop_back();}
                else{
                    u.erase(j);cb[j]=1;
                    int v=mb[j];assert(v>=0 && ca[v]);ca[v]=0;
                    xs.push_back(v);ys.push_back(j);
                }
            }
        }
        size+=aug;
        if(!aug)break;
    }
    f.reset();
    int cover=0;
    for(int j=0;j<m;j++){cover+=cb[j];if(!cb[j])f.add(j);}
    f.ready();
    for(int i=0;i<n;i++){cover+=ca[i];if(!ca[i]){int k=0;assert(find(i,f,k)<0);}}
    assert(cover==size);
    return size;
}
''')
subprocess.run(["c++","-O3","-std=c++17","-shared","-fPIC",str(p/"m.cpp"),
                "-o",str(p/"m.so")],check=True)
match=ct.CDLL(str(p/"m.so")).match
ar=lambda typ: np.ctypeslib.ndpointer(typ,ndim=1,flags="C_CONTIGUOUS")
match.argtypes=[ct.c_int]*2+[ar(np.uint64)]*4+[ar(np.int32)]*2+[ar(np.uint8)]*2+[ct.POINTER(ct.c_int)]
match.restype=ct.c_int

n=15
mask=(1<<45)-1
wrap=sum(1<<(15*k+14) for k in range(6))
def bit(i,j):
    i,j=sorted((i%n,j%n)); d=j-i
    if d>7: i,d=j,15-d
    return 0 if d<2 else 1<<((d-2)*15+i)
def rot(x):
    return ((x&~wrap)<<1)|((x&wrap)>>14)
@cache
def tri(i,j):
    if j-i<=1: return (0,)
    return tuple(x|y|b for k in range(i+1,j) for b in (bit(i,k)|bit(k,j),)
                 for x in tri(i,k) for y in tri(k,j))
ts=tri(0,14)
tri.cache_clear()
ea,eb=bit(14,1),bit(0,2)
aa=[x for x in ts if x&ea];bb=[rot(x) for x in aa]
oo=[x for x in ts if not x&(ea|eb)]
assert len(ts)==742900 and len(aa)==208012 and set(bb)=={x for x in ts if x&eb}
assert all(not(a&b) for a,b in zip(aa,bb))
del ts
def split(v):
    return (np.fromiter((x&mask for x in v),np.uint64,len(v)),
            np.fromiter((x>>45 for x in v),np.uint64,len(v)))
a,h=split(aa); b,g=split(bb); o,t=split(oo)
def allow(x,y,c):
    return ((x&np.uint64(c&mask))|(y&np.uint64(c>>45)))==0
def faces(x,y,cyclic):
    F={(i,1):np.ones(len(x),np.uint32) for i in (range(15) if cyclic else range(1,14))}
    for d in range(2,14):
        for i in (range(15) if cyclic else range(1,15-d)):
            v=np.zeros(len(x),np.uint32)
            for k in range(1,d): v+=F[i,k]*F[(i+k)%15,d-k]
            c=bit(i,i+d)
            F[i,d]=v*allow(x,y,c if cyclic else c|rot(c))
    return F
L=np.empty(len(oo),np.int32)
for i in range(0,len(L),8192):
    sl=slice(i,i+8192)
    L[sl]=faces(o[sl],t[sl],False)[1,13]
cases=[(d,s) for d in range(2,8) for s in range(15) if s<=(1-s-d)%15
       and not(d==2 and s in (0,14))]
ears=[s for d,s in cases if d==2]
hallN={s:0 for s in ears}
surv=[{s:[] for s in ears} for j in range(2)]
for kind,(x,y) in enumerate(((a|b,h|g),(a|np.uint64(ea|eb),h),(b|np.uint64(ea|eb),g))):
    for i in range(0,len(x),8192):
        sl=slice(i,i+8192)
        F=faces(x[sl],y[sl],True)
        for s in ears:
            degree=F[s,2]*F[(s+2)%15,13]
            if kind==0: hallN[s]+=int(np.count_nonzero(degree))
            else: surv[kind-1][s].append(np.flatnonzero(degree==0)+i)
del F
def encode(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def decode(z):
    m=len(aa)
    return np.flatnonzero(np.unpackbits(np.frombuffer(z.to_bytes((m+7)//8,"little"),np.uint8),
                                       bitorder="little",count=m))
ta=[encode(~allow(a,h,1<<j)) for j in range(90)]
tb=[encode(~allow(b,g,1<<j)) for j in range(90)]
def survivors(iz):
    A=B=(1<<len(aa))-1
    for i in iz:
        z=oo[i]; x=y=0
        while z:
            w=z&-z;j=w.bit_length()-1;z^=w
            x|=ta[j];y|=tb[j]
        A&=x;B&=y
    return decode(A),decode(B)
print("Ear: Z=Q. Non-ear: increasing (degree, enumeration index) prefix with sum(degrees)<|Z|.")
print("(s,d), |Z|, Hall neighborhood upper bound, |A_Z|, |B_Z|, matching, exact best, phases, seconds",flush=True)
for d,s in cases:
    c=bit(s,s+d)
    q=np.flatnonzero(~allow(o,t,c))
    if not len(q):
        print((s,d),"Q empty: exact maximum",len(aa),flush=True)
        continue
    if d==2:
        iz=q; ub=hallN[s]
        ia,ib=[np.concatenate(v[s]) for v in surv]
    else:
        ids=q[np.argsort(L[q],kind="stable")]
        dif=np.cumsum(L[ids].astype(np.int64)-1)
        k=int(np.flatnonzero(dif<0)[-1])+1
        iz=ids[:k];ub=int(L[iz].sum())
        ia,ib=survivors(iz)
    assert ub<len(iz)
    # Seed with the original rotation edges where both endpoints survive.
    rev=np.full(len(bb),-1,np.int32);rev[ib]=np.arange(len(ib),dtype=np.int32)
    seed=rev[ia]
    ma=np.empty(len(ia),np.int32); ca=np.empty(len(ia),np.uint8);cb=np.empty(len(ib),np.uint8)
    ph=ct.c_int()
    nu=match(len(ia),len(ib),a[ia],h[ia],b[ib],g[ib],seed,ma,ca,cb,ct.byref(ph))
    ok=ma>=0;j=ib[ma[ok]];i=ia[ok]
    assert len(np.unique(j))==len(j)==nu==int(ca.sum()+cb.sum())
    assert not np.any((a[i]&b[j])|(h[i]&g[j]))
    total=len(iz)+len(ia)+len(ib)-nu
    print((s,d),len(iz),ub,len(ia),len(ib),nu,total,ph.value,round(time.monotonic()-start,1),flush=True)
    if total>len(aa):
        import base64,zlib
        ix,iy=ia[ca==0],ib[cb==0]
        ja,jb=survivors(iz)
        assert np.isin(ix,ja).all() and np.isin(iy,jb).all()
        # The checked vertex cover excludes every cross edge; within each part the star chord is common.
        fam=[oo[i] for i in iz]+[aa[i] for i in ix]+[bb[j] for j in iy]
        assert len(set(fam))==len(fam)==total and all(z.bit_count()==12 for z in fam)
        # Rebuild masks from the packed selection vectors on oo,aa,bb in generator order.
        for pool,ix in ((oo,iz),(aa,ia[ca==0]),(bb,ib[cb==0])):
            sel=np.zeros(len(pool),np.uint8);sel[ix]=1
            print(base64.b85encode(zlib.compress(np.packbits(sel,bitorder="little").tobytes())).decode())
        break
    if time.monotonic()-start>235:
        print("Checkpoint",flush=True)
        break
```

