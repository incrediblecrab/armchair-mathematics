```python
import ctypes as C
import hashlib
import math
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from itertools import combinations
from pathlib import Path
import numpy as np

P, N, B = 2**61-1, 5469566585, 1 << 23
started = time.monotonic()
elapsed = lambda: time.monotonic() - started
assert sys.byteorder == "little"
mom = [0] + [pow(1-3**j, -1, P) for j in range(1, 30)]

def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return tuple(x % P for x in c)

lo = [0]*16
lead, forest, codes, A, H = [], [], [], [], []
def store(k, b, f, a):
    s = sum(x*y for x,y in zip(a,mom[1:])) % P
    lead.append(b)
    forest.append(f)
    codes.append((1 << (2*k-1)) | (f << 1))
    A.append(a)
    H.append((s,) + tuple(-x % P for x in a))

for k in range(1,15):
    lo[k] = len(codes)
    if k == 1:
        store(1,-1,0,(1,))
    for j in range(1,k):
        for v in range(lo[k-j],lo[k-j+1]):
            for b in range(max(lo[j],lead[v]),lo[j+1]):
                store(k,b,(forest[v] << (2*j)) | codes[b],mul(A[v],H[b]))
lo[15] = len(codes)
assert np.diff(lo[1:]).tolist() == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
assert len(codes)==len(set(codes))
hh = np.zeros((len(H),15),dtype=np.uint64)
for i,h in enumerate(H):
    hh[i,:len(h)] = h
ll, cc, mm = np.array(lo,np.uint32), np.array(codes,np.uint64), np.array(mom,np.uint64)
del A,H,lead,forest,codes

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <vector>
using U=uint64_t; using I=uint32_t; using D=__uint128_t;
constexpr U P=(U(1)<<61)-1;
struct Row {U h[15];};
struct Ctx {U end,forest; I first,k; Row w;};
const I* lo; const U *codes,*mom; const Row* H;
std::vector<Ctx> cs;
U total=0;
inline U red(D x){
    U r=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    r=(r&P)+(r>>61);
    return r>=P?r-P:r;
}
void make(int k,int rem,I lower,int deg,const U* a,U bits){
    if(!rem){
        I first=std::max(lo[k],lower);
        if(first>=lo[k+1])std::abort();
        total+=lo[k+1]-first;
        Ctx c{total,bits,first,I(k),{}};
        for(int j=0;j<=k;j++){
            D acc=0;
            for(int i=0;i<=deg;i++)acc+=D(a[i])*mom[i+j+1];
            c.w.h[j]=red(acc);
        }
        cs.push_back(c);return;
    }
    for(int s=1;s<=std::min(rem,k);s++){
        if(s!=rem && 2*s>rem)continue;
        for(I b=std::max(lower,lo[s]);b<lo[s+1];b++){
            U v[29];
            for(int t=0;t<=deg+s;t++){
                D acc=0;
                for(int i=std::max(0,t-s);i<=std::min(deg,t);i++)
                    acc+=D(a[i])*H[b].h[t-i];
                v[t]=red(acc);
            }
            make(k,rem-s,b,deg+s,v,(bits<<(2*s))|codes[b]);
        }
    }
}
extern "C" U init(const I* l,const U* c,const Row* h,const U* m,U* census){
    lo=l;codes=c;H=h;mom=m;cs.reserve(2873502);
    U one=1;
    for(int k=1;k<=14;k++){
        U prev=total;make(k,28-k,0,0,&one,0);census[k-1]=total-prev;
    }
    return cs.size();
}
size_t locate(U idx){
    return std::upper_bound(cs.begin(),cs.end(),idx,
        [](U i,const Ctx& c){return i<c.end;})-cs.begin();
}
extern "C" U encoding(U idx){
    size_t i=locate(idx);const auto& c=cs[i];
    I b=c.first+I(idx-(i?cs[i-1].end:0));
    return (U(1)<<57)|((((c.forest<<(2*c.k))|codes[b])<<1));
}
template<int K,bool IDS> U emit(const Row& w,I b,I end,U idx,U low,U width,U* out){
    U n=0;
    for(;b<end;b++,idx++){
        D t=0;
        #pragma GCC unroll 16
        for(int j=0;j<=K;j++)t+=D(w.h[j])*H[b].h[j];
        U r=red(t);
        out[n]=IDS?idx:r;
        n+=U(r-low<width);
    }
    return n;
}
using Fn=U(*)(const Row&,I,I,U,U,U,U*);
#define FUNS(M) {nullptr,emit<1,M>,emit<2,M>,emit<3,M>,emit<4,M>,emit<5,M>,emit<6,M>,emit<7,M>,emit<8,M>,emit<9,M>,emit<10,M>,emit<11,M>,emit<12,M>,emit<13,M>,emit<14,M>}
const Fn ordinary[]=FUNS(false), indices[]=FUNS(true);
extern "C" U scan(U a,U z,U low,U width,int ids,U* out){
    size_t i=locate(a); U n=0; const Fn* fun=ids?indices:ordinary;
    while(a<z){
        const auto& c=cs[i];
        I b=c.first+I(a-(i?cs[i-1].end:0));
        I len=I(std::min(z,c.end)-a);
        n+=fun[c.k](c.w,b,b+len,a,low,width,out+n);
        a+=len;i++;
    }
    return n;
}
// Bucket labels are the high nine bits of a 61-bit residue.
extern "C" void scatter(const U* x,U n,I first,I count,U* y,U* off){
    U next[512];
    std::fill(off,off+count+1,0);
    for(U i=0;i<n;i++)++off[1+I(x[i]>>52)-first];
    for(I i=0;i<count;i++){off[i+1]+=off[i];next[i]=off[i];}
    for(U i=0;i<n;i++)y[next[I(x[i]>>52)-first]++]=x[i];
}
'''

def parse(bits):
    it = iter(format(bits,"b"))
    assert next(it) == "1"
    def body():
        kids = []
        while next(it) == "1":
            kids.append(body())
        return tuple(kids)
    t = body()
    assert next(it,None) is None
    return t

def size(t):
    return 1+sum(map(size,t))

def evaluate(t,q):
    weights = [pow(1-q**j,-1,P) for j in range(1,30)]
    def node(t):
        a = (1,)
        for child in t:
            a = mul(a,node(child))
        return (sum(x*y for x,y in zip(a,weights)) % P,) + tuple(-x % P for x in a)
    return node(t)[0]

def coefficients(tree):
    W = 406
    shift = math.comb(W+29,29).bit_length()+1
    mask = (1 << (shift*(W+1))) - 1
    @cache
    def node(t):
        a = [1]*(W+1)
        for u in t:
            s,v = node(u)
            a = [(x*(s-y)) & mask for x,y in zip(a,v)]
        a = [(x << (shift*i)) & mask for i,x in enumerate(a)]
        return sum(a) & mask, a
    z = node(tree)[0]
    node.cache_clear()
    return [(z >> (shift*j)) & ((1 << shift)-1) for j in range(W+1)]

with tempfile.TemporaryDirectory(prefix="ps29-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(w/"s.cpp"),"-o",str(w/"s.so")],check=True)
    lib = C.CDLL(str(w/"s.so"))
    ptr,u,i32 = C.c_void_p,C.c_uint64,C.c_uint32
    lib.init.argtypes,lib.init.restype = [ptr]*5,u
    lib.encoding.argtypes,lib.encoding.restype = [u],u
    lib.scan.argtypes,lib.scan.restype = [u,u,u,u,C.c_int,ptr],u
    lib.scatter.argtypes,lib.scatter.restype = [ptr,u,i32,i32,ptr,ptr],None
    census = np.zeros(14,np.uint64)
    nc = lib.init(*(x.ctypes.data for x in (ll,cc,hh,mm,census)))
    assert nc==2873502 and census.tolist()==[1,14,300,6722,130812,1452935,9809476,
        41464285,119458625,302637885,537014838,830821035,1274970432,2351799225]
    assert sum(map(int,census))==N

    def scan(a,z,low,width,ids=False):
        out = np.empty(z-a,np.uint64)
        n = lib.scan(a,z,low,width,ids,out.ctypes.data)
        assert n<=z-a
        return out[:n]

    for idx in [0,B-1,B,N-1,*np.random.default_rng(202629).integers(0,N,size=32).tolist()]:
        t = parse(lib.encoding(idx))
        assert size(t)==29 and max(map(size,t))<=14
        assert scan(idx,idx+1,0,2**61).tolist()==[evaluate(t,3)]

    def runblock(a):
        z = min(a+B,N)
        x = scan(a,z,first_bucket<<52,bucket_count<<52)
        y = np.empty(len(x),np.uint64)
        off = np.empty(bucket_count+1,np.uint64)
        lib.scatter(x.ctypes.data,len(x),first_bucket,bucket_count,y.ctypes.data,off.ctypes.data)
        assert off[0]==0 and int(off[-1])==len(y)
        return a,z,off,y

    digest = hashlib.sha256()
    total = extra = pairs = cross = q2ties = equalities = 0
    free = shutil.disk_usage(w).free
    # At most three eighths on disk at once; leave at least half the
    # starting free space, and use only this run's anonymous scratch file.
    group_size = min(3,(free-max(free//2,8<<30))//(N+100_000_000))
    if group_size<1:
        raise RuntimeError("insufficient scratch headroom for one residue slice")
    print("prepared",nc,"contexts; scratch slices per group",group_size,
          "seconds",round(elapsed(),2),flush=True)
    durations = []
    for first_slice in range(0,8,group_size):
        stop_slice = min(8,first_slice+group_size)
        if durations and elapsed()+max(durations)*1.12>290:
            print("checkpoint: fully checked slices [0,",first_slice,"); next slice",first_slice,
                  "prefix trees",total,"prefix distinct",total-extra,
                  "prefix_sha256",digest.hexdigest(),flush=True)
            break
        phase_start = elapsed()
        first_bucket,bucket_count = first_slice*64,(stop_slice-first_slice)*64
        with tempfile.TemporaryFile(dir=w,buffering=0) as disk, ThreadPoolExecutor(max_workers=2) as pool:
            runs = []
            for start in range(0,N,2*B):
                for a,z,off,y in pool.map(runblock,range(start,min(start+2*B,N),B)):
                    assert a==(runs[-1][1] if runs else 0)
                    runs.append((a,z,disk.tell(),off))
                    y.tofile(disk)
                if len(runs)%64==0 and shutil.disk_usage(w).free < 6<<30:
                    raise RuntimeError("scratch headroom changed during sweep")
            assert runs[-1][1]==N
            print("all source indices scanned for slices",first_slice,stop_slice,
                  "retained",disk.tell()//8,"elapsed",round(elapsed(),1),flush=True)
            for j in range(bucket_count):
                if j%64==0:
                    old = total,extra,pairs,cross,q2ties,equalities
                offsets = [0]
                for _,_,_,off in runs:
                    offsets.append(offsets[-1]+int(off[j+1]-off[j]))
                v = np.empty(offsets[-1],np.uint64)
                for k,(_,_,pos,off) in enumerate(runs):
                    disk.seek(pos+8*int(off[j]))
                    dst = memoryview(v[offsets[k]:offsets[k+1]]).cast("B")
                    while len(dst):
                        n = disk.readinto(dst)
                        if not n:
                            raise EOFError("short residue bucket")
                        dst = dst[n:]
                sv = np.sort(v)
                if len(sv):
                    assert int(sv[0])>>52==int(sv[-1])>>52==first_bucket+j
                digest.update(memoryview(sv))
                dups = sv[1:][sv[1:]==sv[:-1]]
                total += len(v)
                extra += len(dups)
                for value,count in zip(*np.unique(dups,return_counts=True)):
                    r = int(value)
                    positions = np.flatnonzero(v==value)
                    assert len(positions)==int(count)+1
                    blocks = np.unique(np.searchsorted(offsets[1:],positions,side="right"))
                    hits = []
                    for k in blocks:
                        a,z = runs[int(k)][:2]
                        hits.extend(map(int,scan(a,z,r,1,True)))
                    assert len(hits)==len(set(hits))==len(positions)
                    rec = []
                    for idx in hits:
                        bits = lib.encoding(idx)
                        t = parse(bits)
                        prof = tuple(sorted(map(size,t)))
                        assert sum(prof)==28 and max(prof)<=14 and evaluate(t,3)==r
                        rec.append((idx,format(bits,"058b"),prof,evaluate(t,2)))
                    assert len({b for _,b,_,_ in rec})==len(rec)
                    print("q3",r,"(index,bits,profile,q2)",rec,flush=True)
                    for (_,b,prof1,s),(_,c,prof2,t) in combinations(rec,2):
                        pairs += 1
                        cross += int(prof1!=prof2)
                        if s==t:
                            q2ties += 1
                            x,y = coefficients(parse(int(b,2))),coefficients(parse(int(c,2)))
                            d = next((d for d in range(407) if x[d]!=y[d]),None)
                            if d is None:
                                equalities += 1
                                print("EXACT EQUALITY",b,c,"coefficients",x,flush=True)
                            else:
                                print("exact separation",b,c,"weight",d,"counts",x[d],y[d],flush=True)
                del v,sv
                if j%64==63:
                    sl = (first_bucket+j)//64
                    delta = tuple(a-b for a,b in zip((total,extra,pairs,cross,q2ties,equalities),old))
                    print("slice",sl,"(trees,extra,tied pairs,cross-profile pairs,q2 ties,exact equalities)",
                          delta,"global prefix SHA256",digest.hexdigest(),
                          "elapsed",round(elapsed(),1),flush=True)
                    if sl==0:
                        assert delta[:3]==(683665740,3,3)
                        assert digest.hexdigest()=="bd2202fd873e317b942e186c9d6e78eca266597d0f1773c6d34586996ff4a096"
        durations.append(elapsed()-phase_start)
    else:
        assert total==N
        print("GLOBAL trees",total,"distinct q3",total-extra,"q3 tied pairs",pairs,
              "of which cross-profile",cross,"q2 tied pairs",q2ties,"exact equal pairs",equalities,
              "all unordered pairs",math.comb(N,2),"sorted_le64_sha256",digest.hexdigest(),
              "elapsed",round(elapsed(),1),flush=True)
```
