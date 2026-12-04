```python
import ctypes as C
import math
import os
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from pathlib import Path
import numpy as np

# Runs do not share files. Partition by residue, not by tree profile:
# each slice compares trees from *all* source indices against one another.
SLICE = 0
NSLICES = 8
N, P, BLOCK = 5469566585, 2**61-1, 1 << 23
base, width = SLICE * (2**61 // NSLICES), 2**61 // NSLICES
t0 = time.monotonic()
mom = [0] + [pow(1-3**j, -1, P) for j in range(1, 30)]

def mul(a, b):
    v = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i+j] += x*y
    return tuple(x % P for x in v)

lo = [0]*16
lead, forest, code, polys, hs = [], [], [], [], []
def store(k, b, f, a):
    s = sum(x*y for x,y in zip(a,mom[1:])) % P
    lead.append(b)
    forest.append(f)
    code.append((1 << (2*k-1)) | (f << 1))
    polys.append(a)
    hs.append((s,) + tuple(-x % P for x in a))

for k in range(1,15):
    lo[k] = len(code)
    if k == 1:
        store(1,-1,0,(1,))
    for j in range(1,k):
        for v in range(lo[k-j],lo[k-j+1]):
            for b in range(max(lo[j],lead[v]),lo[j+1]):
                store(k,b,(forest[v] << (2*j)) | code[b],mul(polys[v],hs[b]))
lo[15] = len(code)
assert np.diff(lo[1:]).tolist() == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
assert len(set(code)) == len(code)
hh = np.zeros((len(code),15),dtype=np.uint64)
for i,h in enumerate(hs):
    hh[i,:len(h)] = h
del hs, polys, lead, forest
ll = np.array(lo,dtype=np.uint32)
cc = np.array(code,dtype=np.uint64)
mm = np.array(mom,dtype=np.uint64)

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
        cs.push_back(c); return;
    }
    for(int s=1;s<=std::min(rem,k);s++){
        if(s!=rem && 2*s>rem)continue;
        for(I b=std::max(lower,lo[s]);b<lo[s+1];b++){
            U v[29];
            for(int j=0;j<=deg+s;j++){
                D acc=0;
                for(int i=std::max(0,j-s);i<=std::min(deg,j);i++)
                    acc+=D(a[i])*H[b].h[j-i];
                v[j]=red(acc);
            }
            make(k,rem-s,b,deg+s,v,(bits<<(2*s))|codes[b]);
        }
    }
}
extern "C" U init(const I* l,const U* c,const Row* h,const U* m,U* census){
    lo=l;codes=c;H=h;mom=m;cs.reserve(3200000);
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
template<int K,bool IDS>
U emit(const Row& w,I b,I end,U idx,U low,U width,U* out){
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
'''

def parse(bits):
    it = iter(bin(bits)[2:])
    assert next(it) == "1"
    def body():
        kids = []
        while next(it) == "1":
            kids.append(body())
        return tuple(kids)
    t = body()
    assert next(it,None) is None
    return t

def evaluate(tree,q):
    weights = [pow(1-q**j,-1,P) for j in range(1,30)]
    def node(t):
        a = (1,)
        for u in t:
            h = node(u)
            a = mul(a,h)
        return (sum(x*y for x,y in zip(a,weights)) % P,) + tuple(-x % P for x in a)
    return node(tree)[0]

def coefficients(tree):
    # Kronecker packing: every digit counts a subset of assignments of
    # at most 29 nonnegative colors of sum <=406; carries are impossible.
    W = 406
    shift = math.comb(W+29,29).bit_length()+1
    mask = (1 << (shift*(W+1))) - 1
    from functools import lru_cache
    @lru_cache(None)
    def node(t):
        a = [1]*(W+1)
        for u in t:
            s,v = node(u)
            a = [(x*(s-y)) & mask for x,y in zip(a,v)]
        a = [(x << (shift*i)) & mask for i,x in enumerate(a)]
        return sum(a) & mask, a
    z = node(tree)[0]
    digit = (1 << shift)-1
    return [(z >> (shift*j)) & digit for j in range(W+1)]

with tempfile.TemporaryDirectory(prefix="ps29-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(w/"s.cpp"),"-o",str(w/"s.so")],check=True)
    lib = C.CDLL(str(w/"s.so"))
    ptr, u = C.c_void_p, C.c_uint64
    lib.init.argtypes, lib.init.restype = [ptr]*5,u
    lib.encoding.argtypes, lib.encoding.restype = [u],u
    lib.scan.argtypes, lib.scan.restype = [u,u,u,u,C.c_int,ptr],u
    census = np.zeros(14,dtype=np.uint64)
    nc = lib.init(*(x.ctypes.data for x in (ll,cc,hh,mm,census)))
    assert census.tolist() == [1,14,300,6722,130812,1452935,9809476,41464285,
                              119458625,302637885,537014838,830821035,1274970432,2351799225]
    assert sum(map(int,census)) == N
    for a in [0,N-1,*np.random.default_rng(29).integers(0,N,size=40).tolist()]:
        buf = np.empty(1,dtype=np.uint64)
        assert lib.scan(a,a+1,0,2**61,0,buf.ctypes.data)==1
        assert int(buf[0])==evaluate(parse(lib.encoding(a)),3)
    print("prepared",nc,"contexts, census",N,"checked 42 encodings; seconds",
          round(time.monotonic()-t0,2),flush=True)

    def scan(a,z,low,span,ids=0):
        out = np.empty(z-a,dtype=np.uint64)
        n = lib.scan(a,z,low,span,ids,out.ctypes.data)
        assert n <= z-a
        return out[:n].copy()

    def runblock(a):
        z = min(N,a+BLOCK)
        y = scan(a,z,base,width)
        y.sort()
        return a,z,y

    cuts = np.array([base+j*(width//64) for j in range(65)],dtype=np.uint64)
    runs = []
    memory = 0
    memcap = 768 << 20
    assert shutil.disk_usage(w).free > N*8//NSLICES + (4<<30)
    done = 0
    with (w/"runs.bin").open("w+b",buffering=0) as disk, ThreadPoolExecutor(max_workers=2) as pool:
        for first in range(0,N,2*BLOCK):
            for a,z,y in pool.map(runblock,range(first,min(first+2*BLOCK,N),BLOCK)):
                off = np.searchsorted(y,cuts)
                assert off[0]==0 and off[-1]==len(y)
                if memory+y.nbytes <= memcap:
                    backing = y
                    memory += y.nbytes
                else:
                    backing = disk.tell()
                    y.tofile(disk)
                runs.append((a,z,backing,off))
                done = z
            if len(runs)%64==0 or done==N:
                print("index_end",done,"elapsed",round(time.monotonic()-t0,1),flush=True)
            if time.monotonic()-t0 > 222 and done<N:
                break

        def readpart(run,j,dst):
            a,z,backing,off = run
            i,e = map(int,off[j:j+2])
            if isinstance(backing,int):
                disk.seek(backing+8*i)
                view = memoryview(dst).cast("B")
                while len(view):
                    n = disk.readinto(view)
                    if not n:
                        raise EOFError("short residue run")
                    view = view[n:]
            else:
                dst[:] = backing[i:e]

        trees_in_slice = 0
        extra = 0
        tied_pairs = 0
        survivors = 0
        import hashlib
        digest = hashlib.sha256()
        for j in range(64):
            sizes = [int(off[j+1]-off[j]) for _,_,_,off in runs]
            v = np.empty(sum(sizes),dtype=np.uint64)
            pos = 0
            for run,m in zip(runs,sizes):
                readpart(run,j,v[pos:pos+m])
                pos += m
            assert pos==len(v)
            trees_in_slice += len(v)
            v.sort()
            digest.update(memoryview(v.astype("<u8",copy=False)))
            dups = v[1:][v[1:]==v[:-1]]
            extra += len(dups)
            for value in np.unique(dups):
                r = int(value)
                hits = []
                for run,m in zip(runs,sizes):
                    frag = np.empty(m,dtype=np.uint64)
                    readpart(run,j,frag)
                    i = int(np.searchsorted(frag,value))
                    if i<m and frag[i]==value:
                        a,z = run[:2]
                        hits.extend(map(int,scan(a,z,r,1,1)))
                assert len(set(hits)) == len(hits) == 1+np.count_nonzero(dups==value)
                records = []
                for idx in hits:
                    bits = int(lib.encoding(idx))
                    t = parse(bits)
                    assert evaluate(t,3)==r
                    records.append((idx,format(bits,"058b"),evaluate(t,2)))
                assert len(set(b for _,b,_ in records))==len(records)
                print("q3_tie",r,"(index, centroid encoding, q2)",records,flush=True)
                for (_,b,s),(_,c,t) in combinations(records,2):
                    tied_pairs += 1
                    if s==t:
                        a1,a2 = coefficients(parse(int(b,2))),coefficients(parse(int(c,2)))
                        diff = next((i for i in range(407) if a1[i]!=a2[i]),None)
                        if diff is None:
                            survivors += 1
                            print("EXACT EQUALITY",b,c,"coefficients",a1,flush=True)
                        else:
                            print("exact separation",b,c,diff,a1[diff],a2[diff],flush=True)

        print("slice",SLICE,"of",NSLICES,"residue interval",[base,base+width],
              "(right excluded); source indices [0,",done,"); trees in slice",trees_in_slice,
              "distinct",trees_in_slice-extra,"tied pairs",tied_pairs,
              "exact survivors",survivors,"sorted_le64_sha256",digest.hexdigest(),
              "elapsed",round(time.monotonic()-t0,1),flush=True)
```
