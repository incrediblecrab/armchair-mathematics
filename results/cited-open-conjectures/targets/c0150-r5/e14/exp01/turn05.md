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
LOW = 6 << 58
started = time.monotonic()
assert sys.byteorder == "little"
mom = [0] + [pow(1-3**j, -1, P) for j in range(1,30)]

def mul(a,b):
    v = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            v[i+j] += x*y
    return tuple(x % P for x in v)

lo = [0]*16
lead, forest, codes, A, H = [], [], [], [], []
def store(k,b,f,a):
    s = sum(x*y for x,y in zip(a,mom[1:])) % P
    lead.append(b)
    forest.append(f)
    codes.append((1 << (2*k-1)) | (f << 1))
    A.append(a)
    H.append((s,) + tuple(-x % P for x in a))

for k in range(1,15):
    lo[k] = len(codes)
    if k==1:
        store(k,-1,0,(1,))
    for j in range(1,k):
        for v in range(lo[k-j],lo[k-j+1]):
            for b in range(max(lo[j],lead[v]),lo[j+1]):
                store(k,b,(forest[v] << (2*j)) | codes[b],mul(A[v],H[b]))
lo[15] = len(codes)
assert np.diff(lo[1:]).tolist()==[1,1,2,4,9,20,48,115,286,719,1842,4766,12486,32973]
assert len(codes)==len(set(codes))
hh = np.zeros((len(H),15),np.uint64)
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
'''

def parse(bits):
    it = iter(format(bits,"b"))
    assert next(it)=="1"
    def body():
        kids = []
        while next(it)=="1":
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

def coefficients(tree,W):
    # For weight <= W no color greater than W occurs. Pack integer
    # coefficients in digits wider than the count of all assignments
    # of total weight <= W, so multiplication is carry-free up to W.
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

prefix_trees = sum([683665740,683713823,683693382,683664472,683703235,683687581])
assert prefix_trees==4102128233
# Recover the seven previously found ties independently by source index.
prior = [
    (6616591489752640,333705917,3281167157),
    (84824027463650804,1522982477,1814216096),
    (147196362556767733,816306858,1414372491),
    (401622380125344478,574204464,1172324513),
    (478480507019765293,795643390,2259741977),
    (905670712553047220,539397038,2070676523),
    (1282812924105287282,642858686,2247378323),
]

with tempfile.TemporaryDirectory(prefix="ps29-",dir=".") as tmp:
    w = Path(tmp).resolve()
    (w/"s.cpp").write_text(src)
    subprocess.run(["c++","-std=c++17","-O3","-march=native","-shared","-fPIC",
                    str(w/"s.cpp"),"-o",str(w/"s.so")],check=True)
    lib = C.CDLL(str(w/"s.so"))
    ptr,u = C.c_void_p,C.c_uint64
    lib.init.argtypes,lib.init.restype = [ptr]*5,u
    lib.encoding.argtypes,lib.encoding.restype = [u],u
    lib.scan.argtypes,lib.scan.restype = [u,u,u,u,C.c_int,ptr],u
    census = np.zeros(14,np.uint64)
    assert lib.init(*(x.ctypes.data for x in (ll,cc,hh,mm,census)))==2873502
    assert census.tolist()==[1,14,300,6722,130812,1452935,9809476,41464285,
        119458625,302637885,537014838,830821035,1274970432,2351799225]
    assert sum(map(int,census))==N

    def scan(a,z,low,width,ids=False):
        out = np.empty(z-a,np.uint64)
        n = lib.scan(a,z,low,width,ids,out.ctypes.data)
        assert n<=z-a
        return out[:n]

    def record(idx,r):
        bits = lib.encoding(idx)
        tree = parse(bits)
        profile = tuple(sorted(map(size,tree)))
        assert sum(profile)==28 and max(profile)<=14 and evaluate(tree,3)==r
        return idx,format(bits,"058b"),profile,evaluate(tree,2),tree

    def verify_pair(r,h1,h2):
        i,b,f,s,t1 = h1
        j,c,g,t,t2 = h2
        assert i!=j and b!=c
        # A small exact integer witness is useful even for pairs
        # already separated modulo P. For any q=2 tie use all 407 weights.
        for W in ([406] if s==t else [16,32,64,128,256,406]):
            a1,a2 = coefficients(t1,W),coefficients(t2,W)
            d = next((k for k in range(W+1) if a1[k]!=a2[k]),None)
            if d is not None:
                print("q3",r,"indices",(i,j),"profiles",(f,g),"q2",(s,t),
                      "first unequal stable coefficient",(d,a1[d],a2[d]),flush=True)
                return int(f!=g),int(s==t),0
        assert s==t and W==406 and a1==a2
        print("EXACT EQUALITY",b,c,"coefficients 0..406",a1,flush=True)
        return int(f!=g),1,1

    results = []
    for r,i,j in prior:
        assert r<LOW
        for idx in (i,j):
            assert scan(idx,idx+1,0,1<<61).tolist()==[r]
        results.append(verify_pair(r,record(i,r),record(j,r)))
    assert results==[(1,0,0)]*7

    cuts = np.array([LOW+(j<<52) for j in range(129)],np.uint64)
    def runblock(a):
        z = min(N,a+B)
        v = scan(a,z,LOW,(1<<61)-LOW)
        v.sort()
        off = np.searchsorted(v,cuts)
        assert off[0]==0 and off[-1]==len(v)
        return a,z,off,v

    assert shutil.disk_usage(w).free > 2*(N-prefix_trees)*8 + (2<<30)
    suffix_hash = hashlib.sha256()
    suffix_trees = suffix_extra = 0
    with tempfile.TemporaryFile(dir=w,buffering=0) as disk, ThreadPoolExecutor(max_workers=2) as pool:
        runs = []
        for start in range(0,N,2*B):
            for a,z,off,v in pool.map(runblock,range(start,min(start+2*B,N),B)):
                assert a==(runs[-1][1] if runs else 0)
                runs.append((a,z,disk.tell(),off))
                v.tofile(disk)
        assert runs[-1][1]==N and disk.tell()==8*(N-prefix_trees)
        print("both remaining slices scanned over all source indices; retained",
              disk.tell()//8,"elapsed",round(time.monotonic()-started,1),flush=True)

        for j in range(128):
            if j%64==0:
                old = suffix_trees,suffix_extra,len(results)
                slice_hash = hashlib.sha256()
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
                        raise EOFError("short residue run")
                    dst = dst[n:]
            sv = np.sort(v)
            assert not len(sv) or int(cuts[j])<=int(sv[0])<=int(sv[-1])<int(cuts[j+1])
            suffix_hash.update(memoryview(sv))
            slice_hash.update(memoryview(sv))
            dups = sv[1:][sv[1:]==sv[:-1]]
            suffix_trees += len(v)
            suffix_extra += len(dups)
            for value,count in zip(*np.unique(dups,return_counts=True)):
                r = int(value)
                positions = np.flatnonzero(v==value)
                assert len(positions)==int(count)+1
                hits = []
                for k in np.unique(np.searchsorted(offsets[1:],positions,side="right")):
                    a,z = runs[int(k)][:2]
                    hits.extend(map(int,scan(a,z,r,1,True)))
                assert len(set(hits))==len(hits)==len(positions)
                records = [record(idx,r) for idx in hits]
                for h1,h2 in combinations(records,2):
                    results.append(verify_pair(r,h1,h2))
            if j%64==63:
                print("slice",6+j//64,"trees",suffix_trees-old[0],
                      "extra",suffix_extra-old[1],"tied pairs",len(results)-old[2],
                      "sorted_le64_sha256",slice_hash.hexdigest(),flush=True)
    assert prefix_trees+suffix_trees==N
    cross,q2ties,exact = map(sum,zip(*results))
    print("GLOBAL trees",N,"distinct q3",N-7-suffix_extra,"q3 tied pairs",len(results),
          "cross-profile ties",cross,"q2 tied pairs",q2ties,"exact equal pairs",exact,
          "all unordered pairs",math.comb(N,2),flush=True)
    print("SHA256 of globally sorted little-endian uint64 stream in two consecutive pieces:",
          "first",prefix_trees,"entries",
          "2cfe38ddd1190350940c36ab9c2ca51c1b4b3f194ef03718b873186e1f7d9d14",
          "last",suffix_trees,"entries",suffix_hash.hexdigest(),
          "elapsed",round(time.monotonic()-started,1),flush=True)
```
