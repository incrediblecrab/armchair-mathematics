```python
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

w = Path(tempfile.mkdtemp(prefix="ps28-pool-", dir=".")).resolve()
print("Private work directory:", w, flush=True)
if shutil.disk_usage(w).free < 20 * 2**30:
    raise RuntimeError("The pooled search needs 20 GiB of free scratch space.")

src = r'''
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
using u16=uint16_t; using u32=uint32_t; using u64=uint64_t;
constexpr u32 P=998244353;
constexpr int NB=120, BLOCK=2048, CAP=4096;
struct Poly { u32 v[2][29]; };
struct Limb { u32 h[2][15]; u64 code; };
static Limb t[60000];
static int lo[15],hi[15],nt;
static u32 invs[2][29];
static void require(bool b,const char* msg) {
    if(!b) { std::fprintf(stderr,"ps28: %s\n",msg); std::exit(2); }
}
static u32 power(u32 x,u32 n) {
    u64 y=1;
    while(n) { if(n&1)y=y*x%P; x=u64(x)*x%P; n>>=1; }
    return y;
}
// R is the product of H for the already chosen children. Choose subsequent
// children in nonincreasing catalogue-ID order, including repetition.
template<class Callback>
static void forests(int rem,int lim,int maxid,int deg,const Poly& r,
                    u64 code,int largest,Callback& done) {
    if(!rem) { done(r,deg,code,largest); return; }
    for(int s=1;s<=std::min(rem,lim);++s) {
        int end=std::min(hi[s],maxid+1);
        for(int id=lo[s];id<end;++id) {
            Poly h;
            for(int a=0;a<2;++a) for(int j=0;j<=s+deg;++j) {
                u64 v=0;
                for(int l=std::max(0,j-deg);l<=std::min(s,j);++l)
                    v+=u64(r.v[a][j-l])*t[id].h[a][l];
                h.v[a][j]=v%P;
            }
            forests(rem-s,s,id,deg+s,h,(code<<(2*s))|t[id].code,
                    largest<0?id:largest,done);
        }
    }
}
extern "C" int init(u64* codes,u32* counts,u32* den) {
    nt=0;
    for(int a=0;a<2;++a) {
        u32 q=a?9:3, d=1;
        for(int j=1;j<=28;++j) {
            u32 f=(P+1-power(q,j))%P;
            require(f!=0,"singular field evaluation");
            invs[a][j]=power(f,P-2); d=u64(d)*f%P;
        }
        den[a]=d;
    }
    Poly one{}; one.v[0][0]=one.v[1][0]=1;
    for(int s=1;s<=14;++s) {
        lo[s]=nt;
        auto add=[&](const Poly& r,int d,u64 code,int) {
            require(nt<60000 && d==s-1,"invalid rooted catalogue");
            auto& v=t[nt++];
            v.code=(u64(1)<<(2*s-1))|(code<<1);
            codes[nt-1]=v.code;
            for(int a=0;a<2;++a) {
                u64 sum=0;
                for(int j=0;j<=d;++j) {
                    u32 x=r.v[a][j];
                    v.h[a][j+1]=x?P-x:0;
                    sum+=u64(x)*invs[a][j+1];
                }
                v.h[a][0]=sum%P;
            }
        };
        forests(s-1,s-1,nt-1,0,one,0,-1,add);
        hi[s]=nt; counts[s]=hi[s]-lo[s];
    }
    return nt;
}
struct Row { u32 start, first; u64 forest; };
static_assert(sizeof(Row)==16);
static std::string dir;
static FILE *rows,*groups,*fp[NB];
static u64 buf[NB][CAP];
static int used[NB];
static u16 freq[NB];
static u32 emitted;
static FILE* openout(const std::string& n) {
    FILE* f=std::fopen((dir+"/"+n).c_str(),"wb");
    require(f!=nullptr,"cannot open scratch output"); return f;
}
static void put(const void* ptr,size_t width,size_t n,FILE* f) {
    require(std::fwrite(ptr,width,n,f)==n,"scratch write failed");
}
static void closeout(FILE* f) { require(std::fclose(f)==0,"scratch close failed"); }
static void flush(int b) {
    if(!used[b]) return;
    if(!fp[b]) fp[b]=openout("b"+std::to_string(b));
    put(buf[b],8,used[b],fp[b]); used[b]=0;
}
static void endgroup() {
    put(freq,2,NB,groups); std::fill(freq,freq+NB,0);
}
// File b supplies the top bits of x. The remaining 64 bits contain all
// other residue bits AND the original position within a 2048-tree group.
static inline void emit(u32 x,u32 y) {
    int b=x>>23;
    u64 key=(u64(x&0x7fffff)<<41)|(u64(y)<<11)|(emitted&2047u);
    buf[b][used[b]++]=key; ++freq[b];
    if(used[b]==CAP) flush(b);
    if((++emitted&2047u)==0) endgroup();
}
template<int K>
static inline void sweep(const u32 (&f)[2][15],int first,int last,u64 forest) {
    if(first>=last) return;
    Row row{emitted,u32(first),forest}; put(&row,sizeof(row),1,rows);
    for(int j=first;j<last;++j) {
        u64 x=0,y=0;
        for(int l=0;l<=K;++l) {
            x+=u64(f[0][l])*t[j].h[0][l];
            y+=u64(f[1][l])*t[j].h[1][l];
        }
        emit(x%P,y%P);
    }
}
template<int K> static void generate(int begin,int end) {
    Poly one{}; one.v[0][0]=one.v[1][0]=1;
    // Extract the largest limb (ID j). The remaining forest determines
    // a linear form in H_j, evaluated for all admissible j at once.
    auto finish=[&](const Poly& r,int d,u64 code,int largest) {
        int first=std::max(lo[K]+begin,largest), last=lo[K]+end;
        if(first>=last) return;
        u32 f[2][15];
        for(int a=0;a<2;++a) for(int l=0;l<=K;++l) {
            u64 v=0;
            for(int i=0;i<=d;++i) {
                if(i==16) v%=P;
                v+=u64(r.v[a][i])*invs[a][1+l+i];
            }
            f[a][l]=v%P;
        }
        sweep<K>(f,first,last,code);
    };
    forests(27-K,K,lo[K]+end-1,0,one,0,-1,finish);
}
static void bicentral(int begin,int end) {
    for(int i=lo[14]+begin;i<lo[14]+end;++i) {
        u32 f[2][15];
        for(int a=0;a<2;++a) {
            f[a][0]=t[i].h[a][0];
            for(int l=1;l<=14;++l) {
                u64 v=0;
                for(int h=1;h<=14;++h) v+=u64(t[i].h[a][h])*invs[a][h+l];
                u32 e=v%P; f[a][l]=e?P-e:0;
            }
        }
        sweep<14>(f,i,hi[14],t[i].code);
    }
}
extern "C" u32 tranche(int k,int begin,int end,const char* path) {
    dir=path; rows=openout("rows"); groups=openout("groups"); emitted=0;
    std::fill(fp,fp+NB,nullptr); std::fill(used,used+NB,0);
    std::fill(freq,freq+NB,0);
    #define CASE(K) case K:generate<K>(begin,end);break
    switch(k) {
        CASE(1);CASE(2);CASE(3);CASE(4);CASE(5);CASE(6);CASE(7);
        CASE(8);CASE(9);CASE(10);CASE(11);CASE(12);CASE(13);
        case 14:bicentral(begin,end);break;
        default:require(false,"invalid tranche");
    }
    if(emitted&2047u) endgroup();
    for(int b=0;b<NB;++b) { flush(b); if(fp[b]) closeout(fp[b]); }
    closeout(rows); closeout(groups); return emitted;
}
extern "C" void count_ties(const u64* v,size_t n,u64* out) {
    u64 first=0,both=0,r1=0,r2=0,previous=0;
    for(size_t i=0;i<n;++i) {
        u64 x=v[i];
        if(i && (previous>>41)==(x>>41)) first+=r1++; else r1=1;
        if(i && (previous>>11)==(x>>11)) both+=r2++; else r2=1;
        previous=x;
    }
    out[0]=first; out[1]=both;
}
'''
subprocess.run(
    ["c++", "-O3", "-march=native", "-std=c++17", "-shared", "-fPIC",
     "-x", "c++", "-", "-o", str(w / "engine.so")],
    input=src, text=True, check=True
)

driver = r'''
import ctypes as C
import json
import math
import os
import sys
import tempfile
import time
from collections import defaultdict
from pathlib import Path
import numpy as np

def run(w):
    start_time = time.monotonic()
    P, NB = 998244353, 120
    lib = C.CDLL(str(w / "engine.so"))
    ptr = C.c_void_p
    lib.init.argtypes = [ptr, ptr, ptr]
    lib.init.restype = C.c_int
    lib.tranche.argtypes = [C.c_int, C.c_int, C.c_int, C.c_char_p]
    lib.tranche.restype = C.c_uint32
    lib.count_ties.argtypes = [ptr, C.c_size_t, ptr]
    lib.count_ties.restype = None

    codes = np.zeros(60000, np.uint64)
    r = np.zeros(15, np.uint32)
    den = np.zeros(2, np.uint32)
    nt = lib.init(codes.ctypes.data, r.ctypes.data, den.ctypes.data)
    codes = codes[:nt]
    r = list(map(int, r))
    assert 16*(P-1)**2 + P < 2**64
    assert list(den) == [967128920, 408823213]
    assert len(set(map(int, codes))) == nt
    print("D28:", list(map(int, den)), "rooted counts:", r[1:], flush=True)

    def save(path, obj):
        tmp = path.with_suffix(".writing")
        tmp.write_text(json.dumps(obj))
        os.replace(tmp, path)

    def pause():
        print("Checkpointed. Resume with:", sys.executable, w / "run.py", flush=True)

    # Partition U by largest limb order and then by its catalogue index;
    # partition B by the smaller of the two order-14 indices.
    jobs = []
    ways = [1] + [0]*27
    expected = {}
    for k in range(1, 15):
        if k < 14:
            new = [sum(math.comb(r[k]+j-1, j)*ways[n-k*j]
                       for j in range(n//k+1)) for n in range(28)]
            expected[k] = new[27]-ways[27]
            ways = new
        else:
            expected[k] = r[k]*(r[k]+1)//2
        step = (4096 if k == 14 else
                (r[k]+3)//4 if k >= 12 else
                (r[k]+1)//2 if k == 11 else r[k])
        for a in range(0, r[k], step):
            jobs.append((k, a, min(a+step, r[k]), w / f"s{k}-{a}"))
    assert sum(expected.values()) == 2023443032
    sizes = {}
    for k, a, e, path in jobs:
        if not path.exists():
            if time.monotonic() - start_time > 236:
                pause()
                return
            tmp = Path(tempfile.mkdtemp(dir=w, prefix=f"partial-{k}-{a}-"))
            n = int(lib.tranche(k, a, e, os.fsencode(tmp)))
            assert sum(p.stat().st_size for p in tmp.glob("b*")) == 8*n
            assert (tmp/"groups").stat().st_size == ((n+2047)//2048)*NB*2
            if k == 14:
                assert n == (e-a)*(2*r[k]-a-e+1)//2
            save(tmp/"done.json", n)
            tmp.rename(path)
            print("Generated", k, a, e, n, "seconds",
                  round(time.monotonic()-start_time, 1), flush=True)
        sizes[path] = json.loads((path/"done.json").read_text())
    for k in range(1, 15):
        assert sum(sizes[p] for kk, _, _, p in jobs if kk == k) == expected[k]
    print("Verified U, B, total:", sum(expected[k] for k in range(1,14)),
          expected[14], sum(sizes.values()), flush=True)

    # Cross-check rank zero of each centroid class against an independent
    # edge-inclusion-exclusion formula (U star) or turn 1 (B double star).
    star = []
    for q in (3,9):
        v = [0]+[pow((1-pow(q,j,P))%P,-1,P) for j in range(1,29)]
        star.append(sum((-1)**i * math.comb(27,i) * pow(v[1],27-i,P)
                        * v[i+1] for i in range(28)) % P)
    for k, (x,y) in ((1,star),(14,(135028290,455915509))):
        b = x>>23
        p = w/f"s{k}-0"/f"b{b}"
        raw = int(np.fromfile(p,np.uint64,count=1)[0])
        assert (raw>>41, (raw>>11)&((1<<30)-1), raw&2047) == (x&0x7fffff,y,0)

    rowtype = np.dtype([("start","=u4"),("first","=u4"),("forest","=u8")])
    def forest(code):
        stack = [[]]
        for c in bin(int(code))[2:] if code else "":
            if c == "1":
                stack.append([])
            else:
                s = "("+"".join(sorted(stack.pop()))+")"
                stack[-1].append(s)
        assert len(stack) == 1
        return stack[0]

    def decode(path, k, rank):
        rows = np.memmap(path/"rows", dtype=rowtype, mode="r")
        i = int(rows["start"].searchsorted(rank, side="right"))-1
        assert i >= 0
        row = rows[i]
        j = int(row["first"])+rank-int(row["start"])
        limbs = sorted(forest(row["forest"]) + forest(codes[j]))
        if k == 14:
            assert len(limbs) == 2
            s = "B"+"".join(limbs)
        else:
            s = "U("+"".join(limbs)+")"
        assert s.count("(") == s.count(")") == 28
        return s

    totals = [0,0,0]
    all_hits = []
    for b in range(NB):
        result = w/f"result-{b}.json"
        if not result.exists():
            if time.monotonic() - start_time > 260:
                pause()
                return
            sources = [(k,p,p/f"b{b}") for k,_,_,p in jobs if (p/f"b{b}").exists()]
            n = sum(f.stat().st_size//8 for _,_,f in sources)
            v = np.empty(n, dtype=np.uint64)
            offset = 0
            for _, _, f in sources:
                m = f.stat().st_size//8
                with f.open("rb") as h:
                    assert h.readinto(memoryview(v[offset:offset+m]).cast("B")) == 8*m
                offset += m
            assert offset == n
            v.sort()
            c = np.zeros(2, np.uint64)
            lib.count_ties(v.ctypes.data, n, c.ctypes.data)
            c1, c2 = map(int,c)
            targets = set()
            if c2:
                for i in range(1,n,2**20):
                    z = v[i-1:min(i+2**20,n)] >> 11
                    targets.update(map(int,z[1:][z[:-1]==z[1:]]))
            del v
            hits = defaultdict(list)
            if targets:
                for k, path, f in sources:
                    raw = np.memmap(f,np.uint64,mode="r")
                    z = raw >> 11
                    for target in targets:
                        ix = np.flatnonzero(z==target)
                        if not ix.size:
                            continue
                        group_counts = np.memmap(path/"groups",np.uint16,mode="r").reshape(-1,NB)
                        ends = np.cumsum(group_counts[:,b],dtype=np.int64)
                        assert ends[-1] == len(raw)
                        for pos in ix:
                            group = int(ends.searchsorted(pos,side="right"))
                            rank = group*2048+(int(raw[pos])&2047)
                            assert rank < sizes[path]
                            hits[target].append(decode(path,k,rank))
                    del z, raw
            assert sum(math.comb(len(h),2) for h in hits.values()) == c2
            records = []
            for target, enc in sorted(hits.items()):
                assert len(set(enc)) == len(enc)
                records.append([(b<<23)+(target>>30), target&((1<<30)-1), sorted(enc)])
            save(result, [n,c1,c2,records])
        n,c1,c2,records = json.loads(result.read_text())
        for i,vv in enumerate((n,c1,c2)):
            totals[i] += vv
        all_hits.extend(records)
        if records:
            print("Modular survivors:", records, flush=True)
        if b%20 == 19:
            print("Through bucket", b, "pooled totals", totals, flush=True)
    assert totals[0] == 2023443032
    save(w/"pooled.json", [totals,all_hits])
    print("FULL POOLED RESULT [trees, unordered ties at 3, unordered ties at both]:",
          totals, flush=True)
    print("ALL SURVIVOR GROUPS [S(3), S(9), encodings]:", all_hits, flush=True)
    # All survivor encodings are now in the persistent result; the large
    # disposable residue files are no longer needed.
    for _,_,_,path in jobs:
        for b in range(NB):
            (path/f"b{b}").unlink(missing_ok=True)

if __name__ == "__main__":
    run(Path(__file__).resolve().parent)
'''
(w / "run.py").write_text(driver)
subprocess.run([sys.executable, str(w / "run.py")], check=True)
```
