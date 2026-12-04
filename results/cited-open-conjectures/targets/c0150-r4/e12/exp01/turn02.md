```python
from pathlib import Path
from math import prod
import shutil
import subprocess
import sys
import time
import numpy as np

work = Path("/home/runner/work/_temp/w/ps28-kx8yy2gw")
assert (work / "catalog.npz").is_file()
assert sys.byteorder == "little"
M = 2**61 - 1
with np.load(work / "catalog.npz") as a:
    starts = a["starts"]
    offsets, child = a["offsets"], a["child"]
    for q in (3, 9):
        h = [0] + [pow(1 - q**j, -1, M) for j in range(1, 29)]
        with (work / f"table{q}").open("wb") as out:
            for x in (starts, np.asarray(h, dtype="<u8"), a[f"P{q}"], a[f"F{q}"]):
                x.tofile(out)

src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <stdexcept>
#include <string>
#include <vector>
using U = uint64_t;
using V = __uint128_t;
using Row = std::array<U,15>;
constexpr U M=(U(1)<<61)-1, LOW=(U(1)<<54)-1;
constexpr int NB=128, CAP=8192;
uint32_t starts[15];
U h[29], ord, first, last, lo, hi, target;
bool tracing, any_value;
int s, part[28], ids[28];
std::vector<Row> F;
std::vector<U> P;
std::array<std::array<U,CAP>,NB> buf;
int used[NB]{};
FILE* files[NB]{};
std::string tmp, dest;
void check(bool ok, const char* msg) { if (!ok) throw std::runtime_error(msg); }
template<class T> void readn(FILE* f,T* p,size_t n) {
    check(fread(p,sizeof(T),n,f)==n,"table read");
}
inline U red(V x) {
    U y=(U(x)&M)+(U(x>>61)&M)+U(x>>122);
    y=(y&M)+(y>>61);
    return y>=M ? y-M : y;
}
inline U sub(U a,U b) {return a>=b ? a-b : a+M-b;}
template<int S> inline U dot(const Row& f, const U* w) {
    V v=0;
    #pragma GCC unroll 16
    for(int k=1;k<=S;++k) v+=V(f[k])*w[k];
    return red(v);
}
void flush(int b) {
    check(fwrite(buf[b].data(),sizeof(U),used[b],files[b])==size_t(used[b]),"bucket write");
    used[b]=0;
}
inline void put(U z,U rank) {
    int b=z>>54;
    buf[b][used[b]++]=((z&LOW)<<10)|(rank>>21);
    if(used[b]==CAP) flush(b);
}
void show(U rank,U z,int d,int j) {
    printf("ROW %d %llu %llu",s,(unsigned long long)rank,(unsigned long long)z);
    for(int a=0;a<d;++a) printf(" %d",ids[a]);
    printf(" %d\n",j);
}
template<int S> void emit(int a,int b,const U* w,int d) {
    U begin=ord;
    ord+=b-a;
    if(tracing) {
        U x=std::max(lo,begin), y=std::min(hi,ord);
        for(U rank=x;rank<y;++rank) {
            int j=a+int(rank-begin);
            U z=dot<S>(F[j],w);
            if(any_value || z==target) show(rank,z,d,j);
        }
    } else {
        for(int j=a;j<b;++j) {
            U rank=begin+(j-a), z=dot<S>(F[j],w);
            put(z,rank);
            if(rank==first || rank+1==last) show(rank,z,d,j);
        }
    }
}
template<int S> void assignments(int d,int n,int remaining,const U* g) {
    if(d==n) {
        int a=(d && part[d-1]==S) ? ids[d-1] : int(starts[S-1]);
        if(tracing && (ord>=hi || ord+starts[S]-a<=lo)) {
            ord+=starts[S]-a;
            return;
        }
        U w[15];
        for(int j=1;j<=S;++j) w[j]=sub(red(V(g[0])*h[j]),g[j]);
        emit<S>(a,starts[S],w,d);
        return;
    }
    int t=part[d], a=(d && part[d-1]==t) ? ids[d-1] : int(starts[t-1]);
    U next[28];
    for(int i=a;i<int(starts[t]);++i) {
        ids[d]=i;
        for(int j=0;j<=remaining-t;++j) {
            V v=0;
            for(int k=1;k<=t;++k) v+=V(F[i][k])*g[j+k];
            next[j]=sub(red(V(P[i])*g[j]),red(v));
        }
        assignments<S>(d+1,n,remaining-t,next);
    }
}
template<int S> void profiles(int rem,int minpart,int d) {
    if(!rem) {assignments<S>(0,d,27,h+1); return;}
    for(int k=minpart;k<=std::min(rem,S);++k) {
        if(rem!=k && rem-k<k) continue;
        part[d]=k;
        profiles<S>(rem-k,k,d+1);
    }
}
void halves() {
    for(int i=starts[13];i<int(starts[14]);++i) {
        U w[15];
        ids[0]=i;
        for(int j=1;j<=14;++j)
            w[j]=sub(red(V(P[i])*h[j]),dot<14>(F[i],h+j));
        emit<14>(i,starts[14],w,1);
    }
}
int main(int argc,char** argv) {
    check(argc==5 || argc==8,"usage: q size first count [lo hi value-or-*]");
    int q=std::stoi(argv[1]);
    s=std::stoi(argv[2]); first=std::stoull(argv[3]);
    last=first+std::stoull(argv[4]); ord=first;
    check(s>=1 && s<=14 && last<=(U(1)<<31),"invalid census range");
    FILE* tab=fopen(("table"+std::to_string(q)).c_str(),"rb");
    check(tab,"missing table");
    readn(tab,starts,15); readn(tab,h,29);
    P.resize(starts[14]); F.resize(starts[14]);
    static_assert(sizeof(Row)==15*sizeof(U));
    readn(tab,P.data(),P.size()); readn(tab,F.data(),F.size());
    check(fgetc(tab)==EOF,"trailing table data"); fclose(tab);
    tracing=(argc==8);
    if(tracing) {
        lo=std::stoull(argv[5]); hi=std::stoull(argv[6]);
        any_value=std::string(argv[7])=="*";
        if(!any_value) target=std::stoull(argv[7]);
    } else {
        check(q==3,"buckets use q=3");
        dest="group"+std::to_string(s); tmp=dest+".partial";
        check(!std::filesystem::exists(dest) && std::filesystem::create_directory(tmp),"output exists");
        for(int b=0;b<NB;++b) {
            files[b]=fopen((tmp+"/"+std::to_string(b)).c_str(),"wb");
            check(files[b],"bucket open");
        }
    }
    #define CASE(k) case k: profiles<k>(27-k,1,0); break;
    switch(s) {
        CASE(1) CASE(2) CASE(3) CASE(4) CASE(5) CASE(6) CASE(7)
        CASE(8) CASE(9) CASE(10) CASE(11) CASE(12) CASE(13)
        case 14: halves(); break;
    }
    check(ord==last,"enumeration count mismatch");
    if(!tracing) {
        for(int b=0;b<NB;++b) {
            flush(b); check(fclose(files[b])==0,"bucket close");
        }
        std::filesystem::rename(tmp,dest);
    }
}
'''
(work / "census.cpp").write_text(src)
subprocess.run(["c++", "-std=c++17", "-O3", "-march=native", "census.cpp", "-o", "census"],
               cwd=work, check=True)

# The global rank is deterministic: largest branch first as a class key,
# then ascending size profile and lexicographic branch IDs; halves are last.
counts = [1,13,276,5539,97353,970380,6029496,22920535,65490425,148129818,
          247677162,381732770,606763413,543625851]
np.save(work / "counts.npy", np.array(counts, dtype="<u8"))
first = [sum(counts[:i]) for i in range(14)]
h = [0] + [pow(1-3**j,-1,M) for j in range(1,29)]
with np.load(work / "catalog.npz") as a:
    P, F = a["P3"], a["F3"]
def direct(s, ids):
    if s == 14:
        i,j = ids
        ids = [int(x) for x in child[offsets[i]:offsets[i+1]]] + [j]
    f = [0,1]
    for i in ids:
        size = int(np.searchsorted(starts[1:],i,side="right"))+1
        g = [int(P[i])] + [-int(x) for x in F[i,1:size+1]]
        t = [0]*(len(f)+size)
        for k,x in enumerate(f):
            for l,y in enumerate(g):
                t[k+l] += x*y
        f = [v%M for v in t]
    assert len(f)==29
    return sum(x*y for x,y in zip(f,h,strict=True))%M

# Checkpoint groups independently. Pool only once all fourteen are complete.
for s in [1,2,3,4,5,6,7,8,14]:
    n, base = counts[s-1], first[s-1]
    assert shutil.disk_usage(work).free > 8*n + 2**30
    t = time.monotonic()
    run = subprocess.run(["./census","3",str(s),str(base),str(n)],
                         cwd=work, capture_output=True, text=True, check=True)
    rows = [list(map(int,line.split()[1:])) for line in run.stdout.splitlines()]
    assert [r[1] for r in rows] == ([base] if n==1 else [base,base+n-1])
    for typ,rank,z,*ids in rows:
        assert typ==s and z==direct(s,ids)
    assert sum((work/f"group{s}"/str(b)).stat().st_size for b in range(128))==8*n
    print("class", s, "count", n, "checked endpoint residues", [r[2] for r in rows],
          "seconds", round(time.monotonic()-t,2), flush=True)
```
