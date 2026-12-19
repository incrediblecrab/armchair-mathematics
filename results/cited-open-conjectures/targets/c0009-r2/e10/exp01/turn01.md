```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile
import time
from pathlib import Path

import numpy as np

start = time.monotonic()
profiles = []
for cuts in itertools.combinations(range(1, 32), 4):
    p = tuple(b - a for a, b in zip((0,) + cuts, cuts + (32,)))
    deg = [(p[i - 1] + p[(i + 1) % 5]) for i in range(5)]
    edges = sum(p[i] * deg[i] for i in range(5)) // 2
    if max(deg) <= 13 and edges >= 190 and any(deg[i - 1] == deg[i] == 13 for i in range(5)):
        profiles.append(p)
print("C5 profiles in blue cyclic order:", profiles, flush=True)
assert (7, 7, 6, 6, 6) in profiles and len(profiles) == 5

# In red cyclic order the five twin-class sizes are 7,6,6,7,6.
# First compute exact compatibility relations for overlapping two-class
# red cliques. In a consecutive triple of red classes only 0--2 is blue.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using Byte = unsigned char;
using V = Byte __attribute__((vector_size(32)));
using Word = std::array<Byte,64>;
static int A,B,C,N,cap[24],tail[25];
static uint64_t tried,leaves,pairs;
static std::vector<Byte> supported;
static unsigned seed;
static FILE* out;
static inline V load(const Byte* p) { V x; std::memcpy(&x,p,32); return x; }
static bool fits(const Word& w,int n,int limit=13) {
    if(n<=limit) return true;
    V s=load(w.data()), l=(s^s)+1, r=l;
    for(int d=1;d<n;d++){
        V y=__builtin_shufflevector(l,l,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,
                                          17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,0);
        V red=((s^load(w.data()+d))!=2);
        V xl=(r+1)&red, yr=(y+1)&red;
        l=(y>xl)?y:xl;
        r=(r>yr)?r:yr;
        if(d>=limit && (l[0]>limit || r[n-1-d]>limit)) return false;
    }
    return true;
}
static Word insert(const Word& w,int n,int g,int k){
    Word v=w;
    std::memmove(v.data()+g+k,v.data()+g,n-g);
    std::memset(v.data()+g,2,k);
    return v;
}
static void search(const Word& w,int g,int used){
    if(used==C){
        leaves++;
        unsigned m=0, pos=0;
        for(int i=0;i<N+C;i++) if(w[i]!=0){
            if(w[i]==1) m|=1u<<pos;
            pos++;
        }
        if(!supported[m]){
            supported[m]=1;
            uint16_t rec[2]={(uint16_t)seed,(uint16_t)m};
            if(std::fwrite(rec,sizeof(rec),1,out)!=1) std::abort();
            pairs++;
        }
        return;
    }
    if(g>N || used+tail[g]<C) return;
    const int low=std::max(0,C-used-tail[g+1]);
    if(low==0) search(w,g+1,used);
    for(int k=std::max(1,low); k<=std::min(C-used,cap[g]); k++){
        Word v=insert(w,N+used,g+used,k);
        tried++;
        if(used && !fits(v,N+used+k)) break;
        search(v,g+1,used+k);
    }
}
static bool brute(const Word& w,int n,int limit){
    for(unsigned m=1;m<(1u<<n);m++) if(__builtin_popcount(m)==limit+1){
        int p[24],k=0;
        for(int j=0;j<n;j++) if((m>>j)&1) p[k++]=w[j];
        for(int h=0;h<2;h++){
            int i=0,j=k-1,last=-1; bool red=true;
            for(int t=0;t<k;t++){
                int v=((h+t)&1)?p[j--]:p[i++];
                if(last>=0 && (last^v)==2) red=false;
                last=v;
            }
            if(red) return false;
        }
    }
    return true;
}
int main(int argc,char** argv){
    A=atoi(argv[1]); B=atoi(argv[2]); C=atoi(argv[3]); N=A+B;
    for(unsigned j=0;j<100;j++){
        Word w{}; unsigned x=1789+j;
        for(int i=0;i<11;i++){x=x*1664525u+1013904223u;w[i]=(x>>16)%3;}
        for(int k=3;k<11;k++) if(fits(w,11,k)!=brute(w,11,k)) return 3;
    }
    out=std::fopen(argv[4],"wb"); if(!out) return 4;
    supported.resize(1<<(B+C));
    int seeds=0;
    for(seed=0;seed<(1u<<N);seed++) if(__builtin_popcount(seed)==A){
        Word w{};
        for(int j=0;j<N;j++) w[j]=((seed>>j)&1)?0:1;
        std::fill(supported.begin(),supported.end(),0);
        tail[N+1]=0;
        for(int g=N;g>=0;g--){
            cap[g]=0;
            for(int k=1;k<=C;k++){
                if(!fits(insert(w,N,g,k),N+k)) break;
                cap[g]=k;
            }
            tail[g]=tail[g+1]+cap[g];
        }
        search(w,0,0);
        seeds++;
        if((seeds%512)==0){
            std::printf("  %d/%d/%d seeds=%d valid_words=%llu\n",A,B,C,seeds,
                        (unsigned long long)leaves); std::fflush(stdout);
        }
    }
    if(std::fclose(out)) return 5;
    std::printf("COMPLETE triple=%d,%d,%d seeds=%d insertion_trials=%llu valid_words=%llu compatible_pairs=%llu\n",
                A,B,C,seeds,(unsigned long long)tried,(unsigned long long)leaves,(unsigned long long)pairs);
}
"""

with tempfile.TemporaryDirectory() as td:
    td = Path(td)
    (td / "orders.cpp").write_text(src)
    cc = shutil.which("clang++") or shutil.which("g++")
    if not cc:
        print("No C++ compiler; only the C5 profile enumeration completed.")
    else:
        exe = str(td / "orders")
        subprocess.run([cc, "-O3", "-std=c++17", str(td / "orders.cpp"), "-o", exe], check=True)
        tables = {}
        for typ in [(7, 6, 6), (6, 7, 6), (7, 6, 7)]:
            data = td / "pairs.bin"
            try:
                subprocess.run([exe, *map(str, typ), str(data)], check=True,
                               timeout=max(1, 280 - (time.monotonic() - start)))
            except subprocess.TimeoutExpired:
                print("TIME LIMIT: incomplete triple", typ, flush=True)
                break
            a, b, c = typ
            rel = np.fromfile(data, dtype=np.uint16).reshape(-1, 2)
            tables[typ] = rel
            if a != c:
                tables[c, b, a] = np.column_stack((
                    rel[:, 1] ^ ((1 << (b+c)) - 1),
                    rel[:, 0] ^ ((1 << (a+b)) - 1)))
            print("  distinct left/right clique orders:",
                  len(np.unique(rel[:, 0])), len(np.unique(rel[:, 1])), flush=True)

        if len(tables) == 4:
            p = (7, 6, 6, 7, 6)
            rel = [tables[p[i-1], p[i], p[(i+1) % 5]] for i in range(5)]
            # Domain i describes the order of the clique on classes i,i+1;
            # relation i joins domains i-1 and i via an exact ternary order.
            domains = [np.array([m.bit_count() == p[i]
                                 for m in range(1 << (p[i]+p[(i+1) % 5]))])
                       for i in range(5)]
            while True:
                old = [int(x.sum()) for x in domains]
                for i, t in enumerate(rel):
                    valid = domains[i-1][t[:, 0]] & domains[i][t[:, 1]]
                    for j, k in [(i-1, 0), (i, 1)]:
                        support = np.zeros_like(domains[j])
                        support[t[valid, k]] = True
                        domains[j] &= support
                new = [int(x.sum()) for x in domains]
                print("supported binary orders:", old, "->", new, flush=True)
                if old == new:
                    break
            print("C5 ruled out by triple compatibility alone:", min(new) == 0)
```
