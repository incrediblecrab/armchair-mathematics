```python
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import shutil
import subprocess
import tempfile

# Enumerate all normalized slices satisfying N+k <= 19, including the
# high-cost slices relaxed in run 1. This traversal uses no guessed slope mask.
p = 19
inv = [0] + [pow(x, -1, p) for x in range(1, p)]
def canonical(B):
    return min(tuple(sorted((x-a)*inv[(b-a) % p] % p for x in B))
               for a in B for b in B if a != b)

lines = [B for m in (3, 4, 5)
         for B in sorted({canonical((0, 1)+r)
                          for r in combinations(range(2, p), m-2)})]

source = r"""
#include <algorithm>
#include <cstdint>
#include <iostream>

constexpr int P=19;
using Mask=uint32_t;
Mask chord[361][361];
uint8_t pop[1<<20];
uint64_t hist[20][21];

template<int M> struct Search {
    struct Vertex {
        int id;
        Mask hits[M-1]; // hits[r]: slopes to at least r+1 selected points
    };
    Vertex pool[20][342];

    void dfs(int n, Mask used, int len) {
        ++hist[n][pop[used]];
        auto *cur=pool[n], *next=pool[n+1];
        for(int i=0;i<len;++i) {
            Mask added=used|cur[i].hits[0];
            int k=pop[added];
            if (n+1+k>19) continue;
            int w=0;
            if (n+2+k<=19) {
                for(int j=i+1;j<len;++j) {
                    const Vertex &v=cur[j];
                    Mask b=chord[cur[i].id][v.id];
                    if (v.hits[M-2]&b) continue; // would put M+1 on one line
                    Mask h=v.hits[0]|b;
                    if(n+2+pop[added|h]>19) continue;
                    Vertex &u=next[w++];
                    u.id=v.id;
                    u.hits[0]=h;
                    for(int t=1;t<M-1;++t)
                        u.hits[t]=v.hits[t]|(b&v.hits[t-1]);
                }
            }
            dfs(n+1,added,w);
        }
    }

    void run(const int *B) {
        int fixed[M+1];
        std::copy_n(B,M,fixed);
        fixed[M]=P; // (0,1), id = x+19*y
        Mask used=0;
        for(int i=0;i<=M;++i)
            for(int j=0;j<i;++j) used|=chord[fixed[i]][fixed[j]];
        int w=0;
        for(int id=P+1;id<P*P;++id) {
            Vertex v{};
            v.id=id;
            bool ok=true;
            for(int a:fixed) {
                Mask b=chord[id][a];
                if(v.hits[M-2]&b) {ok=false; break;}
                for(int t=M-2;t>=1;--t) v.hits[t]|=b&v.hits[t-1];
                v.hits[0]|=b;
            }
            if(ok) pool[M+1][w++]=v;
        }
        dfs(M+1,used,w);
    }
};
int main(){
    int inv[P]={};
    for(int x=1;x<P;++x) for(int y=1;y<P;++y) if(x*y%P==1) inv[x]=y;
    for(int i=0;i<361;++i) for(int j=0;j<361;++j) if(i!=j) {
        int dy=(P+i/P-j/P)%P, dx=(P+i%P-j%P)%P;
        chord[i][j]=Mask(1)<<(dy ? dx*inv[dy]%P : P);
    }
    for(int i=1;i<(1<<20);++i) pop[i]=pop[i>>1]+(i&1);
    int m,idx=0;
    while(std::cin>>m){
        int B[5];
        for(int i=0;i<m;++i) std::cin>>B[i];
        for(auto &row:hist) std::fill_n(row,21,0);
        if(m==3) Search<3>().run(B);
        if(m==4) Search<4>().run(B);
        if(m==5) Search<5>().run(B);
        for(int n=m+1;n<19;++n) for(int k=1;k<=19-n;++k)
            if(hist[n][k]) std::cout<<idx<<" "<<n<<" "<<k<<" "<<hist[n][k]<<"\n";
        ++idx;
    }
}
"""

with tempfile.TemporaryDirectory() as d:
    src, exe = Path(d)/"slices.cc", Path(d)/"slices"
    src.write_text(source)
    cxx = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cxx:
        raise RuntimeError("No C++ compiler for independent full-slice audit")
    subprocess.run([cxx, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    data = "".join(" ".join(map(str, (len(B),)+B))+"\n" for B in lines)
    output = subprocess.run([str(exe)], input=data, text=True, capture_output=True,
                            timeout=270, check=True).stdout

byline = defaultdict(Counter)
for row in output.splitlines():
    i,n,k,count = map(int,row.split())
    byline[lines[i]][n,k] = count

for m,nmin in [(3,6),(4,8),(5,10)]:
    total = Counter()
    viable = defaultdict(set)
    viable_rich_slices = Counter()
    for B in lines:
        if len(B) != m:
            continue
        H = byline[B]
        assert H[m+1,m+1] == 1
        total.update(H)
        opts = sorted((n-m,k-1) for n,k in H)
        rich_types = set()

        # Independent budget traversal: fix the richest type first and
        # fill the remaining mass with nonincreasing (population,cost).
        def fill(tail, left, mass, budget, pattern):
            if left == 0:
                if mass == 0:
                    viable[m+pattern[0][0]].add((B,tuple(pattern)))
                    rich_types.add(pattern[0])
                return
            for i,(s,d) in enumerate(tail):
                if s<=mass and d<=budget and s*left>=mass:
                    fill(tail[:i+1],left-1,mass-s,budget-d,pattern+[(s,d)])

        for i,(s,d) in enumerate(opts):
            for q in range(2,18//m+1):
                # If q=2, the s chords from one point of the other plane
                # to the s off-axis rich-slice points are extra directions.
                budget = 18-d-(s if q==2 else 0)
                if budget >= (q-1)*m:
                    fill(opts[:i+1],q-1,19-m-s,budget,[(s,d)])
        for s,d in rich_types:
            viable_rich_slices[m+s] += H[m+s,d+1]
    print("m =",m,"columns: N, normalized marked slices with N+k<=19,"
          " viable (line,pattern) pairs, viable rich slices")
    for n in range(nmin,19-m):
        print(n, sum(v for (size,k),v in total.items() if size==n),
              len(viable[n]),viable_rich_slices[n])
    for n,v in viable.items():
        if v:
            print("surviving patterns", n, sorted(v))
```
