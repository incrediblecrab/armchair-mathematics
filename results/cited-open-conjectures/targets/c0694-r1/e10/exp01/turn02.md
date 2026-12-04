```python
from itertools import combinations, permutations
from pathlib import Path
import random, shutil, subprocess, tempfile, time
import numpy as np

# The original centers were not supplied. A new complete window with both pins
# would still be a repair with deletion budget at most 44,947.
D = Path(tempfile.mkdtemp(prefix="joint16-", dir="."))
print("experiment directory:", D, flush=True)
V = tuple(range(16))
edges = list(combinations(V, 2))
I = sum(i << (4*i) for i in V)

def delta(c):
    return sum((i ^ j) << (4*i) for i, j in zip(c, c[1:] + c[:1]))

q = I ^ delta((0, 1, 2, 3)) ^ delta((4, 5))
qm = [(q >> (4*i)) & 15 for i in V]
table = bytes(qm[b & 15] | (qm[b >> 4] << 4) for b in range(256))
def translate(p):
    return int.from_bytes(p.to_bytes(8, "little").translate(table), "little")

four, layer, link = set(), set(), set()
full0 = set()
ed = [(sum(1 << x for x in e), delta(e)) for e in edges]
for a, *tail in combinations(V, 4):
    for tail1 in permutations(tail):
        four.add(I ^ delta((a,) + tail1))
full0.update(four)
for a, b, c in combinations(V, 3):
    m = (1 << a) | (1 << b) | (1 << c)
    for orient in ((a,b,c), (a,c,b)):
        p = I ^ delta(orient)
        for n, d in ed:
            if not (m & n):
                full0.add(p ^ d)
                if c < 10:
                    layer.add(p ^ d)
for i, (m, d) in enumerate(ed):
    for j in range(i+1, len(ed)):
        n, e = ed[j]
        if m & n:
            continue
        for h, f in ed[j+1:]:
            if (m | n) & h:
                continue
            r = I ^ d ^ e ^ f
            full0.add(r)
            if (m < 1024) + (n < 1024) + (h < 1024) >= 2:
                link.add(r)

W0 = four | layer | link
Wq = set(map(translate, W0))
both = W0 & Wq
W = W0 | Wq
F = four | set(map(translate, four))
shell = full0 | set(map(translate, full0))
assert (len(W), len(shell)) == (128778, 435402)
def exterior(p):
    d = (p ^ I) >> 40
    return ((d | d >> 1 | d >> 2 | d >> 3) & 0x111111).bit_count()

rows = sorted(W)
random.Random(44949).shuffle(rows)
rows.sort(key=lambda r: (r not in both, exterior(r), r not in F))
np.array(rows, dtype="<u8").tofile(D/"window")
np.array(sorted(shell), dtype="<u8").tofile(D/"shell")
np.array([I, q], dtype="<u8").tofile(D/"pins")

cc = next((p for x in ("c++", "g++", "clang++") if (p := shutil.which(x))), None)
if cc:
    src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <vector>
using U=uint64_t;
std::vector<U> read(const char* p) {
    std::ifstream f(p,std::ios::binary|std::ios::ate);
    if(!f) std::abort();
    std::vector<U> v(size_t(f.tellg())/8);
    f.seekg(0); f.read((char*)v.data(),8*v.size()); return v;
}
void write(const char* p,const std::vector<U>& v) {
    std::ofstream f(p,std::ios::binary); f.write((const char*)v.data(),8*v.size());
    if(!f) std::abort();
}
U hash64(U x) {
    x^=x>>30; x*=UINT64_C(0xbf58476d1ce4e5b9);
    x^=x>>27; x*=UINT64_C(0x94d049bb133111eb); return x^(x>>31);
}
struct Set {
    std::vector<U> a; size_t mask;
    Set(int b):a(size_t(1)<<b),mask(a.size()-1){}
    size_t slot(U x) const {
        size_t k=hash64(x)&mask;
        while(a[k] && a[k]!=x) k=(k+1)&mask;
        return k;
    }
    bool has(U x) const {return a[slot(x)]!=0;}
    bool add(U x) {auto k=slot(x); if(a[k]) return false; a[k]=x; return true;}
};
int A[120],B[120];
U sw(U p,int t) {
    U d=((p>>A[t])^(p>>B[t]))&15;
    return p^(d<<A[t])^(d<<B[t]);
}
U state;
U rnd() {state^=state<<13;state^=state>>7;state^=state<<17;return state;}
int main(int argc,char** argv){
    if(argc!=8) return 2;
    auto w=read(argv[1]), centers=read(argv[2]);
    state=std::strtoull(argv[5],nullptr,10);
    int samples=std::atoi(argv[6]);
    Set required(20), used(std::atoi(argv[7]));
    for(auto r:w) required.add(r);
    int h=0;
    for(int i=0;i<16;++i) for(int j=i+1;j<16;++j){
        A[h]=4*i; B[h++]=4*j;
    }
    auto occupy=[&](U c){
        for(int t=0;t<120;++t) if(!used.add(sw(c,t))) std::abort();
    };
    for(auto c:centers) occupy(c);
    std::array<int,120> order;
    for(int t=0;t<120;++t) order[t]=t;
    for(auto r:w){
        if(used.has(r)) continue;
        int best=-1,good=0;
        U chosen=0;
        for(int j=0;j<120;++j){
            int k=j+rnd()%(120-j);
            std::swap(order[j],order[k]);
            U c=sw(r,order[j]);
            int t=0;
            for(;t<120 && !used.has(sw(c,t));++t){}
            if(t!=120) continue;
            int score=0;
            for(t=0;t<120;++t) score+=required.has(sw(c,t));
            if(score>best){best=score;chosen=c;}
            if(++good==samples) break;
        }
        if(chosen){occupy(chosen);centers.push_back(chosen);}
    }
    std::vector<U> holes;
    for(auto r:w) if(!used.has(r)) holes.push_back(r);
    write(argv[3],centers);write(argv[4],holes);
    std::cout<<"centers "<<centers.size()<<" distinct global products "
             <<120*centers.size()<<" required covered "<<w.size()-holes.size()
             <<" holes "<<holes.size()<<std::endl;
}
'''
    exe = (D/"greedy").resolve()
    subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
                   input=src, text=True, check=True, timeout=60)
    subprocess.run([str(exe), "window", "pins", "centers", "holes", "44949", "24", "24"],
                   cwd=D, check=True, timeout=205)
else:
    shifts = [(4*i,4*j) for i,j in edges]
    def N(p):
        for i,j in shifts:
            d = ((p >> i) ^ (p >> j)) & 15
            yield p ^ (d << i) ^ (d << j)
    rng = random.Random(44949)
    centers = [I, q]
    used = set(N(I)) | set(N(q))
    start = time.monotonic()
    for idx, r in enumerate(rows):
        if idx % 256 == 0 and time.monotonic()-start > 215:
            print("fallback stopped after", idx, "ordered rows", flush=True)
            break
        if r in used:
            continue
        cand = list(N(r))
        rng.shuffle(cand)
        for c in cand:
            if all(p not in used for p in N(c)):
                centers.append(c)
                used.update(N(c))
                break
    assert len(used) == 120*len(centers)
    np.array(centers, dtype="<u8").tofile(D/"centers")
    np.array([r for r in rows if r not in used], dtype="<u8").tofile(D/"holes")
    print("centers", len(centers), "distinct global products", len(used))

from collections import Counter
import hashlib
holes = [int(x) for x in np.fromfile(D/"holes", dtype="<u8")]
print("remaining by (shared row, exterior labels, four-cycle at a root):",
      sorted(Counter((r in both, exterior(r), r in F) for r in holes).items()))
print("first holes, packed hex:", [f"{r:016x}" for r in holes[:12]])
print("center file SHA256:", hashlib.sha256((D/"centers").read_bytes()).hexdigest())
```
