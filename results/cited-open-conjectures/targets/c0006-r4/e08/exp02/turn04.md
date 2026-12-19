```python
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import shutil, subprocess, tempfile

n = 32
mask = int("2a5aa5952c54b0a960a96054b00ad3ffffc015a7f8ad3fc7ff800569fe0fff0007ff8000ad3fc03ffc00015a7f801ffe00002b4ff000", 16)
pairs = list(combinations(range(n), 2))
assert mask.bit_length() <= len(pairs)
rows = [0] * n
for k, (i, j) in enumerate(pairs):
    if (mask >> k) & 1:
        rows[i] |= 1 << j
        rows[j] |= 1 << i
def red(i, j):
    return (rows[i] >> j) & 1
tri = sum(red(i,j) * red(i,k) * red(j,k) for i,j,k in combinations(range(n),3))
print("red edges, degrees, triangles / triples:", mask.bit_count(),
      sorted(Counter(x.bit_count() for x in rows).items()), tri, comb(n,3), flush=True)
assert tri == 0
root = next(i for i in range(n) if rows[i].bit_count() == 13)
clique = [j for j in range(n) if red(root,j)]
assert all(not red(i,j) for i,j in combinations(clique,2))
print("degree-13 root, ordered blue clique (1-based):", root+1, [j+1 for j in clique])

types = list(dict.fromkeys(rows))
rep = [rows.index(x) for x in types]
adj = [[j for j,b in enumerate(rep) if red(a,b)] for a in rep]
if len(types) == 5 and all(len(v) == 2 for v in adj):
    cyc = [0, min(adj[0])]
    while len(cyc) < 5:
        cyc.append(next(i for i in adj[cyc[-1]] if i != cyc[-2]))
    assert len(set(cyc)) == 5 and 0 in adj[cyc[-1]]
    w = [cyc.index(types.index(r)) for r in rows]
    assert all(red(i,j) == ((w[i]-w[j]) % 5 in (1,4)) for i,j in pairs)
    print("C5 word (red iff cyclic neighbours):", "".join(map(str,w)),
          "sizes:", [w.count(i) for i in range(5)], flush=True)
else:
    print("quotient adjacency:", adj, "part word:", [types.index(r) for r in rows], flush=True)

# Direct enumeration independent of the search's path-counting recurrences.
src = r'''
#include <array>
#include <cstdint>
#include <iostream>
using namespace std;
array<uint32_t,32> row;
array<int,14> v;
array<uint64_t,14> hist{};  // 0..12: first red step; 13: no red step
void enumerate(int k, int lo) {
    if(k==14) {
        constexpr int p[14]={0,13,1,12,2,11,3,10,4,9,5,8,6,7};
        int s=0;
        while(s<13 && !((row[v[p[s]]]>>v[p[s+1]])&1u)) ++s;
        ++hist[s]; return;
    }
    for(int i=lo;i<=32-(14-k);++i) {v[k]=i;enumerate(k+1,i+1);}
}
int main() {
    for(auto &x:row) if(!(cin>>x)) return 1;
    enumerate(0,0);
    for(auto x:hist) cout<<x<<' ';
    cout<<'\n';
}
'''
cc = shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory(prefix="verify-ap14-") as tmp:
        f=Path(tmp)/"verify.cpp"; f.write_text(src)
        exe=Path(tmp)/"verify"
        subprocess.run([cc,"-std=c++17","-O3",str(f),"-o",str(exe)],check=True)
        out=subprocess.run([str(exe)],input=" ".join(map(str,rows)),text=True,
                           capture_output=True,check=True,timeout=200)
        hist=list(map(int,out.stdout.split()))
else:
    # Enumerate exactly the same partition, aggregating the arbitrary
    # interior completions once the first red step has been encountered.
    hist=[0]*14
    def scan(lo,hi,last,s):
        if s==14:
            hist[13]+=1
            return
        for x in range(lo,hi+1):
            l,h=(x+1,hi) if s%2==0 else (lo,x-1)
            rem=13-s
            if h-l+1<rem:
                continue
            if s and red(last,x):
                hist[s-1]+=comb(h-l+1,rem)
            else:
                scan(l,h,x,s+1)
    scan(0,31,None,0)
assert len(hist)==14 and sum(hist)==comb(n,14) and hist[-1]==0
print("first-red-step histogram (steps 1..13, then all blue):",hist)
print("exact increasing 14-tuples:",sum(hist),"blue AP14:",hist[-1],flush=True)
```
