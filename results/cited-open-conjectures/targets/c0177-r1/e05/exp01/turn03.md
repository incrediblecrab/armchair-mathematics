```python
from pathlib import Path
import itertools as it
import json
import subprocess
import tempfile
from collections import Counter
import networkx as nx
import numpy as np

basefile, = Path(".").glob("threecut_bases_*.json")
bases = json.loads(basefile.read_text())
profiles = [p for p in it.product(range(2), range(2), range(3), range(4))
            if p.count(0) == 1]
assert len(profiles) == 17
jobs, index = [], []
for h, (n, edges, roots) in enumerate(bases):
    adj = [0]*n
    for a,b in edges:
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    assert all(x.bit_count() == 3 for x in adj)
    for r in roots:
        jobs.append(" ".join(map(str, [n, r, *adj])))
        index.append((h,r))

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
constexpr int K=17, WORDS=(K*K*K+63)/64;
int n, root, adj[14], port[3], ball[4][14], ord[14], M[4], id[2][2][3][4];
int radius_[4]={1,1,2,3};
uint64_t rec[2+WORDS];
int pop(int x) { return __builtin_popcount((unsigned)x); }
int profile(int v) {
    int a=!(M[0] & (1<<v)), b=!(M[1] & (1<<v));
    int c=(M[2] & (1<<v)) ? 0 : (M[2] & ball[1][v]) ? 1 : 2;
    int d=(M[3] & (1<<v)) ? 0 : (M[3] & ball[1][v]) ? 1 :
          (M[3] & ball[2][v]) ? 2 : 3;
    return id[a][b][c][d];
}
void dfs(int j) {
    if(j==n-1) {
        ++rec[1];
        int t=(profile(port[0])*K+profile(port[1]))*K+profile(port[2]);
        rec[2+t/64] |= uint64_t(1)<<(t%64);
        return;
    }
    int v=ord[j], bit=1<<v;
    for(int c=0;c<4;++c) if(!(ball[radius_[c]][v] & M[c])) {
        M[c] |= bit;
        dfs(j+1);
        M[c] ^= bit;
    }
}
int main() {
    int next=0;
    for(int a=0;a<2;++a) for(int b=0;b<2;++b) for(int c=0;c<3;++c)
      for(int d=0;d<4;++d) if((!a)+(!b)+(!c)+(!d)==1) id[a][b][c][d]=next++;
    assert(next==K);
    while(cin>>n>>root) {
        for(int i=0;i<n;++i) cin>>adj[i];
        fill(rec,rec+2+WORDS,0);
        int k=0;
        for(int i=0;i<n;++i) if(adj[root] & (1<<i)) port[k++]=i;
        assert(k==3);
        adj[root]=0;
        for(int i=0;i<n;++i) { adj[i]&=~(1<<root); ball[0][i]=1<<i; }
        k=0;
        for(int i=0;i<3;++i) for(int j=i+1;j<3;++j,++k)
            if(adj[port[i]] & (1<<port[j])) rec[0] |= 1<<k;
        for(int t=1;t<=3;++t) for(int i=0;i<n;++i) {
            ball[t][i]=ball[t-1][i];
            for(int x=adj[i];x;x&=x-1)
                ball[t][i] |= ball[t-1][__builtin_ctz((unsigned)x)];
        }
        int used=0;
        for(int j=0;j<n-1;++j) {
            int best=-1,score=-1;
            for(int i=0;i<n;++i) if(i!=root && !(used & (1<<i))) {
                int s=((pop(adj[i]&used)*16+pop(ball[2][i]&used))*16+
                       pop(ball[3][i]&used))*4+pop(adj[i]);
                if(s>score) { score=s; best=i; }
            }
            ord[j]=best; used |= 1<<best;
        }
        dfs(0);
        cout.write(reinterpret_cast<const char*>(rec),sizeof(rec));
    }
}
"""
with tempfile.TemporaryDirectory(dir=".") as tmp:
    cc = Path(tmp)/"enumerate.cpp"
    exe = cc.with_suffix("").resolve()
    cc.write_text(src)
    subprocess.run(["g++","-std=c++17","-O3",str(cc),"-o",str(exe)],check=True)
    raw = subprocess.run([str(exe)],input=("\n".join(jobs)+"\n").encode(),
                         stdout=subprocess.PIPE,check=True).stdout

data = np.frombuffer(raw, dtype=np.uint64).reshape(len(jobs),79)
def signature_bits(row):
    return sum(int(w) << (64*i) for i,w in enumerate(row[2:]))
sets = [signature_bits(row) for row in data]
assert all(s.bit_length() <= 17**3 for s in sets)
assert all(int(row[1]) % 2 == 0 for row in data)

# Independent direct check of full signature sets on every order-4 and order-6 job.
for j,(h,r) in enumerate(index):
    n,edges,_ = bases[h]
    if n > 6:
        break
    g = nx.Graph(edges)
    ports = sorted(g[r])
    g.remove_node(r)
    vs = sorted(g)
    ds = dict(nx.all_pairs_shortest_path_length(g))
    radii = [1,1,2,3]
    checks = [(i,k,ds[a][b]) for i,a in enumerate(vs) for k,b in enumerate(vs[:i])]
    bits = count = 0
    for col in it.product(range(4),repeat=len(vs)):
        if any(col[i]==col[k] and d<=radii[col[i]] for i,k,d in checks):
            continue
        count += 1
        t = 0
        for p in ports:
            pr = tuple(min([s]+[ds[p][v] for v,c in zip(vs,col) if c==a])
                       for a,s in enumerate(radii))
            t = t*17 + profiles.index(pr)
        bits |= 1<<t
    assert (bits,count) == (sets[j],int(data[j,1]))

with tempfile.NamedTemporaryFile(dir=".",prefix="threecut_profiles_",suffix=".npz",
                                 delete=False) as f:
    np.savez_compressed(f,index=np.array(index,dtype=np.int32),data=data)
    print("Profiles file:",f.name)
for n in range(4,15,2):
    ix = [i for i,(h,r) in enumerate(index) if bases[h][0]==n]
    sizes = [sets[i].bit_count() for i in ix]
    print("order, orbits, labelled colourings, min/max signature count:",
          n,len(ix),sum(int(data[i,1]) for i in ix),min(sizes),max(sizes))
types = {(int(row[0]),s) for row,s in zip(data,sets)}
print("Distinct ordered (port adjacency, joint signature set) types:",len(types))
print("Type counts by port adjacency mask:",sorted(Counter(m for m,s in types).items()))
```
