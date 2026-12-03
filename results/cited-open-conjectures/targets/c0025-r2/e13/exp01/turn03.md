```python
from pathlib import Path
import tempfile, subprocess, shutil, time
from collections import deque, Counter
import numpy as np

start = time.monotonic()
srcfile = next(Path.cwd().glob("fi22_exact_*.npz"))
data = np.load(srcfile)
P, Q = data["P"], data["Q"]
work = Path(tempfile.mkdtemp(prefix="fi22_classes_", dir=Path.cwd()))
print("work:", work.name, flush=True)

# The closed commuting neighbourhood of x consists of the transpositions
# fixed by x. Transport it equivariantly to obtain class invariants on 3510 points.
n = P.shape[1]
graph = np.zeros((n, n), dtype=np.uint8)
root = 351
graph[root] = (P[-1] == np.arange(n))
seen = {root}
queue = deque([root])
while queue:
    i = queue.popleft()
    for g in P:
        j = int(g[i])
        if j not in seen:
            graph[j, g] = graph[i]
            seen.add(j)
            queue.append(j)
assert len(seen) == n and np.array_equal(graph, graph.T)
assert np.all(graph.sum(axis=1) == 694)
for g in P:
    assert np.array_equal(graph[np.ix_(g, g)], graph)
np.save(work/"graph.npy", graph)

# Sample to discover representatives only. The later certificate must use
# exact conjugacy/centralizer tests and an exhausted class equation.
cpp = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <fstream>
#include <map>
#include <vector>
#include <string>
using namespace std;
using U=uint16_t;
using Perm=vector<U>;
uint32_t state_=0x865b2143u;
uint32_t rnd(){state_^=state_<<13;state_^=state_>>17;state_^=state_<<5;return state_;}
void mul(Perm &z,const Perm &a,const Perm &b){for(size_t i=0;i<z.size();i++) z[i]=a[b[i]];}
void put(ofstream &f,int v){int32_t w=v;f.write((char*)&w,4);}
int main(int argc,char **argv){
  string base=argv[1];int m=stoi(argv[2]),n=3510,q=14080,N=n+q;
  int trials=stoi(argv[3]),cap=stoi(argv[4]); bool subgroup=(m==8);
  ifstream inp(base+".gens",ios::binary);
  vector<Perm> gens(m,Perm(N));
  for(auto &g:gens)inp.read((char*)g.data(),2*N);
  if(!inp)return 1;
  ofstream rec(base+".reps",ios::binary),slp(base+".slp",ios::binary);
  vector<Perm> pool(64,Perm(N));
  vector<int> ids(64);
  int seq=m;
  auto logmul=[&](int a,int b){put(slp,a);put(slp,b);return seq++;};
  Perm tmp(N);
  for(int j=0;j<64;j++){
    int k=rnd()%m;pool[j]=gens[k];ids[j]=k;
    for(int t=0;t<70;t++){
      k=rnd()%m;mul(tmp,pool[j],gens[k]);pool[j].swap(tmp);ids[j]=logmul(ids[j],k);
    }
  }
  map<vector<int>,int> counts,labels;
  vector<int> marks(N,-1),clen(N),cyc;
  for(int it=0;it<trials;it++){
    int dest=rnd()%64, a=rnd()%64, b=rnd()%64;while(b==a)b=rnd()%64;
    mul(tmp,pool[a],pool[b]);int id=logmul(ids[a],ids[b]);
    pool[dest].swap(tmp);ids[dest]=id;
    const auto &p=pool[dest];
    int hist[3][256]={},ord=1;
    for(int j=0;j<N;j++)if(marks[j]!=it){
      int t=j,len=0;
      do{marks[t]=it;len++;t=p[t];}while(t!=j);
      if(len>=256)return 2;
      hist[j<n?0:1][len]++;if(subgroup && j<351)hist[2][len]++;
      ord=lcm(ord,len);if(ord>=256)return 3;
    }
    for(int e=1;e<=ord;e++)if(ord%e==0){
      vector<int> sig;
      for(int k=0;k<(subgroup?3:2);k++){
        int h[256]={};for(int l=1;l<=ord;l++)if(hist[k][l]){
          int d=gcd(l,e);h[l/d]+=hist[k][l]*d;
        }
        for(int l=1;l<=ord/e;l++)if(h[l]){sig.push_back(l);sig.push_back(h[l]);}
        sig.push_back(0);
      }
      int &count=counts[sig];if(count++>=cap)continue;
      if(!labels.count(sig)){int ix=labels.size();labels[sig]=ix;}
      put(rec,labels[sig]);put(rec,id);put(rec,e);put(rec,ord/e);
      Perm v(N);
      for(int j=0;j<N;j++)if(marks[j]==it){
        cyc.clear();int u=j;do{
          marks[u]=-1;cyc.push_back(u);u=p[u];
        }while(u!=j);
        for(int t=0,L=cyc.size();t<L;t++)v[cyc[t]]=cyc[(t+e)%L];
      }
      fill(marks.begin(),marks.end(),it);
      rec.write((char*)v.data(),2*N);
    }
  }
  cout << labels.size()<<" cycle signatures\n";
}
'''
compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert compiler, "no C++ compiler for cycle census"
(work/"census.cc").write_text(cpp)
subprocess.run([compiler, "-O3", "-std=c++17", str(work/"census.cc"), "-o",
                str(work/"census")], check=True)

for name, m in [("H",8), ("G",9)]:
    gens = np.concatenate((P[:m], Q[:m].astype(np.int32)+n),axis=1).astype(np.uint16)
    prefix = work/name
    gens.tofile(str(prefix)+".gens")
    run = subprocess.run([str((work/"census").resolve()), str(prefix), str(m),
                          "30000", "12"], check=True, capture_output=True, text=True)
    N = gens.shape[1]
    dtype = np.dtype([("bucket","<i4"),("node","<i4"),("exp","<i4"),("order","<i4"),
                      ("perm","<u2",(N,))])
    reps = np.memmap(str(prefix)+".reps", mode="r", dtype=dtype)
    first = {int(r["bucket"]):r for r in reps}
    orders = Counter(int(r["order"]) for r in first.values())
    zeros = Counter(int(r["order"]) for r in first.values()
                    if not np.any(r["perm"][n:]==np.arange(n,N)))
    print(name,run.stdout.strip(),"buckets by order:",sorted(orders.items()),
          "zero buckets by order:",sorted(zeros.items()),flush=True)
print("elapsed:",round(time.monotonic()-start,1),flush=True)
```
