```python
from pathlib import Path
import gzip, json, shutil, subprocess, time
from itertools import combinations, product
from collections import Counter
import networkx as nx

W = Path("/tmp/three-port-packing-f8marx6k")
with gzip.open(W/"roots.json.gz", "rt") as f:
    roots = json.load(f)

# Profile indices 0..16: first the port colour, then the capped
# distances to A and B in increasing lexicographic order.
common = """
from itertools import product, permutations
R = (1,1,2,3)
P = []
for c in range(4):
    for a,b in product([0] if c==2 else [1,2], [0] if c==3 else [1,2,3]):
        P.append((int(c!=0),int(c!=1),a,b))
assert len(P)==17
def triple_id(t):
    x,y,z=t
    return (17*x+y)*17+z
def decode(i):
    return i//289,(i//17)%17,i%17
PERMS=list(permutations(range(3)))
def seam(x,y):
    return all(a+1+b>r for a,b,r in zip(P[x],P[y],R))
"""
(W/"profiles.py").write_text(common)
exec(common)

# Enumerate all B, then all disjoint A, using distances in the lobe.
# For every bipartite residual, only flip components that contain a port:
# the other component orientations have no effect on a port profile.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
using namespace std;
using M=uint32_t;
int n,p[3];
M allv,nb[32],near2[32],near3[32];
array<unsigned char,615> tab;
M low(M s){return s&-s;}
int idx(M s){return __builtin_ctz(s);}
M next_to(M s){
  M m=0;
  while(s){M v=low(s);s-=v;m|=nb[idx(v)];}
  return m;
}
int profile(int c,int a,int b){
  if(c<2)return c*6+(a-1)*3+b-1;
  return c==2 ? 12+b-1 : 15+a-1;
}
void residual(M A,M B){
  M U=allv&~(A|B), unseen=U, sides=0, flips[3];
  int nf=0, aa[3],bb[3];
  M ports=(1u<<p[0])|(1u<<p[1])|(1u<<p[2]);
  while(unseen){
    M front=low(unseen), comp=0, side=0;
    bool odd=false;
    while(front){
      M adj=next_to(front);
      if(adj&front)return;
      if(odd)side|=front;
      comp|=front;
      front=adj&U&~comp;
      odd=!odd;
    }
    unseen&=~comp;
    sides|=side;
    if(comp&ports)flips[nf++]=comp&ports;
  }
  for(int j=0;j<3;j++){
    int v=p[j]; M bit=1u<<v;
    aa[j]=(A&bit)?0:((A&nb[v])?1:2);
    bb[j]=(B&bit)?0:((B&nb[v])?1:((B&near2[v])?2:3));
  }
  for(int mask=0;mask<(1<<nf);mask++){
    M ones=sides;
    for(int j=0;j<nf;j++)if(mask&(1<<j))ones^=flips[j];
    int k=0;
    for(int j=0;j<3;j++){
      int c=aa[j]==0?2:(bb[j]==0?3:int((ones>>p[j])&1u));
      k=k*17+profile(c,aa[j],bb[j]);
    }
    tab[k>>3]|=1u<<(k&7);
  }
}
void asets(M A,M avail,M B){
  residual(A,B);
  while(avail){
    M v=low(avail);avail-=v;
    asets(A|v,avail&~near2[idx(v)],B);
  }
}
void bsets(M B,M avail){
  asets(0,allv&~B,B);
  while(avail){
    M v=low(avail);avail-=v;
    bsets(B|v,avail&~near3[idx(v)]);
  }
}
int main(){
  ios::sync_with_stdio(false);cin.tie(nullptr);
  while(cin>>n>>p[0]>>p[1]>>p[2]){
    assert(0<n&&n<=31);
    allv=(1u<<n)-1;
    for(int i=0;i<n;i++)cin>>nb[i];
    for(int i=0;i<n;i++){
      near2[i]=nb[i]|next_to(nb[i])|(1u<<i);
      near3[i]=near2[i]|next_to(near2[i]);
    }
    tab.fill(0);bsets(0,allv);
    cout.write(reinterpret_cast<const char*>(tab.data()),tab.size());
  }
}
"""
(W/"tables.cpp").write_text(src)
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc, "No C++ compiler found"
subprocess.run([cc,"-std=c++17","-O3",str(W/"tables.cpp"),"-o",str(W/"tables")],check=True)

meta, lines = [], []
for code, reps in roots:
    h = nx.from_graph6_bytes(code.encode())
    if len(h)>16:
        continue
    for v,m in reps:
        rem = sorted(set(h)-{v})
        ix = {u:i for i,u in enumerate(rem)}
        pp = sorted(h[v])
        adj = [sum(1<<ix[y] for y in h[x] if y!=v) for x in rem]
        lines.append(" ".join(map(str,[len(rem),*(ix[u] for u in pp),*adj])))
        meta.append([code,v,m])
start=time.monotonic()
raw = subprocess.run([str(W/"tables")],input=("\n".join(lines)+"\n").encode(),
                     stdout=subprocess.PIPE,check=True,timeout=185).stdout
assert len(raw)==615*len(meta)
tabs=[int.from_bytes(raw[i:i+615],"little") for i in range(0,len(raw),615)]
assert all(t and t.bit_length()<=17**3 for t in tabs)
(W/"small.raw").write_bytes(raw)
(W/"small-meta.json").write_text(json.dumps(meta,separators=(",",":")))
print("table seconds",round(time.monotonic()-start,2),"root orbits",len(tabs),
      "distinct sorted-port tables",len(set(tabs)))
for n in sorted(set(ord(x[0][0])-63 for x in meta)):
    sizes=[t.bit_count() for t,x in zip(tabs,meta) if ord(x[0][0])-63==n]
    print("order",n,"roots",len(sizes),"min/max attainable triples",min(sizes),max(sizes))

# Independent direct-colouring cross-check on the Petersen deletion.
for j,(code,v,m) in enumerate(meta):
    if ord(code[0])-63!=10:
        continue
    h=nx.from_graph6_bytes(code.encode())
    if not nx.is_isomorphic(h,nx.petersen_graph()):
        continue
    ps=sorted(h[v])
    h.remove_node(v)
    order=sorted(h)
    D=dict(nx.all_pairs_shortest_path_length(h))
    earlier={u:[(order.index(z),D[u][z]) for z in order if z<u] for u in order}
    t=0
    for cols in product(range(4),repeat=len(order)):
        if any(cols[i]==cols[k] and d<=R[cols[i]]
               for i,u in enumerate(order) for k,d in earlier[u]):
            continue
        row=[]
        for u in ps:
            row.append(P.index(tuple(min([r]+[D[u][z] for z,c2 in zip(order,cols) if c2==c])
                                     for c,r in enumerate(R))))
        t|=1<<triple_id(row)
    assert t==tabs[j]
    print("independent Petersen-minus-vertex exact-table match:",t.bit_count(),"triples")
    break
else:
    raise AssertionError("missing Petersen deletion")
```
