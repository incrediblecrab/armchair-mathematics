```python
import itertools
import shutil
import subprocess
import tempfile
from collections import Counter, defaultdict
from pathlib import Path

import networkx as nx

# Read the printed witnesses independently of both the generator and its checker.
examples = [
    (14, "XFaBA?GB?E?G?G?K?@_?G??_?B??@_??_??H??B???E???FH???",
     "2c3c36 2c3c36 8f0f07 70f0f8 83c3c1 83c3c1 500008 500008"),
    (13, "XFaAA?_G?O@_?_?o?C?@_?Q??CG?c??ACC?_??CG?@?_?OG?A@?",
     "86e407 86e407 d48cc5 2a03f8 290378 217238 591902 501880"),
    (12, "XFaAA?_G?O@?@@??_Q?C??GO?OGA???WC?_C??K??OC?_G??OC?",
     "48a3b8 48a3b8 ea11d8 6ec07 954c07 955407 310a60 221040"),
    (11, "XFaAA?_??O?@@@?G_O??@?OC?GGC?_?`?@?C@?O@?_?@?_??K??",
     "28bf8 28bf8 6a91d8 b55607 b55407 956407 482820 482000"),
    (10, "XFaAA??GG?@@?@@G_A?C@@??@G?OO?@??_?@??G?C??_?P??OC?",
     "2896b8 2896b8 3126d8 478907 475107 ce6807 904960 902040"),
    (14, "XFaAA?GB?E?G?G?K?@_?G??_?B??@_??o??B??BHG??CO?????B",
     "d0f098 d0f098 c70f03 70f07 2c0f07 2870f4 138068 280060"),
]
for n, g6, sms in examples:
    try:
        G = nx.from_graph6_bytes(g6.encode())
        u, v = sorted(G[24])
        H = G.subgraph(range(24))
        assert len(G) == 25 and nx.check_planarity(G)[0] and not any(nx.triangles(G).values())
        assert Counter(dict(G.degree()).values()) == {3: 2*n-4, 2: 29-2*n}
        masks = [int(s, 16) for s in sms.split()]
        sets = [{i for i in range(24) if m >> i & 1} for m in masks]
        assert all(H.subgraph(s).number_of_edges() == 0 for s in sets)
        assert all(sum(i in s for s in sets) == 3 for i in H)
        joint = sum({u, v} <= s for s in sets)
        paths = [[u,a,b,v] for a in H[u] for b in H[v] if H.has_edge(a,b)]
        assert joint == (2 if paths else 3)
        missed = [j for j,s in enumerate(sets) if s.isdisjoint([u,v])]
        for j in missed[:3]:
            sets[j].add(24)
        assert all(G.subgraph(s).number_of_edges() == 0 for s in sets)
        assert all(sum(i in s for s in sets) == 3 for i in G)
        print("verified dual", n, "terminals", (u,v), "joint", joint, "/8",
              "availability", len(missed), "/8", "upper-bound path", paths[:1],
              flush=True)
    except (AssertionError, ValueError, nx.NetworkXException) as exc:
        print("WITNESS DISCREPANCY", n, g6, type(exc).__name__, str(exc), flush=True)

# Independent census audit. Rather than extending marked edge subsets and
# discarding noncanonical ones, count consistent assignments of FACE patterns.
# Burnside counts orbits by averaging fixed-assignment counts. On each edge
# orbit, the subdivision multiplicity is a single ternary variable.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Pattern { U oldval,newval; int weight; };
int main(){
 int n,e,k;
 while(cin>>n>>e>>k){
  vector<vector<int>> face(n);
  for(auto &f:face){int d;cin>>d;f.resize(d);for(int &x:f)cin>>x;}
  int ng;cin>>ng;long long total=0,idcount=-1;
  for(int aut=0;aut<ng;aut++){
   vector<int> p(e),orb(e,-1),size;for(auto &x:p)cin>>x;
   for(int i=0;i<e;i++)if(orb[i]<0){
    int a=i,len=0,c=size.size();do{orb[a]=c;len++;a=p[a];}while(a!=i);size.push_back(len);
   }
   vector<U> scope(n);
   for(int i=0;i<n;i++)for(int x:face[i])scope[i]|=U(3)<<(2*orb[x]);
   vector<int> order;unsigned unused=(1u<<n)-1;U known=0;
   while(unused){
    int best=-1,bw=1000,bd=1000;
    for(int i=0;i<n;i++)if(unused>>i&1){
     U after=0;for(int j=0;j<n;j++)if(j!=i&&(unused>>j&1))after|=scope[j];
     int w=__builtin_popcountll((known|scope[i])&after),d=__builtin_popcountll(scope[i]&~known);
     if(w<bw||(w==bw&&d<bd)){best=i;bw=w;bd=d;}
    }
    unused^=1u<<best;order.push_back(best);known|=scope[best];
   }
   known=0;
   // At most 27 edge orbits for the dual orders being audited.
   unordered_map<U,long long> dp{{0,1}};
   const U digits=(U(1)<<56)-1;
   for(int j=0;j<n;j++){
    int i=order[j],d=face[i].size();U old=scope[i]&known,future=0;
    for(int t=j+1;t<n;t++)future|=scope[order[t]];
    vector<Pattern> choices;
    auto add=[&](const vector<int>&v){
     U mask=0,assigned=0;int wt=0;
     for(int q=0;q<d;q++){
      int o=orb[face[i][q]],shift=2*o;U digit=U(3)<<shift;
      if(assigned&digit){if(((mask>>shift)&3)!=U(v[q]))return;}
      else {assigned|=digit;mask|=U(v[q])<<shift;if(!(digit&known))wt+=size[o]*v[q];}
     }
     choices.push_back({mask&old,mask,wt});
    };
    vector<int> z(d);
    if(d!=3)add(z); // no unsubdivided primal triangular face
    for(int q=0;q<d;q++){
     for(int x:{1,2}){z[q]=x;add(z);z[q]=0;}
     z[q]=z[(q+1)%d]=1;add(z);z[q]=z[(q+1)%d]=0;
    }
    if(d==3){fill(z.begin(),z.end(),1);add(z);}
    unordered_map<U,long long> next;
    for(auto [key,num]:dp){
     U v=key&digits;int wt=key>>56;
     for(auto pat:choices)if((v&old)==pat.oldval&&wt+pat.weight<=k){
      U out=((v|pat.newval)&future)|(U(wt+pat.weight)<<56);next[out]+=num;
     }
    }
    known|=scope[i];dp.swap(next);
   }
   long long fixed=dp[U(k)<<56];total+=fixed;
   if(int(size.size())==e)idcount=fixed;
  }
  if(total%ng||idcount<0)throw runtime_error("Burnside");
  cout<<n<<" "<<total/ng<<" "<<idcount<<"\n";
 }
}
'''

def triangulations(n):
    T = nx.complete_graph(4)
    for v in range(4, n):
        T.add_edges_from((v,u) for u in (0,1,v-1))
    seen = defaultdict(list)
    todo = []
    def add(G):
        k = nx.weisfeiler_lehman_graph_hash(G)
        if not any(nx.is_isomorphic(G,F) for F in seen[k]):
            seen[k].append(G)
            todo.append(G)
    add(T)
    while todo:
        G = todo.pop()
        ok,E = nx.check_planarity(G)
        assert ok
        yield G,E
        for a,b in G.edges():
            c = E[a][b]["cw"]
            d = E[a][b]["ccw"]
            if not G.has_edge(c,d):
                H=G.copy()
                H.remove_edge(a,b)
                H.add_edge(c,d)
                add(H)

with tempfile.TemporaryDirectory(prefix="face-audit-") as tmp:
    wd=Path(tmp)
    (wd/"audit.cc").write_text(cpp)
    subprocess.run([shutil.which("c++") or "g++","-O3","-std=c++17","audit.cc","-o","audit"],
                   cwd=wd,check=True)
    with (wd/"input").open("w") as file:
        for n in (9,10):
            for G,E in triangulations(n):
                e = {frozenset(ab):i for i,ab in enumerate(G.edges())}
                print(n,len(e),29-2*n,file=file)
                for a in G:
                    ids=[e[frozenset((a,b))] for b in E.neighbors_cw_order(a)]
                    print(len(ids),*ids,file=file)
                perms=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
                print(len(perms),file=file)
                for p in perms:
                    print(*(e[frozenset((p[a],p[b]))] for a,b in G.edges()),file=file)
    with (wd/"input").open() as file:
        lines=subprocess.run(["./audit"],cwd=wd,stdin=file,check=True,capture_output=True,
                             text=True,timeout=140).stdout.splitlines()
    for n in (9,10):
        rows=[list(map(int,l.split())) for l in lines if int(l.split()[0])==n]
        print("Burnside audit dual",n,"kernels",len(rows),"classes",sum(r[1] for r in rows),
              "assignments before symmetry",sum(r[2] for r in rows),flush=True)

counts=[(29416,130631),(5173543,13331520),(14282676,31379203),(2904958,5567923),(56422,82485)]
print("prior census totals (joint 1/4, joint 3/8, all):",
      sum(a for a,b in counts),sum(b for a,b in counts),sum(a+b for a,b in counts))
```
