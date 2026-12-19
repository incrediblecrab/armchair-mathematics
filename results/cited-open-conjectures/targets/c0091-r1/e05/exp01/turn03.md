```python
import itertools as I, json, subprocess, tempfile
from pathlib import Path
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

def kernels():
    layer = [((0,1),)*3, ((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        yield n,layer
        if n==8: break
        buckets=defaultdict(list); nxt=[]
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E))
            G=nx.Graph()
            for (a,b),m in Counter(E).items(): G.add_edge(a,b,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda x,y:x['m']==y['m']) for H in buckets[k]): return
            nxt.append(E); buckets[k].append(G)
        for E in layer:
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=nxt

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    for n,layer in kernels():
        for E in layer:
            M=Counter(E); B=sorted(M); G=nx.Graph()
            for (a,b),m in M.items(): G.add_edge(a,b,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges

def patterns(s=()):
    if len(s)==8:
        yield s; return
    for a in range(min(5,max(s,default=-1)+2)):
        if len(s)<4 or a!=s[len(s)-4]: yield from patterns(s+(a,))
P=list(patterns()); F=list(fragments())
print("fragment census",sorted(Counter(n for n,_ in F).items()),flush=True)
inp=[str(len(P)),*(" ".join(map(str,p)) for p in P),str(len(F))]
for n,E in F:
    inp.append(" ".join(map(str,[n,len(E),*(x for e in E for x in e)])))

cpp=r'''
#include <algorithm>
#include <cassert>
#include <cstdio>
#include <unordered_set>
#include <vector>
using namespace std;
int id[390625],raw[390625],np,n,q,c[16],posi[16];
vector<int> g[16],ear[16],ord;
vector<pair<int,int>> ck[16];
vector<unsigned char> row;
unordered_set<unsigned> memo;
void dfs(int i,int used){
 if(i==n){
  int own=0,m[4];
  for(int j=0;j<4;j++){
   int v=n-4+j,a=c[g[v][0]],b=c[g[v][1]];
   own=5*own+c[v]; m[j]=a==b?((1<<q)-1)&~((1<<a)|(1<<c[v])):(1<<a)|(1<<b);
  }
  unsigned k=own; for(int x:m)k=(k<<5)|x;
  if(!memo.insert(k).second)return;
  for(int a=m[0];a;a&=a-1)for(int b=m[1];b;b&=b-1)
  for(int d=m[2];d;d&=d-1)for(int e=m[3];e;e&=e-1){
   int h=(((own*5+__builtin_ctz(a))*5+__builtin_ctz(b))*5+__builtin_ctz(d))*5+__builtin_ctz(e);
   assert(raw[h]>=0);row[raw[h]]=1;
  }
  return;
 }
 int v=ord[i],m=(1<<min(q,used+1))-1;
 for(int u:ear[v])m&=~(1<<c[u]);
 for(auto [u,w]:ck[v])m&=c[u]==c[w]?~(1<<c[u]):(1<<c[u])|(1<<c[w]);
 while(m){int a=__builtin_ctz(m);m&=m-1;c[v]=a;dfs(i+1,max(used,a+1));}
}
int main(){
 assert(scanf("%d",&np)==1);fill(id,id+390625,-1);
 for(int j=0;j<np;j++){int k=0,a;for(int i=0;i<8;i++){scanf("%d",&a);k=5*k+a;}id[k]=j;}
 for(int k=0;k<390625;k++){
  int x=k,d[8],l[5]={-1,-1,-1,-1,-1},s=0,h=0;
  for(int j=7;j>=0;j--){d[j]=x%5;x/=5;}
  for(int a:d){if(l[a]<0)l[a]=s++;h=5*h+l[a];}raw[k]=id[h];
 }
 int nf;scanf("%d",&nf);
 while(nf--){
  int ne;scanf("%d%d",&n,&ne);ord.clear();fill(posi,posi+n,-1);
  for(int i=0;i<n;i++){g[i].clear();ear[i].clear();ck[i].clear();}
  for(int i=0,a,b;i<ne;i++){scanf("%d%d",&a,&b);g[a].push_back(b);g[b].push_back(a);}
  for(int v=n-4;v<n;v++){assert(g[v].size()==2);posi[v]=ord.size();ord.push_back(v);}
  while((int)ord.size()<n){
   int best=-1,score=-1;
   for(int v=0;v<n;v++)if(posi[v]<0){
    int s=0;for(int u:g[v]){
     s+=3*(posi[u]>=0);
     if(g[u].size()==3){int h=0;for(int w:g[u])h+=(posi[w]>=0);s+=h==2?5:h;}
    }
    if(s>score){best=v;score=s;}
   }
   posi[best]=ord.size();ord.push_back(best);
  }
  for(int v=0;v<n;v++){
   for(int u:g[v])if(posi[u]<posi[v])ear[v].push_back(u);
   if(g[v].size()==3){auto t=g[v];sort(t.begin(),t.end(),[](int a,int b){return posi[a]<posi[b];});ck[t[2]].push_back({t[0],t[1]});}
  }
  for(q=4;q<=5;q++){memo.clear();row.assign(np,0);dfs(0,0);fwrite(row.data(),1,np,stdout);}
 }
}
'''
with tempfile.TemporaryDirectory() as d:
    w=Path(d); (w/"t.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17",str(w/"t.cpp"),"-o",str(w/"t")],check=True)
    data=subprocess.run([str(w/"t")],input=("\n".join(inp)+"\n").encode(),
                        stdout=subprocess.PIPE,check=True).stdout
A=np.frombuffer(data,np.uint8).reshape(len(F),2,len(P))
assert np.all(A[:,0]<=A[:,1])
square=np.array([all(p[i]!=p[(i+1)%4] and len({p[(i-1)%4],p[(i+1)%4],p[i+4]})==2
                     for i in range(4)) for p in P])
for j,q in enumerate([4,5]):
    elig=np.array([max(p)<q for p in P]); S=A[:,j].sum(1)
    assert np.array_equal(A[0,j],square & elig)
    mono=np.array([len(set(p[:4]))==1 for p in P])
    print("q, universe, nonempty, square, smallest-positive, largest, all-equal-forcers",
          q,int(elig.sum()),int((S>0).sum()),int(S[0]),int(min(S[S>0])),int(max(S)),
          np.flatnonzero((S>0)&(~A[:,j,~mono].any(1))).tolist(),flush=True)
print("locally 5-only",np.flatnonzero(A[:,1].any(1)&~A[:,0].any(1)).tolist(),flush=True)

def canon(p):
    d={}; return tuple(d.setdefault(x,len(d)) for x in p)
P4=[p for p in P if max(p)<4]; ids={p:i for i,p in enumerate(P4)}
T=A[:,0,np.array([max(p)<4 for p in P])]
perm=np.array([[ids[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))]
                for p in P4] for r in I.permutations(range(4))])
def orbit(i):
    return {int.from_bytes(b,"little") for b in np.packbits(T[i][perm],axis=1,bitorder="little")}
def g6(i):
    n,E=F[i]; h=nx.Graph(); h.add_nodes_from(range(n)); h.add_edges_from(E)
    return nx.to_graph6_bytes(h,header=False).decode().strip()

def common_closure(bits):
    if not bits: return None
    reps=[]; tables=[defaultdict(list) for _ in range(5)]
    for j,p in enumerate(P4):
        if not (bits>>j)&1: continue
        def pairs(s): return tuple(4*s[i]+s[4+i] for i in range(4))
        reps.append(pairs(p))
        for f in I.permutations(range(4),max(p)+1):
            r=pairs(tuple(f[a] for a in p))
            for i in range(1,5): tables[i][r[:i]].append(r)
    def extend(rows):
        v=len(rows)
        if v==5: return rows
        pre=[]
        for u in range(v):
            a,b=divmod(rows[u][v-1],4); pre.append(4*b+a)
        for r in (reps if not v else tables[v][tuple(pre)]):
            ans=extend(rows+[r])
            if ans is not None: return ans
    return extend([])

plant=A[:,1,P.index((0,0,0,0,1,2,3,4))].astype(bool)
for title,mask in [('monochromatic K5 plant',plant),('all nonempty',A[:,0].any(1))]:
    bysize=sorted(map(int,np.flatnonzero(mask)),key=lambda i:(int(T[i].sum()),i))
    minimum=[]; base=[]; sizes=[]; met=(1<<len(P4))-1; distinct=set()
    for i in bysize:
        orb=orbit(i); r=next(iter(orb))
        if r in distinct: continue
        distinct.update(orb)
        for x in orb: met &= x
        if any((m&r)==m for m in minimum): continue
        minimum.extend(orb);base.append(i);sizes.append(r.bit_count())
    print(title,"fragment count",len(bysize),"distinct ordered relations",len(distinct),
          "minimal ordered",len(minimum),"inequivalent minimal",len(base),
          "intersection size",met.bit_count(),"common K5 closure (edge pair encoded 4*own+other)",
          common_closure(met),flush=True)
    print("minimal size histogram",sorted(Counter(sizes).items()),flush=True)
    print("minimal representatives graph6 (ports are last four vertices)",
          [g6(i) for i in base[:160]],"truncated?",len(base)>160,flush=True)
```
