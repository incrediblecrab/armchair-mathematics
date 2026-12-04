```python
# Finish the 192,992,865 unresolved balanced-cut choices from turn 12.
# Use the full four-colour boundary relation, including overlapping palettes.
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
from pysat.solvers import Solver

def shores():
    kernels=set()
    for T in nx.nonisomorphic_trees(8):
        if max(dict(T.degree()).values())>3:continue
        tree=tuple(sorted(tuple(sorted(e)) for e in T.edges))
        stubs=tuple(v for v in range(8) for _ in range(3-T.degree(v)))
        def pair(s,es):
            if not s:
                kernels.add(tuple(sorted(tree+es)));return
            for j in range(1,len(s)):
                if j==1 or s[j]!=s[j-1]:
                    pair(s[1:j]+s[j+1:],es+((s[0],s[j]),))
        pair(stubs,())
    bins={}
    for E in sorted(kernels):
        G=nx.Graph()
        for (u,v),m in Counter(E).items():G.add_edge(u,v,m=m)
        key=(sum(u==v for u,v in E),tuple(sorted(Counter(E).values())),
             tuple(sorted(nx.triangles(G).values())))
        b=bins.setdefault(key,[])
        def gm(H):
            return nx.isomorphism.GraphMatcher(G,H,edge_match=lambda a,b:a["m"]==b["m"])
        if any(gm(H).is_isomorphic() for H in b):continue
        b.append(G)
        groups=tuple(sorted(set(E)))
        inds=[[i for i,e in enumerate(E) if e==g] for g in groups]
        acts={tuple(groups.index(tuple(sorted((p[u],p[v])))) for u,v in groups)
              for p in gm(G).isomorphisms_iter()}
        seen=set()
        for extra in combinations_with_replacement(range(12),5):
            d=[0]*12
            for i in extra:d[i]+=1
            shape=tuple(tuple(d[i] for i in ix) for ix in inds)
            if any(tuple(sorted(z))!=z or z.count(0)>1 or (u==v and min(z)<2)
                   for z,(u,v) in zip(shape,groups)):continue
            if shape in seen:continue
            seen.update(tuple(shape[i] for i in p) for p in acts)
            A=[[] for _ in range(13)];w=8
            for i,(u,v) in enumerate(E):
                for _ in range(d[i]):
                    A[u].append(w);A[w].append(u);u=w;w+=1
                A[u].append(v);A[v].append(u)
            yield A

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t;
using Bits=array<U,4>;
int id[1<<20],A[13][3],c[13],ord[8],pw[]={1,3,9,27,81};
vector<int> states,ps;vector<array<int,243>> outidx;
Bits allow[243],target={~U(0),~U(0),~U(0),(U(1)<<51)-1},got;
int get(int x,int i){return (x>>(2*i))&3;}
int canon(int x,int len){
 int s[4]={-1,-1,-1,-1},n=0,z=0;
 for(int i=0;i<len;i++){int a=get(x,i);if(s[a]<0)s[a]=n++;z|=s[a]<<(2*i);}
 return z;
}
bool okrow(int u){
 int m=0,k=0;for(int v:A[u])if(c[v]>=0){m|=1<<c[v];k++;}
 int t=__builtin_popcount((unsigned)m);return t<=2&&(k<3||t==2);
}
void dfs(int i){
 if(got==target)return;
 if(i==8){
  int word=0;
  for(int j=0;j<5;j++){
   int u=8+j,p=c[u],a=c[A[u][0]],b=c[A[u][1]];
   // Of the three colours other than p, exactly one is impossible.
   int f=(a==b?a:(p^a^b));word+=pw[j]*(f-(f>p));
  }
  for(int k=0;k<4;k++)got[k]|=allow[word][k];
  return;
 }
 int u=ord[i],m=15;
 for(int v:A[u])if(c[v]>=0)m&=~(1<<c[v]);
 for(;m;m&=m-1){
  c[u]=__builtin_ctz((unsigned)m);
  bool ok=true;for(int v:A[u])if(v<8&&!okrow(v))ok=false;
  if(ok)dfs(i+1);
 }
 c[u]=-1;
}
int main(){
 fill(id,id+(1<<20),-1);
 for(int z=0;z<(1<<20);z++){
  bool ok=true;for(int i=0;i<5;i++)if(get(z,i)==get(z,i+5))ok=false;
  if(ok&&canon(z,10)==z){id[z]=states.size();states.push_back(z);}
 }
 int ns=states.size();assert(ns==10376);
 for(int p=0;p<1024;p++)if(canon(p,5)==p){
  ps.push_back(p);array<int,243> dst;
  for(int j=0;j<243;j++){int q=0;
   for(int i=0;i<5;i++){int a=(j/pw[i])%3;q|=(a+(a>=get(p,i)))<<(2*i);}
   dst[j]=id[canon(p|(q<<10),10)];assert(dst[j]>=0);
  }
  outidx.push_back(dst);
 }
 for(int w=0;w<243;w++)for(int j=0;j<243;j++){
  bool ok=true;for(int i=0;i<5;i++)if(w/pw[i]%3==j/pw[i]%3)ok=false;
  if(ok)allow[w][j/64]|=U(1)<<(j%64);
 }
 int n;assert(scanf("%d",&n)==1);int blocks=(n+63)/64;
 vector<vector<int>> acc(n);
 vector<U> cols(ns*blocks),nonempty(blocks);
 mt19937 rng(231175);int empty=0,minsize=ns,maxsize=0;
 for(int h=0;h<n;h++){
  for(int i=0;i<13;i++)for(int j=0;j<(i<8?3:2);j++)assert(scanf("%d",&A[i][j])==1);
  int seen[13]={};fill(seen+8,seen+13,1);fill(c,c+13,-1);
  for(int i=0;i<8;i++){int hi=-1;
   for(int v=0;v<8;v++)if(!seen[v]){int k=0;for(int u:A[v])k+=seen[u];
    if(k>hi){hi=k;ord[i]=v;}}
   seen[ord[i]]=1;
  }
  vector<char> mark(ns);
  for(int t=0;t<(int)ps.size();t++){
   for(int i=0;i<5;i++)c[8+i]=get(ps[t],i);
   bool ok=true;
   for(int i=8;i<13;i++)for(int j=0;j<2;j++)if(c[i]==c[A[i][j]])ok=false;
   for(int i=0;i<8;i++)if(!okrow(i))ok=false;
   if(!ok)continue;
   got={};dfs(0);
   for(int k=0;k<4;k++)for(U b=got[k];b;b&=b-1){
    int j=outidx[t][64*k+__builtin_ctzll(b)];mark[j]=1;
   }
  }
  for(int j=0;j<ns;j++)if(mark[j]){
   acc[h].push_back(j);cols[j*blocks+h/64]|=U(1)<<(h%64);
  }
  if(acc[h].empty()){empty++;printf("empty %d\n",h);}
  else{nonempty[h/64]|=U(1)<<(h%64);int s=acc[h].size();
   minsize=min(minsize,s);maxsize=max(maxsize,s);}
  shuffle(acc[h].begin(),acc[h].end(),rng);
 }
 printf("relations %d states %d empty %d nonempty-size-range %d %d\n",
        n,ns,empty,minsize,maxsize);fflush(stdout);
 // For each oriented right shore, each compatible state certifies every
 // left shore in its incidence column. Stop only when no left shore remains.
 array<int,5> p={0,1,2,3,4};long long bad=0;int pi=0;
 vector<int> dest(ns),active(blocks);vector<U> rem(blocks);
 do{
  for(int j=0;j<ns;j++){
   int z=states[j],rev=0;
   for(int i=0;i<5;i++)rev|=(get(z,5+p[i])<<(2*i))|(get(z,p[i])<<(10+2*i));
   dest[j]=blocks*id[canon(rev,10)];
  }
  for(int h=0;h<n;h++)if(!acc[h].empty()){
   rem=nonempty;iota(active.begin(),active.end(),0);int count=blocks;
   for(int j:acc[h]){const U *col=&cols[dest[j]];int left=0;
    for(int k=0;k<count;k++){int b=active[k];rem[b]&=~col[b];
     if(rem[b])active[left++]=b;}
    count=left;if(!count)break;
   }
   for(int k=0;k<count;k++){int b=active[k];
    if(bad<40)for(U mask=rem[b];mask&&bad<40;mask&=mask-1)
     printf("reject %d %d %d\n",64*b+__builtin_ctzll(mask),h,pi);
    bad+=__builtin_popcountll(rem[b]);
   }
  }
  pi++;
 }while(next_permutation(p.begin(),p.end()));
 printf("nonempty incompatible %lld; compatible %lld; empty input %lld; total %lld\n",
  bad,120LL*(n-empty)*(n-empty)-bad,120LL*empty*(2*n-empty),120LL*n*n);
}
'''
As=list(shores());assert len(As)==6374
with TemporaryDirectory() as td:
    f=Path(td)/"full.cpp";f.write_text(src);exe=td+"/full"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    data=str(len(As))+"\n"+"\n".join(" ".join(str(v) for ns in A for v in ns) for A in As)
    res=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=245)
print(res.stdout,flush=True)

def equality(G,cubic):
    e={p:i+1 for i,p in enumerate(combinations(sorted(G),2))}
    def x(a,b):return e[tuple(sorted((a,b)))]
    cs=[[-x(u,v)] for u,v in G.edges]
    for a,b,c in combinations(sorted(G),3):
        p,q,r=x(a,b),x(b,c),x(a,c)
        cs.extend([[-p,-q,r],[-p,-r,q],[-q,-r,p]])
    for v in cubic:
        a,b,c=G[v];p=[x(a,b),x(b,c),x(c,a)]
        cs.append(p);cs.extend([[-u,-v] for u,v in combinations(p,2)])
    with Solver(name="g4",bootstrap_with=cs) as S:
        if not S.solve():return None
        M=set(S.get_model())
    w=[min([v]+[u for u in G if u<v and x(u,v) in M]) for v in sorted(G)]
    assert all(w[u]!=w[v] for u,v in G.edges)
    assert all(len({w[u] for u in G[v]})==2 for v in cubic)
    return w

def graph(h):
    G=nx.Graph();G.add_nodes_from(range(13))
    G.add_edges_from((u,v) for u,ns in enumerate(As[h]) for v in ns)
    return G
ps=list(permutations(range(5)));empty=0;seen=set()
for line in res.stdout.splitlines():
    t=line.split()
    if t[0]=="empty":
        assert equality(graph(int(t[1])),range(8)) is None;empty+=1
    if t[0]!="reject":continue
    a,b,p=map(int,t[1:])
    G=nx.disjoint_union(graph(a),graph(b))
    G.add_edges_from((8+i,21+ps[p][i]) for i in range(5))
    code=nx.to_graph6_bytes(G,header=False).strip().decode()
    if code in seen:continue
    seen.add(code);w=equality(G,range(26))
    print("full boundary rejection:",code,"unrestricted witness:",w,flush=True)
    if w is None:continue
    def x(v,i):return 1+4*v+i
    C=[]
    for v in range(26):
        C.append([x(v,i) for i in range(4)])
        C.extend([[-x(v,i),-x(v,j)] for i,j in combinations(range(4),2)])
        a,b,c=sorted(G[v])
        C.extend([[-x(a,i),-x(b,i),-x(c,i)] for i in range(4)])
        C.extend([[-x(a,i),-x(b,j),-x(c,k)] for i,j,k in permutations(range(4),3)])
    for a,b in sorted(tuple(sorted(e)) for e in G.edges):
        C.extend([[-x(a,i),-x(b,i)] for i in range(4)])
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as S:
        assert not S.solve()
        print("four-colour DRUP:",S.get_proof(),flush=True)
    break
print("independent unrestricted-UNSAT checks on empty shores:",empty)
```
