```python
# Close the balanced seven-cut shard with at least one independent port set.
# A colouring of one shore gives, at port i, a colour p_i and exactly one
# forbidden colour f_i besides p_i for its missing neighbour. Compute the
# 38 right shores' acceptance of every labelled (p_i,f_i) context in parallel.
from collections import Counter
from itertools import combinations_with_replacement, combinations, permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import networkx as nx
from pysat.solvers import Solver

def shores():
    raw=set()
    for T in nx.nonisomorphic_trees(6):
        if max(dict(T.degree()).values())>3:continue
        base=tuple(sorted(tuple(sorted(e)) for e in T.edges))
        stubs=tuple(v for v in range(6) for _ in range(3-T.degree(v)))
        def pair(s,es):
            if not s:
                raw.add(tuple(sorted(base+es)));return
            for j in range(1,len(s)):
                if j==1 or s[j]!=s[j-1]:
                    pair(s[1:j]+s[j+1:],es+((s[0],s[j]),))
        pair(stubs,())
    bins={}
    for E in sorted(raw):
        G=nx.Graph()
        for (u,v),m in Counter(E).items():G.add_edge(u,v,m=m)
        key=(sum(u==v for u,v in E),tuple(sorted(Counter(E).values())))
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
        for extra in combinations_with_replacement(range(9),7):
            d=[0]*9
            for i in extra:d[i]+=1
            shape=tuple(tuple(d[i] for i in ix) for ix in inds)
            if any(tuple(sorted(z))!=z or z.count(0)>1 or (u==v and min(z)<2)
                   for z,(u,v) in zip(shape,groups)):continue
            if shape in seen:continue
            seen.update(tuple(shape[i] for i in p) for p in acts)
            A=[[] for _ in range(13)];w=6
            for i,(u,v) in enumerate(E):
                for _ in range(d[i]):
                    A[u].append(w);A[w].append(u);u=w;w+=1
                A[u].append(v);A[v].append(u)
            yield A,int(max(d)==1)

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
const int SZ=2985984;
using G=array<array<int,3>,13>;
G g;int c[13],ord[13],rid,letter[4][4],P[12],F[12],ren[12][12];
U raw[SZ],tab[SZ],other[SZ],want[5040],full;
array<array<int,7>,5040> perms;
int active[5040],leftp;
vector<array<int,7>> profiles;
vector<G> all;vector<int> rightid;
bool rightmode;
void writeword(int j,int pos,int f[]){
 if(j==7){raw[pos]|=U(1)<<rid;return;}
 int a=c[6+j];for(int p=0;p<4;p++)if(p!=a&&p!=f[j])
  writeword(j+1,12*pos+letter[p][a],f);
}
void leaf(){
 int f[7];array<int,7> prof;
 for(int j=0;j<7;j++){
  int u=6+j,a=c[g[u][0]],b=c[g[u][1]],p=c[u];
  f[j]=a==b?a:(p^a^b);assert(f[j]!=p);
  prof[j]=letter[p][f[j]];
 }
 if(rightmode){
  assert(c[6]==1);
  if(f[0]!=0)writeword(1,0,f);
 }else profiles.push_back(prof);
}
void gen(int i,int hi){
 if(i==13){leaf();return;}
 int v=ord[i],allow=15;
 for(int k=0;k<(v<6?3:2);k++){
  int u=g[v][k];if(c[u]>=0)allow&=~(1<<c[u]);}
 if(rightmode&&v==6)allow&=2;
 if(!rightmode)allow&=(2<<min(3,hi+1))-1;
 for(;allow;allow&=allow-1){
  int a=__builtin_ctz((unsigned)allow);c[v]=a;bool ok=true;
  for(int j=0;j<(v<6?3:2)&&ok;j++){
   int u=g[v][j];if(u>=6)continue;
   int m=0,k=0;for(int t:g[u])if(c[t]>=0){m|=1<<c[t];k++;}
   int z=__builtin_popcount((unsigned)m);if(z>2||(k==3&&z!=2))ok=false;
  }
  if(ok)gen(i+1,max(a,hi));
 }
 c[v]=-1;
}
void init(int h){
 g=all[h];fill(c,c+13,-1);int seen[13]={};
 for(int i=0;i<13;i++){
  int best=-1;
  for(int u=0;u<13;u++)if(!seen[u]){
   int s=0;for(int j=0;j<(u<6?3:2);j++)s+=10*seen[g[u][j]];
   s+=(u<6);if(u==6&&i==0)s+=100;
   if(s>best){best=s;ord[i]=u;}
  }
  seen[ord[i]]=1;
 }
 gen(0,-1);
}
int main(){
 int n;assert(scanf("%d",&n)==1);all.resize(n);
 for(int h=0;h<n;h++){
  int o;assert(scanf("%d",&o)==1);if(o)rightid.push_back(h);
  for(int i=0;i<13;i++)for(int j=0;j<(i<6?3:2);j++)assert(scanf("%d",&all[h][i][j])==1);
 }
 int N=rightid.size();assert(N==38);full=(U(1)<<N)-1;
 int a=0;
 for(int p=0;p<4;p++)for(int f=0;f<4;f++)if(f!=p){
  P[a]=p;F[a]=f;letter[p][f]=a++;}
 for(int j=0;j<12;j++){
  int s[4],t=2;s[P[j]]=0;s[F[j]]=1;
  for(int u=0;u<4;u++)if(u!=P[j]&&u!=F[j])s[u]=t++;
  for(int k=0;k<12;k++)ren[j][k]=letter[s[P[k]]][s[F[k]]];
 }
 rightmode=true;
 for(rid=0;rid<N;rid++)init(rightid[rid]);
 // With first actual pair (exterior,inside) fixed at (0,1), take
 // the OR over the two admissible inside colours at each remaining port.
 for(int stride=1;stride<SZ;stride*=12){
  for(int b=0;b<SZ;b+=12*stride)for(int j=0;j<12;j++){
   int lo=-1,hi=-1;for(int k=0;k<12;k++)if(j!=k&&P[j]==P[k]){
    if(lo<0)lo=k;else hi=k;}
   for(int i=0;i<stride;i++)other[b+j*stride+i]=raw[b+lo*stride+i]|raw[b+hi*stride+i];
  }
  copy(other,other+SZ,raw);
 }
 // Now first *forbidden* pair is (0,1); the actual inside colour can
 // be 2 or 3. Rename the corresponding actual first pair back to (0,1).
 int low=38;long long allctx=0;
 for(int s=0;s<SZ;s++){
  U r=0;
  for(int a:{2,3}){
   const int *tr=ren[letter[0][a]];
   int z=0,m=s;for(int p=1;p<SZ;p*=12){z+=p*tr[m%12];m/=12;}
   r|=raw[z];
  }
  tab[s]=r;low=min(low,__builtin_popcountll(r));allctx+=(r==full);
 }
 printf("first pair normalized: contexts %d all-right-accept %lld minimum accepting shores %d\n",
        SZ,allctx,low);fflush(stdout);
 array<int,7> p={0,1,2,3,4,5,6};int j=0;
 do{perms[j++]=p;}while(next_permutation(p.begin(),p.end()));
 assert(j==5040);
 rightmode=false;mt19937 rng(180227);long long bad=0,examined=0;
 int maxused=0,nempty=0;long long missed[38]={};
 for(int h=0;h<n;h++){
  profiles.clear();init(h);
  sort(profiles.begin(),profiles.end());
  profiles.erase(unique(profiles.begin(),profiles.end()),profiles.end());
  shuffle(profiles.begin(),profiles.end(),rng);
  nempty+=profiles.empty();fill(want,want+5040,full);
  iota(active,active+5040,0);leftp=5040;int used=0;
  for(auto &t:profiles){
   if(!leftp)break;
   int keep=0;used++;
   // The colours of a profile are only renamed simultaneously; all
   // labelled port permutations are accounted for separately.
   for(int i=0;i<leftp;i++){
    int j=active[i];auto &p=perms[j];auto tr=ren[t[p[0]]];int z=0;
    for(int k=1;k<7;k++)z=12*z+tr[t[p[k]]];
    want[j]&=~tab[z];if(want[j])active[keep++]=j;
   }
   leftp=keep;
  }
  maxused=max(maxused,used);examined+=used;
  for(int i=0;i<leftp;i++){int j=active[i];for(U r=want[j];r;r&=r-1){
   int b=__builtin_ctzll(r);if(bad<30)printf("miss %d %d %d\n",h,rightid[b],j);
   missed[b]++;bad++;
  }}
 }
 printf("left free-empty %d profiles tried %lld maximum per shore %d\n",nempty,examined,maxused);
 printf("all labelled joins %lld certified four %lld exact four-reject %lld\n",
        5040LL*n*N,5040LL*n*N-bad,bad);
}
'''
S=list(shores());assert len(S)==3159
with TemporaryDirectory() as td:
    f=Path(td)/"close.cpp";f.write_text(src);exe=td+"/close"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    data=str(len(S))+"\n"+"\n".join(str(o)+" "+" ".join(str(v) for ns in A for v in ns) for A,o in S)
    r=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=246)
print(r.stdout,flush=True)

for line in r.stdout.splitlines():
    if not line.startswith("miss "):continue
    a,b,j=map(int,line.split()[1:]);p=list(permutations(range(7)))[j]
    G=nx.Graph();G.add_nodes_from(range(26))
    for off,h in [(0,a),(13,b)]:
        G.add_edges_from((off+u,off+v) for u,ns in enumerate(S[h][0]) for v in ns)
    G.add_edges_from((6+p[k],19+k) for k in range(7))
    code=nx.to_graph6_bytes(G,header=False).strip().decode()
    def solve(k):
        def x(v,i):return 1+k*v+i
        C=[]
        for v in range(26):
            C.append([x(v,i) for i in range(k)])
            C.extend([[-x(v,i),-x(v,j)] for i,j in combinations(range(k),2)])
            u,s,t=sorted(G[v])
            C.extend([[-x(u,i),-x(s,i),-x(t,i)] for i in range(k)])
            C.extend([[-x(u,i),-x(s,j),-x(t,l)] for i,j,l in permutations(range(k),3)])
        for u,v in sorted(tuple(sorted(e)) for e in G.edges):
            C.extend([[-x(u,i),-x(v,i)] for i in range(k)])
        with Solver(name="g4",bootstrap_with=C,with_proof=(k==4)) as sat:
            if not sat.solve():return None,sat.get_proof() if k==4 else None
            m=set(sat.get_model())
        w=[next(i for i in range(k) if x(v,i) in m) for v in range(26)]
        assert all(w[u]!=w[v] for u,v in G.edges)
        assert all(len({w[u] for u in G[v]})==2 for v in G)
        return w,None
    w,proof=solve(4);assert w is None
    w,_=solve(26)
    print("four-reject",code,"unrestricted witness:",w,flush=True)
    if w is not None:
        print("four-colour DRUP:",proof,flush=True);break
```
