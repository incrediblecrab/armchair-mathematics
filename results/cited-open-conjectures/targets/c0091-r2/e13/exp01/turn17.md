```python
# Move to the next balanced cut size: seven distinct ports on each
# connected 13-vertex shore. Allow arbitrary adjacent ports and bridges
# on the left; on the right require the seven ports to be independent.
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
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
    bins={};nk=0
    for E in sorted(raw):
        G=nx.Graph()
        for (u,v),m in Counter(E).items():G.add_edge(u,v,m=m)
        key=(sum(u==v for u,v in E),tuple(sorted(Counter(E).values())))
        b=bins.setdefault(key,[])
        def gm(H):
            return nx.isomorphism.GraphMatcher(G,H,edge_match=lambda a,b:a["m"]==b["m"])
        if any(gm(H).is_isomorphic() for H in b):continue
        b.append(G);nk+=1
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
            assert w==13 and all(len(set(ns))==len(ns)==(3 if i<6 else 2)
                                 and i not in ns for i,ns in enumerate(A))
            yield A,int(max(d)==1)
    print("connected cubic six-vertex multigraph kernels:",nk,flush=True)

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
struct Sig{array<U,64> row{};bool ind=false;};
int A[13][3],c[13],ord[6];
U Q[7][4],cur;
bool row(int v){
 int m=0,k=0;for(int u:A[v])if(c[u]>=0){m|=1<<c[u];k++;}
 int n=__builtin_popcount((unsigned)m);return n<=2&&(k<3||n==2);
}
void dfs(int at){
 if(cur==~U(0))return;
 if(at==6){
  U w=~U(0);
  for(int j=0;j<7;j++){
   int u=6+j,a=c[A[u][0]],b=c[A[u][1]],h=0;
   for(int t=0;t<2;t++)if(a==b?a!=t+2:(a==t+2||b==t+2))h|=1<<t;
   w&=Q[j][h];
  }
  cur|=w;return;
 }
 int u=ord[at],avail=15;for(int v:A[u])if(c[v]>=0)avail&=~(1<<c[v]);
 for(;avail;avail&=avail-1){
  c[u]=__builtin_ctz((unsigned)avail);
  bool ok=true;for(int v:A[u])if(v<6&&!row(v))ok=false;
  if(ok)dfs(at+1);
 }
 c[u]=-1;
}
int main(){
 for(int j=0;j<7;j++)for(int h=0;h<4;h++)for(int t=0;t<64;t++)
  if(h>>(j?((t>>(j-1))&1):0)&1)Q[j][h]|=U(1)<<t;
 int n;assert(scanf("%d",&n)==1);int nb=(n+63)/64;
 vector<Sig> R(n);
 vector<U> col(4096*nb),nz(nb),ind(nb);
 vector<vector<int>> states(n);
 mt19937 rng(170791);
 int ni=0,empty=0;long long size=0;
 for(int h=0;h<n;h++){
  int o;assert(scanf("%d",&o)==1);ni+=o;R[h].ind=o;
  if(o)ind[h/64]|=U(1)<<(h%64);
  for(int i=0;i<13;i++)for(int j=0;j<(i<6?3:2);j++)assert(scanf("%d",&A[i][j])==1);
  int seen[13]={};fill(seen+6,seen+13,1);fill(c,c+13,-1);
  for(int i=0;i<6;i++){
   int hi=-1;
   for(int u=0;u<6;u++)if(!seen[u]){
    int s=0;for(int v:A[u])s+=seen[v];
    if(s>hi){hi=s;ord[i]=u;}
   }
   seen[ord[i]]=1;
  }
  bool any=false;
  for(int i=0;i<64;i++){
   c[6]=0;for(int j=1;j<7;j++)c[6+j]=((i>>(j-1))&1);
   bool ok=true;
   for(int t=6;t<13;t++)for(int j=0;j<2;j++)if(c[t]==c[A[t][j]])ok=false;
   for(int u=0;u<6;u++)if(!row(u))ok=false;
   cur=0;if(ok)dfs(0);
   R[h].row[i]=cur;any|=cur!=0;
   for(U q=cur;q;q&=q-1){int j=__builtin_ctzll(q),s=64*i+j;
    col[nb*s+h/64]|=U(1)<<(h%64);if(o)states[h].push_back(s);size++;
   }
  }
  if(any)nz[h/64]|=U(1)<<(h%64);
  else {printf("empty %d %d\n",h,o);empty++;}
  shuffle(states[h].begin(),states[h].end(),rng);
 }
 printf("shores %d independent %d nonempty %d binary-state-incidences %lld\n",n,ni,n-empty,size);
 // For a fixed independent right shore and matching, each correctly
 // reversed boundary state covers exactly one bitset of labelled left
 // shores. Count uncovered left shores, retaining independent-left totals.
 vector<int> active(nb),right;
 for(int i=0;i<n;i++)if(R[i].ind)right.push_back(i);
 vector<U> rem(nb);array<int,7> p={0,1,2,3,4,5,6};
 long long bad=0,both=0;int pi=0;
 vector<long long> fail(n);
 do{
  int f[64];for(int i=0;i<64;i++){
   int j=0;for(int k=1;k<7;k++)j|=(((2*i>>p[k])^(2*i>>p[0]))&1)<<(k-1);
   f[i]=j;
  }
  int dest[4096];for(int s=0;s<4096;s++)dest[s]=nb*(64*f[s%64]+f[s/64]);
  for(int h:right){
   rem=nz;iota(active.begin(),active.end(),0);int count=nb;
   for(int s:states[h]){
    auto ptr=&col[dest[s]];int left=0;
    for(int k=0;k<count;k++){int b=active[k];rem[b]&=~ptr[b];
     if(rem[b])active[left++]=b;}
    count=left;if(!left)break;
   }
   for(int k=0;k<count;k++){
    int b=active[k];bad+=__builtin_popcountll(rem[b]);
    both+=__builtin_popcountll(rem[b]&ind[b]);
    for(U q=rem[b];q;q&=q-1)fail[b*64+__builtin_ctzll(q)]++;
   }
  }
  pi++;
 }while(next_permutation(p.begin(),p.end()));
 assert(pi==5040);
 int seen=0;long long maxbad=0;
 for(int h=0;h<n;h++)if(fail[h]){seen++;maxbad=max(maxbad,fail[h]);}
 printf("nonzero-left binary misses %lld; of these independent-left %lld; affected left shores %d max %lld\n",
 bad,both,seen,maxbad);
 printf("ordered choices total %lld binary-compatible %lld zero-left %lld other-misses %lld\n",
        5040LL*n*ni,5040LL*(n-empty)*ni-bad,5040LL*empty*ni,bad);
}
'''
S=list(shores())
with TemporaryDirectory() as td:
    f=Path(td)/"seven.cpp";f.write_text(src);exe=td+"/seven"
    subprocess.run(["g++","-std=c++17","-O3",str(f),"-o",exe],check=True)
    data=str(len(S))+"\n"+"\n".join(str(o)+" "+" ".join(str(v) for ns in A for v in ns) for A,o in S)
    r=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=240)
zeros=[int(line.split()[1]) for line in r.stdout.splitlines() if line.startswith("empty ")]
for line in r.stdout.splitlines():
    if not line.startswith("empty "):print(line,flush=True)
def impossible(A):
    e={p:i+1 for i,p in enumerate(combinations(range(13),2))}
    def x(u,v):return e[tuple(sorted((u,v)))]
    cs=[[-x(u,v)] for u,ns in enumerate(A) for v in ns if u<v]
    for a,b,c in combinations(range(13),3):
        p,q,r=x(a,b),x(a,c),x(b,c);cs.extend([[-p,-q,r],[-p,-r,q],[-q,-r,p]])
    for ns in A[:6]:
        a,b,c=ns;z=[x(a,b),x(b,c),x(c,a)]
        cs.append(z);cs.extend([[-u,-v] for u,v in combinations(z,2)])
    with Solver(name="g4",bootstrap_with=cs) as sat:return not sat.solve()
print("zero binary signatures: unrestrictedly impossible / freely feasible:",
      dict(Counter(impossible(S[h][0]) for h in zeros)))
```
