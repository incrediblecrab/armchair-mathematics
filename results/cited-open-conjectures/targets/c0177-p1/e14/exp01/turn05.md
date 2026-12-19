```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import networkx as nx
import subprocess, zlib, base64, tempfile

em = nx.algorithms.isomorphism.categorical_edge_match("m", 0)
def kernels(n):
    seen, groups = set(), defaultdict(list)
    for T in nx.nonisomorphic_trees(n):
        if max(dict(T.degree()).values()) > 3: continue
        tree = [tuple(sorted(e)) for e in T.edges()]
        def rec(s, es):
            if s:
                for i in range(1,len(s)):
                    if i==1 or s[i]!=s[i-1]:
                        rec(s[1:i]+s[i+1:], es+[(s[0],s[i])])
                return
            t = tuple(sorted(tree+es))
            if t in seen: return
            seen.add(t)
            G = nx.Graph()
            for (a,b),m in Counter(t).items(): G.add_edge(a,b,m=m)
            h = tuple(sorted((G.has_edge(a,a),tuple(sorted(e["m"] for _,_,e in G.edges(a,data=True)))) for a in G))
            if not any(nx.is_isomorphic(G,F,edge_match=em) for F in groups[h]):
                groups[h].append(G)
        rec([v for v in range(n) for _ in range(3-T.degree(v))],[])
    return [G for L in groups.values() for G in L]

def census():
    yield 5,list(nx.cycle_graph(5).edges())
    for n in (2,4,6,8):
        for G in kernels(n):
            pairs=sorted(tuple(sorted(e)) for e in G.edges())
            mult=[G[a][b]["m"] for a,b in pairs]
            maps={tuple(pairs.index(tuple(sorted((f[a],f[b])))) for a,b in pairs)
                  for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=em).isomorphisms_iter()}
            @lru_cache(None)
            def choices(i,budget):
                if i==len(pairs): return [()] if budget==0 else []
                a,b=pairs[i]; out=[]
                for t in combinations_with_replacement(range(2 if a==b else 0,budget+1),mult[i]):
                    if sum(t)<=budget and t.count(0)<=1:
                        out.extend((t,)+s for s in choices(i+1,budget-sum(t)))
                return out
            seen=set()
            for t in choices(0,5):
                if t in seen: continue
                seen.update(tuple(t[i] for i in p) for p in maps)
                E=[]; v=n
                for (a,b),group in zip(pairs,t):
                    for k in group:
                        path=[a,*range(v,v+k),b]
                        E.extend(zip(path,path[1:])); v+=k
                yield n+5,E
            choices.cache_clear()

caps=list(census())
assert len(caps)==6969
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <numeric>
using namespace std;
using U=uint32_t;using W=uint64_t;
constexpr int K=7776, R=32*K, B=(6969+63)/64;
int rad[4]={1,1,2,3},ab[3][3],sw[6],p6[]={1,6,36,216,1296};
U allow[32];
static W idx[R][B];
static int freq[R], pc[120][K], pm[120][32];
struct Gen {
 int n,d[14][14]{},colour[14]{},port[5],nb[14]{},ord[14]{},near[14][4]{};
 U own[K]{},accept[K]{};
 void guesses(int i,int q,int swapq,int dm){
   if(i==5){own[q]|=1u<<dm;accept[swapq]|=allow[dm];return;}
   int p=port[i],a=colour[p],m=nb[p]|(1<<p),cc=0,dd=0;
   while(m){int j=__builtin_ctz(m);m&=m-1;cc|=colour[j]==2;dd|=colour[j]==3;}
   for(int b=0;b<3;b++)if(a!=b && !(b==2&&cc)){
     int t=ab[a][b];
     guesses(i+1,q+p6[i]*t,swapq+p6[i]*sw[t],dm|(dd<<i));
   }
 }
 void dfs(int i,int used[4]){
   if(i==n){guesses(0,0,0,0);return;}
   int v=ord[i],lim=__builtin_popcount((unsigned)nb[v])==2?3:4;
   for(int a=0;a<lim;a++)if(!(used[a]&near[v][a])){
     colour[v]=a;used[a]^=1<<v;dfs(i+1,used);used[a]^=1<<v;
   }
 }
 vector<int> run(int c){
   int m;cin>>n>>m;
   while(m--){int u,v;cin>>u>>v;nb[u]|=1<<v;nb[v]|=1<<u;}
   int np=0;
   for(int i=0;i<n;i++){
     if(__builtin_popcount((unsigned)nb[i])==2)port[np++]=i;
     for(int j=0;j<n;j++)d[i][j]=(i==j?0:((nb[i]>>j)&1)?1:99);
   }
   assert(np==5);
   for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
     d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
   int vis=0;
   for(int i=0;i<n;i++){
     int best=-1,score=-1;
     for(int j=0;j<n;j++)if(!(vis>>j&1)){
       int s=0;for(int k=0;k<n;k++)if(vis>>k&1)
          s+=d[j][k]==1?100:d[j][k]==2?30:d[j][k]==3?7:0;
       s=4*s+__builtin_popcount((unsigned)nb[j]);
       if(s>score){best=j;score=s;}
     }
     ord[i]=best;vis|=1<<best;
     for(int a=0;a<4;a++)for(int k=0;k<n;k++)
       if(d[best][k]<=rad[a])near[best][a]|=1<<k;
   }
   int used[4]={};dfs(0,used);
   vector<int> S;
   for(int q=0;q<K;q++){
     for(U x=accept[q];x;x&=x-1){
       int r=32*q+__builtin_ctz(x);
       idx[r][c/64]|=1ull<<(c%64);freq[r]++;
     }
     // On identical colours/guesses a smaller D mask dominates a larger one.
     for(U x=own[q];x;x&=x-1){
       int mask=__builtin_ctz(x);
       if(!(own[q] & (allow[31^mask] ^ (1u<<mask))))S.push_back(32*q+mask);
     }
   }
   return S;
 }
};
int main(){
 int k=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)ab[a][b]=k++;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)sw[ab[a][b]]=ab[b][a];
 for(int m=0;m<32;m++)for(int s=0;s<32;s++)if(!(s&m))allow[m]|=1u<<s;
 array<int,5> p={0,1,2,3,4};int pi=0;
 do{
   for(int q=0;q<K;q++){int u=q;for(int i=0;i<5;i++){pc[pi][q]+=u%6*p6[p[i]];u/=6;}}
   for(int m=0;m<32;m++)for(int i=0;i<5;i++)pm[pi][m]|=((m>>i)&1)<<p[i];
   pi++;
 }while(next_permutation(p.begin(),p.end()));
 int N;cin>>N;assert(N==6969);
 vector<vector<int>> caps;vector<int> sizes;
 for(int c=0;c<N;c++){Gen g;caps.push_back(g.run(c));sizes.push_back(g.n);}
 cerr<<"Indexed all "<<N<<" D-free cap profiles.\n";
 vector<int> queue={0}, seen(N);seen[0]=1;
 int ordered=0,censusTotal=0,first=0;
 for(unsigned it=0;it<queue.size();it++){
   int c=queue[it];vector<int> counts(N);
   for(int j=0;j<120;j++){
     vector<int> rows;
     for(int r:caps[c])rows.push_back(32*pc[j][r/32]+pm[j][r%32]);
     sort(rows.begin(),rows.end(),[](int a,int b){return freq[a]>freq[b];});
     for(int b=0;b<B;b++){
       W need=~0ull;if(b==B-1&&N%64)need=(1ull<<(N%64))-1;
       for(int r:rows)if(!(need &= ~idx[r][b]))break;
       while(need){
         int h=64*b+__builtin_ctzll(need);need&=need-1;counts[h]++;
       }
     }
   }
   for(int h=0;h<N;h++)if(counts[h]){
     ordered+=counts[h];if(sizes[c]<=sizes[h])censusTotal+=counts[h];
     if(!seen[h]){seen[h]=1;queue.push_back(h);}
     if(c==0)first+=counts[h];
   }
 }
 cerr<<"From pentagon: "<<first<<"; reached "<<queue.size()
     <<"; bad labelled ordered pairs "<<ordered
     <<"; bad in nondecreasing-order census "<<censusTotal<<"\n";
 assert(first==1090);
 sort(queue.begin(),queue.end());
 for(int c:queue)cout<<c<<" ";
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp"; s.write_text(cpp)
    exe=Path(t)/"c"
    subprocess.run(["g++","-std=c++17","-O3",str(s),"-o",str(exe)],check=True)
    data=str(len(caps))+"\n"+"".join(f"{n} {len(E)} "+" ".join(f"{a} {b}" for a,b in E)+"\n" for n,E in caps)
    ids=list(map(int,subprocess.check_output([str(exe)],input=data,text=True).split()))
gs=[]
for i in ids:
    n,E=caps[i]; G=nx.Graph();G.add_nodes_from(range(n));G.add_edges_from(E)
    gs.append(nx.to_graph6_bytes(G,header=False).strip())
print("Residual cap census:",sorted(Counter(caps[i][0] for i in ids).items()))
print("Portable residual graph6 list:",base64.b85encode(zlib.compress(b"\n".join(gs),9)).decode())
```
