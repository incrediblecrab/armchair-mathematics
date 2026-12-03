```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement
from pathlib import Path
import base64, zlib, tempfile, subprocess, time
import networkx as nx

def census():
    yield nx.cycle_graph(5)
    em=nx.algorithms.isomorphism.categorical_edge_match("m",0)
    for n in (2,4,6,8):
        seen=set(); groups=defaultdict(list)
        for T in nx.nonisomorphic_trees(n):
            if max(dict(T.degree()).values())>3: continue
            tree=[tuple(sorted(e)) for e in T.edges()]
            def rec(s,es):
                if s:
                    for i in range(1,len(s)):
                        if i==1 or s[i]!=s[i-1]:
                            rec(s[1:i]+s[i+1:],es+[(s[0],s[i])])
                    return
                t=tuple(sorted(tree+es))
                if t in seen:return
                seen.add(t); G=nx.Graph()
                for (a,b),m in Counter(t).items(): G.add_edge(a,b,m=m)
                h=tuple(sorted((G.has_edge(a,a),tuple(sorted(e["m"] for _,_,e in G.edges(a,data=True)))) for a in G))
                if not any(nx.is_isomorphic(G,F,edge_match=em) for F in groups[h]): groups[h].append(G)
            rec([v for v in range(n) for _ in range(3-T.degree(v))],[])
        for G in (F for group in groups.values() for F in group):
            pairs=sorted(tuple(sorted(e)) for e in G.edges())
            mult=[G[a][b]["m"] for a,b in pairs]
            maps={tuple(pairs.index(tuple(sorted((f[a],f[b])))) for a,b in pairs)
                  for f in nx.algorithms.isomorphism.GraphMatcher(G,G,edge_match=em).isomorphisms_iter()}
            @lru_cache(None)
            def choices(i,b):
                if i==len(pairs):return [()] if b==0 else []
                a,v=pairs[i];out=[]
                for t in combinations_with_replacement(range(2 if a==v else 0,b+1),mult[i]):
                    if sum(t)<=b and t.count(0)<=1:
                        out.extend((t,)+s for s in choices(i+1,b-sum(t)))
                return out
            visited=set()
            for t in choices(0,5):
                if t in visited:continue
                visited.update(tuple(t[i] for i in p) for p in maps)
                F=nx.Graph(); F.add_nodes_from(range(n+5)); v=n
                for (a,b),group in zip(pairs,t):
                    for k in group:
                        path=[a,*range(v,v+k),b]
                        F.add_edges_from(zip(path,path[1:]));v+=k
                yield F
            choices.cache_clear()

start=time.monotonic()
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
using namespace std;
using U=uint32_t;using W=uint64_t;
constexpr int K=7776,R=32*K,N=6969,B=(N+63)/64;
int rad[]={1,1,2,3},ab[3][3],sw[6],p6[]={1,6,36,216,1296};
U allow[32];static W idx[R][B];static int freq[R],pc[120][K],pm[120][32],score[R];
inline int perm(int j,int r){return (pc[j][r>>5]<<5)|pm[j][r&31];}
struct Gen{
 int n,d[14][14]{},co[14]{},p[5],nb[14]{},ord[14]{},near[14][4]{};
 U own[K]{},accept[K]{};
 void guesses(int i,int q,int sq,int dm){
   if(i==5){own[q]|=1u<<dm;accept[sq]|=allow[dm];return;}
   int v=p[i],a=co[v],m=nb[v]|(1<<v),cc=0,dd=0;
   while(m){int j=__builtin_ctz(m);m&=m-1;cc|=co[j]==2;dd|=co[j]==3;}
   for(int b=0;b<3;b++)if(a!=b&&!(b==2&&cc)){
     int t=ab[a][b];guesses(i+1,q+p6[i]*t,sq+p6[i]*sw[t],dm|(dd<<i));
   }
 }
 void dfs(int i,int used[4]){
   if(i==n){guesses(0,0,0,0);return;}
   int v=ord[i],lim=__builtin_popcount((unsigned)nb[v])==2?3:4;
   for(int a=0;a<lim;a++)if(!(used[a]&near[v][a])){
     co[v]=a;used[a]^=1<<v;dfs(i+1,used);used[a]^=1<<v;
   }
 }
 vector<int> run(int c){
   int m;cin>>n>>m;
   while(m--){int u,v;cin>>u>>v;nb[u]|=1<<v;nb[v]|=1<<u;}
   int np=0;
   for(int i=0;i<n;i++){
     if(__builtin_popcount((unsigned)nb[i])==2)p[np++]=i;
     for(int j=0;j<n;j++)d[i][j]=(i==j?0:((nb[i]>>j)&1)?1:99);
   }
   assert(np==5);
   for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)d[i][j]=min(d[i][j],d[i][k]+d[k][j]);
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
     for(int a=0;a<4;a++)for(int k=0;k<n;k++)if(d[best][k]<=rad[a])near[best][a]|=1<<k;
   }
   int used[4]={};dfs(0,used);
   vector<int> S;
   for(int q=0;q<K;q++){
     for(U x=accept[q];x;x&=x-1){
       int r=32*q+__builtin_ctz(x);idx[r][c/64]|=1ull<<(c%64);freq[r]++;
     }
     for(U x=own[q];x;x&=x-1){
       int m=__builtin_ctz(x);
       if(!(own[q]&(allow[31^m]^(1u<<m))))S.push_back(32*q+m);
     }
   }
   return S;
 }
};
int main(){
 int k=0;for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)ab[a][b]=k++;
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)if(a!=b)sw[ab[a][b]]=ab[b][a];
 for(int m=0;m<32;m++)for(int s=0;s<32;s++)if(!(s&m))allow[m]|=1u<<s;
 array<int,5> p={0,1,2,3,4};int j=0;
 do{
   for(int q=0;q<K;q++){int u=q;for(int i=0;i<5;i++){pc[j][q]+=u%6*p6[p[i]];u/=6;}}
   for(int m=0;m<32;m++)for(int i=0;i<5;i++)pm[j][m]|=((m>>i)&1)<<p[i];
   j++;
 }while(next_permutation(p.begin(),p.end()));
 vector<vector<int>> caps;vector<int> sizes;
 for(int c=0;c<N;c++){Gen g;caps.push_back(g.run(c));sizes.push_back(g.n);}
 for(int r=0;r<R;r++)for(int j=0;j<120;j++)score[r]+=freq[perm(j,r)];
 W remaining[B];int live[B];vector<int> affected(N);int hits=0,ordered=0;
 // Each left profile is sorted once. Stop transforming signatures as soon
 // as all remaining partners have a witness, not after scanning every row.
 for(int c=0;c<N;c++){
   auto &rows=caps[c];
   sort(rows.begin(),rows.end(),[](int a,int b){return score[a]>score[b];});
   for(int j=0;j<120;j++){
     int nl=0;
     for(int b=c/64;b<B;b++){live[nl++]=b;remaining[b]=~W(0);}
     remaining[B-1]=(W(1)<<(N%64))-1;remaining[c/64]&=~W(0)<<(c%64);
     for(int r:rows){
       const W *v=idx[perm(j,r)];int t=0;
       for(int i=0;i<nl;i++){int b=live[i];if(remaining[b]&=~v[b])live[t++]=b;}
       nl=t;if(!nl)break;
     }
     for(int i=0;i<nl;i++){
       int b=live[i];for(W x=remaining[b];x;x&=x-1){
         int h=64*b+__builtin_ctzll(x);assert(h>=c);
         affected[c]=affected[h]=1;
         hits+=1+(sizes[c]==sizes[h]&&c!=h);
         ordered+=1+(c!=h);
       }
     }
   }
 }
 cerr<<"Bad layouts (nondecreasing cap order, ordered at equal order): "<<hits
     <<"; ordered both ways: "<<ordered<<"; residual representatives: "<<count(affected.begin(),affected.end(),1)<<"\n";
 for(int c=0;c<N;c++)if(affected[c])cout<<c<<" ";
}
'''
with tempfile.TemporaryDirectory() as t:
    s=Path(t)/"c.cpp";s.write_text(cpp);exe=Path(t)/"c"
    subprocess.run(["g++","-std=c++17","-O3","-march=native",str(s),"-o",str(exe)],check=True)
    data="".join(f"{len(G)} {G.number_of_edges()} "+" ".join(f"{a} {b}" for a,b in G.edges())+"\n" for G in caps)
    ids=list(map(int,subprocess.check_output([str(exe)],input=data,text=True).split()))
gs=[nx.to_graph6_bytes(caps[i],header=False).strip() for i in ids]
print("Cap orders:",sorted(Counter(len(caps[i]) for i in ids).items()))
print("Portable full list:",base64.b85encode(zlib.compress(b"\n".join(gs),9)).decode())
print("Seconds:",round(time.monotonic()-start,2))
```
