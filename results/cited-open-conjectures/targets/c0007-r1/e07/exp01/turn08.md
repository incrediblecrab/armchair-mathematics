```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from math import factorial
from pathlib import Path
import tempfile, subprocess, shutil
import networkx as nx

# Classify the possible uncovered U when |U|=12. U is red-triangle-free,
# and the verified bounds give 37<=e_B(U)<=38, hence 28<=e_R(U)<=29.
# Every covered suffix column has an earlier blue neighbour in P.
# Consequently a single covered column c can be tested on U+c with
# a new minimum 0 joined in blue only to c. In particular x_c<=42-e_B(U);
# the turn-7 projection did not enforce even this inequality.
start=monotonic()
def emit(*s): print(*s,flush=True)

# A shortest odd red cycle exists (two independent sides would have size <=5).
# If its length g>=7, each outside vertex sends at most two edges to it;
# Mantel outside gives <=g+2(12-g)+floor((12-g)^2/4)<28 red edges.
# Thus fix an induced C5. The other seven vertices induce an atlas graph.
# For each outside vertex enumerate its independent neighbourhood on C5.
def canonical_graphs():
    opts=[s for s in range(32) if s.bit_count()<=2 and not
          (s & (((s<<1)&31)|(s>>4)))]
    perms=[tuple((a+sign*i)%5 for i in range(5))
           for a in range(5) for sign in (-1,1)]
    trans=[[sum(1<<p[j] for j in range(5) if s>>j&1) for s in range(32)]
           for p in perms]
    buckets=defaultdict(list)
    marked=Counter()
    for g in nx.graph_atlas_g():
        if len(g)!=7 or not 9<=g.number_of_edges()<=12 or any(nx.triangles(g).values()):
            continue
        O=sorted(g,key=lambda i:(-g.degree(i),i))
        ed=[(i,j) for i in range(7) for j in range(i) if g.has_edge(O[i],O[j])]
        nbr=[[j for h,j in ed if h==i] for i in range(7)]
        allowed=[[s for s in opts if s.bit_count()+g.degree(O[i])<=5] for i in range(7)]
        masks=[0]*7
        occ=[0]*5
        need=28-5-len(ed)
        def dfs(i,total,stab):
            if total>need+1 or total+2*(7-i)<need: return
            if i==7:
                R=nx.Graph()
                R.add_nodes_from(range(12))
                R.add_edges_from((j,(j+1)%5) for j in range(5))
                R.add_edges_from((a+5,b+5) for a,b in ed)
                R.add_edges_from((k,j+5) for j,s in enumerate(masks)
                                 for k in range(5) if s>>k&1)
                # Independent 6-sets can never occur, regardless of order.
                adj=[sum(1<<j for j in R[v]) for v in R]
                def ind(mask,left):
                    if left<=0: return True
                    while mask.bit_count()>=left:
                        b=mask&-mask
                        mask-=b
                        if ind(mask&~adj[b.bit_length()-1],left-1): return True
                    return False
                if ind(4095,6): return
                marked[R.number_of_edges()]+=1
                key=(R.number_of_edges(),tuple(sorted(dict(R.degree()).values())),
                     nx.weisfeiler_lehman_graph_hash(R,iterations=3))
                if not any(nx.is_isomorphic(R,A) for A in buckets[key]):
                    buckets[key].append(R)
                return
            for s in allowed[i]:
                if any(s&masks[j] for j in nbr[i]) or any(t[s]<s for t in stab): continue
                hit=[j for j in range(5) if s>>j&1]
                if any(occ[j]>=3 for j in hit): continue
                masks[i]=s
                for j in hit: occ[j]+=1
                dfs(i+1,total+len(hit),[t for t in stab if t[s]==s])
                for j in hit: occ[j]-=1
        dfs(0,0,trans)
    graphs=[A for v in buckets.values() for A in v]
    emit("C5-marked representatives before graph dedup",dict(marked),
         "unlabelled candidates",dict(Counter(g.number_of_edges() for g in graphs)),
         "seconds",round(monotonic()-start,2))
    return graphs

graphs=canonical_graphs()
assert any(g.number_of_edges()==28 for g in graphs)
cc=shutil.which("g++") or shutil.which("clang++")
if not cc:
    emit("C++ compiler unavailable; unlabelled classification only")
    raise SystemExit
src=r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <map>
using namespace std;
using K=pair<uint64_t,unsigned>;
int adj[12],ordr[12],pre[12];
set<K> words;
uint64_t nodes=0,leaves=0;
int bc(int s){return __builtin_popcount((unsigned)s);}
void search(int h,int seen,int late,int starts){
    ++nodes;
    if(h==12){
        ++leaves; uint64_t lo=0; unsigned hi=0;
        for(int i=0,k=0;i<12;i++) for(int j=i+1;j<12;j++,k++)
          if(!(adj[ordr[i]]>>ordr[j]&1)){
            if(k<64) lo|=uint64_t(1)<<k; else hi|=1u<<(k-64);
          }
        words.emplace(lo,hi); return;
    }
    for(int todo=4095^seen;todo;todo&=todo-1){
        int v=__builtin_ctz((unsigned)todo),B=adj[v]&seen;
        // A new outer endpoint closes AP6 iff some old AP4 start
        // is blue to it and has an EARLIER blue neighbour of v.
        int X=B&starts; bool bad=false;
        while(X){int i=__builtin_ctz((unsigned)X); X&=X-1;
                 if(B&pre[i]){bad=true;break;}}
        if(bad) continue;
        int add=0;
        for(int Y=B&late;Y;Y&=Y-1) add|=pre[__builtin_ctz((unsigned)Y)];
        pre[v]=seen; ordr[h]=v;
        search(h+1,seen|(1<<v),late|B,starts|(B&add));
    }
}
int main(){
    int ng; cin>>ng; map<int,long long> byedges;
    for(int g=0;g<ng;g++){
        int aut; cin>>aut;
        for(int i=0;i<12;i++) cin>>adj[i];
        auto old=words.size(); leaves=0; search(0,0,0,0);
        if((words.size()-old)*aut!=leaves) return 7;
        int e=0;for(int a:adj)e+=bc(a);
        byedges[e/2]+=words.size()-old;
    }
    cout<<"ordered U by blue-edge count:";
    for(auto q:byedges) cout<<" "<<q.first<<":"<<q.second;
    cout<<"; DFS nodes "<<nodes<<"\n"<<flush;

    // On the 13-vertex order U+c, enumerate the forbidden singleton/pair
    // requirements on the blue row of c from all AP6 copies. Include AP6
    // using the contracted root 0: 0 is blue only to c, so c is the maximum.
    map<pair<int,int>,long long> ext;
    map<pair<int,int>,long long> maxima;
    map<int,long long> pairmax;
    uint64_t tested=0;
    for(auto key:words){
        bool blue[12][12]={};
        for(int i=0,k=0;i<12;i++)for(int j=i+1;j<12;j++,k++){
            bool red=k<64?(key.first>>k&1):(key.second>>(k-64)&1);
            blue[i][j]=blue[j][i]=!red;
        }
        int ee=66-__builtin_popcountll(key.first)-bc(key.second);
        vector<unsigned char> avail(4096,0);
        int mx=0;
        for(int gap=0;gap<=12;gap++){
            int forbid1=0, conflict[12]={};
            auto at=[&](int i){return i==gap?12:i-(i>gap);};
            for(int f=5;f<13;f++) for(int e=4;e<f;e++)
             for(int d=3;d<e;d++)for(int c=2;c<d;c++)
              for(int b=1;b<c;b++)for(int a=0;a<b;a++){
                int t[]={at(a),at(f),at(b),at(e),at(c),at(d)},req=0;
                bool ok=true;
                for(int j=1;j<6;j++){
                    int v=t[j],w=t[j-1];
                    if(v==12 || w==12) req|=1<<(v==12?w:v);
                    else if(!blue[v][w]){ok=false;break;}
                }
                if(!ok||!req)continue;
                if(bc(req)==1)forbid1|=req;
                else for(int X=req;X;X&=X-1){
                    int j=__builtin_ctz((unsigned)X);conflict[j]|=req^(1<<j);
                }
              }
            // root, b,c,d,e, inserted column; the other FOUR vertices
            // are in U, strictly before gap.
            for(int e=3;e<gap;e++)for(int d=2;d<e;d++)
             for(int c=1;c<d;c++)for(int b=0;b<c;b++)
                if(blue[b][e]&&blue[c][e]&&blue[c][d]) forbid1|=1<<b;
            vector<unsigned char> ok(4096);
            ok[0]=1;
            for(int m=0;m<4096;m++){
                if(m){int b=__builtin_ctz((unsigned)m),r=m&(m-1);
                    ok[m]=ok[r]&&!(forbid1&(1<<b))&&!(r&conflict[b]);}
                if(ok[m]){
                    if(bc(m)>42-ee) return 8;
                    ext[{ee,bc(m)}]++; avail[m]=1; mx=max(mx,bc(m));
                }
            }
        }
        maxima[{ee,mx}]++;
        // For a RED pair c,d in the suffix, the vertices of U missed
        // by both blue rows must be blue-complete (S has no red K4).
        // Compute all attainable degree pairs in this relaxation: the
        // two one-column positions are not required to work jointly.
        vector<int> rows;
        for(int m=0;m<4096;m++)if(avail[m])rows.push_back(m);
        bool clique[4096];clique[0]=true;
        int ba[12]={};for(int i=0;i<12;i++)for(int j=0;j<12;j++)
            if(blue[i][j])ba[i]|=1<<j;
        for(int m=1;m<4096;m++){int i=__builtin_ctz((unsigned)m),r=m&(m-1);
            clique[m]=clique[r]&&!(r&~ba[i]);}
        int md=100;
        for(int a:rows)for(int b:rows){
            if(clique[4095^(a|b)])md=min(md,bc(a)+bc(b));
        }
        pairmax[md]++;tested++;
    }
    cout<<"single covered column (blue edges in U,blue hits): row-gap count\n";
    for(auto q:ext)cout<<q.first.first<<","<<q.first.second<<":"<<q.second<<" ";
    cout<<"\nper-U maximum hits histogram:";
    for(auto q:maxima)cout<<" ("<<q.first.first<<","<<q.first.second<<"):"<<q.second;
    cout<<"\nminimum total hits for a red pair (100=impossible):";
    for(auto q:pairmax)cout<<" "<<q.first<<":"<<q.second;
    cout<<"\nordered U tested "<<tested<<"\n";
}
'''
with tempfile.TemporaryDirectory() as td:
    path=Path(td)
    (path/'u.cpp').write_text(src)
    subprocess.run([cc,'-O3','-std=c++17',str(path/'u.cpp'),'-o',str(path/'u')],
                   check=True)
    data=[str(len(graphs))]
    for g in graphs:
        aut=sum(1 for _ in nx.algorithms.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
        data.append(" ".join(map(str,[aut]+[
            sum(1<<j for j in range(12) if j!=i and not g.has_edge(i,j))
            for i in range(12)])))
    try:
        proc=subprocess.run([str(path/'u')],input="\n".join(data),text=True,
                            timeout=max(1,270-(monotonic()-start)),check=True)
    except subprocess.TimeoutExpired:
        emit("Order/extension enumeration timed out; do not infer exclusions.")
```
