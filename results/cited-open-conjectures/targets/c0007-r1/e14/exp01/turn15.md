```python
from itertools import combinations as C, product
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
E12 = list(C(range(12),2))
edge_id = {p:k+1 for k,p in enumerate(E12)}
F = [[edge_id[i,j],edge_id[i,k],edge_id[j,k]] for i,j,k in C(range(12),3)]
F += [[-edge_id[a,f],-edge_id[b,f],-edge_id[b,e],-edge_id[c,e],-edge_id[c,d]]
      for a,b,c,d,e,f in C(range(12),6)]
cores = []
with Solver(name="g4",bootstrap_with=F) as s:
    while s.solve():
        m = s.get_model()[:66]
        cores.append(sum(1<<j for j,v in enumerate(m) if v>0))
        s.add_clause([-v for v in m])
cores.sort(key=lambda h:(h.bit_count(),h))
assert Counter(h.bit_count() for h in cores)=={37:30,38:271}

# Extend the complete 58/59 catalogue to 60 blue edges. The internal
# degree-five root has five blue neighbours, and T is its 12 red
# neighbours. Classify the red graph on the five from scratch.
shapes = defaultdict(set)
for G in nx.graph_atlas_g():
    if len(G)!=5 or not G.number_of_edges() or max(map(len,nx.find_cliques(G)))>=4:
        continue
    E = list(G.edges())
    tris = [p for p in C(range(5),3) if all(G.has_edge(i,j) for i,j in C(p,2))]
    for eT in (37,38):
        for w in product(range(43-eT),repeat=5):
            e = eT+15-len(E)+sum(w)
            if e>60 or any(w[i]+w[j]<7 for i,j in E) or any(sum(w[i] for i in p)<12 for p in tris):
                continue
            assert max(dict(G.degree()).values())==len(E)
            shapes[eT,e].add(len(E))
print("exact weight screen: (T edges, wing edges) -> possible red star sizes",
      sorted((k,sorted(v)) for k,v in shapes.items()),flush=True)

# For fixed red star and centre cut mask t, every leaf mask h must hit
# the red edges on T\t. At a minimal blocker h is a minimal such cover,
# disjoint from t. Each bit of t must itself have a private clause.
# Starting at *all* these minima, add single blue cut edges only to
# orderable states. Thus a globally critical edge never has to have its
# private K5 witness inside this particular 18-vertex subgraph.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using Row=array<int,18>;using W=array<int,5>;using U=uint64_t;
int pc[4096], below[4096];
int lo(int x){return x&-x;} int ix(int x){return __builtin_ctz((unsigned)x);}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
bool step(int S,int D,int H,int& d,int& h){
    if((S&(S-1))&H)return false;
    int x=S&D;d=D|S;h=H|(x?(S&((1<<(31-__builtin_clz((unsigned)x)))-1)):0);return true;
}
struct Order{
    const Row &B;const int *gap;
    int s1[18]{},s2[18]{},tw[6]{},nt=0,rem=0,old[18]{},nb1[18]{},nb2[18]{};
    Order(const Row& b,const int* g):B(b),gap(g){
        for(int i=12;i<18;i++){
            int h=B[i]|(1<<i);
            if(h==(B[12]|(1<<12)))tw[nt++]=i;
            else{
                for(int q=rem;q;q^=lo(q))if(h==(B[ix(q)]|lo(q)))old[i]|=lo(q);
                rem|=1<<i;
            }
        }
    }
    void toggle(int* n,int v,int p){for(int q=B[v];q;q^=lo(q))n[ix(q)]^=1<<p;}
    bool merge(int p,int m,int t,int D,int H){
        if(p==m&&t==nt)return true;
        for(int mode=0;mode<2;mode++){
            if(!mode?t==nt:p==m)continue;
            int v=mode?s1[p]:tw[t],d,h;
            if(!step(nb2[v],D,H,d,h))continue;
            s2[p+t]=v;toggle(nb2,v,p+t);
            bool ok=merge(p+(mode==1),m,t+(mode==0),d,h);toggle(nb2,v,p+t);
            if(ok)return true;
        }
        return false;
    }
    bool dfs(int p,int r,int n,int D,int H){
        if(p==12&&!r)return merge(0,n,0,0,0);
        int domain=p<12?1<<p:0;
        for(int q=r;q;q^=lo(q)){
            int v=ix(q),g=gap[B[v]&4095]>>p;if(!g)return false;
            if((g&1)&&!(r&old[v]))domain|=1<<v;
        }
        for(int q=domain;q;q^=lo(q)){
            int v=ix(q),d,h;
            if(!step(nb1[v],D,H,d,h))continue;
            s1[n]=v;toggle(nb1,v,n);
            bool ok=dfs(p+(v<12),r&~(1<<v),n+1,d,h);toggle(nb1,v,n);
            if(ok)return true;
        }
        return false;
    }
};
struct Core{
    Row T{};int id,e,r,gap[4096]{},cl[4096]{};
    vector<int> allowed;
    unordered_set<U> seen;
    long long roots[3]{},tested[3]{},positive[3]{};
    void init(){
        e=0;for(int z:T)e+=pc[z];e/=2;cl[0]=1;
        for(int s=1;s<4096;s++){int b=lo(s);cl[s]=cl[s^b]&&!((s^b)&~T[ix(b)]);}
        bool bad[13][4096]{};
        int path[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int s=0;s<4096;s++)if(pc[s]==5){
            int v[5],n=0;for(int q=s;q;q^=lo(q))v[n++]=ix(q);
            for(int j=0;j<=5;j++){
                int a[6],req=0;bool hit=true;
                for(int i=0;i<6;i++)a[i]=i==j?-1:v[i-(i>j)];
                for(auto& p:path){
                    int x=a[p[0]],y=a[p[1]];
                    if(min(x,y)<0)req|=1<<max(x,y);
                    else if(!(T[x]&(1<<y))){hit=false;break;}
                }
                if(hit)for(int g=j?v[j-1]+1:0;g<=(j==5?12:v[j]);g++)bad[g][req]=true;
            }
        }
        for(int g=0;g<=12;g++){
            for(int b=1;b<4096;b*=2)for(int s=0;s<4096;s++)if(s&b)bad[g][s]|=bad[g][s^b];
            for(int s=0;s<4096;s++)if(!bad[g][s])gap[s]|=1<<g;
        }
        for(int h=0;h<4096;h++)if(gap[h]){assert(pc[h]<=42-e);allowed.push_back(h);}
    }
    void visit(W w,int cost,bool minimal){
        if(r==1)sort(w.begin(),w.begin()+2);else sort(w.begin()+1,w.begin()+r+1);
        sort(w.begin()+r+1,w.end());
        U key=0;for(int h:w)key=(key<<12)|h;
        if(!seen.insert(key).second)return;
        assert(cost>=58&&cost<=60);int k=cost-58;
        roots[k]+=minimal;tested[k]++;
        Row B=T;
        for(int i=0;i<5;i++){
            edge(B,12,13+i);
            for(int j=0;j<i;j++)if(j||i>r)edge(B,13+i,13+j);
            for(int q=w[i];q;q^=lo(q))edge(B,13+i,ix(q));
        }
        Order o(B,gap);if(!o.dfs(0,o.rem,0,0,0))return;
        positive[k]++;
        cout<<"Y "<<id<<" "<<cost<<" "<<r;
        for(int x:w)cout<<" "<<x;for(int x:o.s2)cout<<" "<<x;cout<<"\n";
        if(cost==60)return;
        for(int i=0;i<5;i++)for(int q=4095^w[i];q;q^=lo(q)){
            int h=w[i]|lo(q);if(!gap[h])continue;
            W v=w;v[i]=h;visit(v,cost+1,false);
        }
    }
    void leaves(W& w,const vector<int>& L,int j,int first,int cost){
        if(j>r){
            for(int q=w[0];q;q^=lo(q)){
                bool privatebit=false;
                for(int i=1;i<=r;i++)if(!cl[4095&~((w[0]^lo(q))|w[i])])privatebit=true;
                if(!privatebit)return;
            }
            visit(w,cost,true);return;
        }
        for(int k=first;k<(int)L.size();k++){
            int h=L[k];if(cost+(r-j+1)*pc[h]>60)break;
            if(r==1&&h<w[0])continue;
            w[j]=h;leaves(w,L,j+1,k,cost+pc[h]);
        }
    }
    void run(){
        init();
        for(r=1;r<=3;r++){
            seen.clear();
            for(int t:allowed){
                int base=e+15-r+pc[t];if(base+r*(7-pc[t])>60)continue;
                vector<int>L;
                for(int h:allowed)if(!(h&t)&&base+pc[h]+(r-1)*(7-pc[t])<=60&&cl[4095&~(h|t)]){
                    bool good=true;
                    for(int q=h;q;q^=lo(q))if(cl[4095&~((h^lo(q))|t)]){good=false;break;}
                    if(good)L.push_back(h);
                }
                sort(L.begin(),L.end(),[](int a,int b){return pc[a]!=pc[b]?pc[a]<pc[b]:a<b;});
                W w{t,0,0,0,0};leaves(w,L,1,0,base);
            }
        }
        cout<<"S "<<e;for(int i=0;i<3;i++)cout<<" "<<roots[i]<<" "<<tested[i]<<" "<<positive[i];cout<<"\n";
    }
};
int main(){
    for(int h=1;h<4096;h++)pc[h]=pc[h^lo(h)]+1;
    for(int i=0;i<301;i++){Core g;g.id=i;for(int j=0;j<12;j++)cin>>g.T[j];g.run();}
}
'''
def graph(n,h):
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(p for i,p in enumerate(C(range(n),2)) if h>>i&1)
    return G
def rows(G):
    return [sum(1<<j for j in G[i]) for i in range(len(G))]
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"minimal_wings")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],input=src,text=True,check=True)
    data="\n".join(" ".join(map(str,rows(graph(12,h)))) for h in cores)+"\n"
    out=subprocess.run([exe],input=data,text=True,capture_output=True,check=True,timeout=210).stdout
ct=defaultdict(Counter)
good=[]
for line in out.splitlines():
    tag,*z=line.split()
    a=list(map(int,z))
    if tag=="S":
        for i in range(3):
            for j,name in enumerate(("minimal seeds","tested","ordered")):
                ct[a[0],58+i][name]+=a[1+3*i+j]
    else:
        good.append((a[0],a[1],a[2],tuple(a[3:8]),tuple(a[8:])))
print("minimal blocker closure, counts by eT and eWing",dict(ct),"sec",round(monotonic()-start,1),flush=True)
assert sum(c["ordered"] for (t,e),c in ct.items() if e==58)==30
assert sum(c["ordered"] for (t,e),c in ct.items() if e==59)==419

types=[]
@lru_cache(None)
def coord(id):
    H=graph(12,cores[id])
    for k,(T,_) in enumerate(types):
        gm=nx.isomorphism.GraphMatcher(H,T)
        if gm.is_isomorphic():
            return k,tuple(gm.mapping[i] for i in range(12))
    aut=[tuple(f[i] for i in range(12)) for f in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
    types.append((H,aut))
    return len(types)-1,tuple(range(12))
def move(h,p):
    return sum(1<<p[i] for i in range(12) if h>>i&1)
@lru_cache(None)
def columns(k,h):
    return tuple(move(h,p) for p in types[k][1])
@lru_cache(None)
def normalize(k,r,w):
    def canon(v):
        if r==1:
            return tuple(sorted(v[:2])+sorted(v[2:]))
        return (v[0],*sorted(v[1:r+1]),*sorted(v[r+1:]))
    return min(canon(v) for v in zip(*(columns(k,h) for h in w)))
rooted={}
for id,c,r,w,o in good:
    k,p=coord(id)
    sig=k,r,normalize(k,r,tuple(move(h,p) for h in w))
    if sig in rooted:
        continue
    G=graph(12,cores[id])
    for i in range(5):
        G.add_edge(12,13+i)
        G.add_edges_from((13+i,13+j) for j in range(i) if j or i>r)
        G.add_edges_from((13+i,j) for j in range(12) if w[i]>>j&1)
    h=sum(1<<t for t,(i,j) in enumerate(C(range(18),2)) if G.has_edge(o[i],o[j]))
    assert h.bit_count()==c
    B=rows(graph(18,h))
    assert not any(all(not(B[i]>>j&1) for i,j in C(S,2)) for S in C(range(18),4))
    assert not any((B[a]&B[b])>>f&1 and (B[b]&B[c2])>>e&1 and B[c2]>>d&1
                   for a,b,c2,d,e,f in C(range(18),6))
    rooted[sig]=h
classes=defaultdict(list)
library=[]
for h in sorted(rooted.values(),key=lambda z:(z.bit_count(),z)):
    G=graph(18,h)
    key=tuple(sorted((len(G[v]),tuple(sorted(len(G[u]) for u in G[v]))) for v in G))
    if not any(nx.is_isomorphic(G,H) for H in classes[key]):
        library.append(h)
        classes[key].append(G)
print("rooted/unrooted 18-vertex graphs by blue edges",
      Counter(h.bit_count() for h in rooted.values()),Counter(h.bit_count() for h in library),flush=True)
print("new ordered BLUE lex masks at 60 (each checked on all four- and six-sets):",
      [hex(h) for h in library if h.bit_count()==60],flush=True)

# Necessary cut size for two red degree-six anchors with 11 common red
# neighbours. Even before solving a cross rectangle, incompatible common
# induced graphs and excessive private degree deficits eliminate overlays.
core11=defaultdict(list)
wing11=defaultdict(list)
for h in library:
    G=graph(18,h)
    aut=list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    covered=set()
    for v in G:
        if len(G[v])!=6 or v in covered:
            continue
        covered.update(p[v] for p in aut)
        T=G.subgraph(set(G)-set(G[v])-{v})
        key=tuple(sorted((len(T[x]),tuple(sorted(len(T[y]) for y in T[x]))) for x in T))
        for j,H in enumerate(core11[key]):
            if nx.is_isomorphic(T,H):
                break
        else:
            j=len(core11[key]);core11[key].append(T.copy())
        deficit=sum(max(0,6-len(G[x])) for x in G[v])
        wing11[key,j].append((h.bit_count(),T.number_of_edges(),deficit))
stats=defaultdict(Counter)
for L in wing11.values():
    for i,(l,t,d) in enumerate(L):
        for r,t2,d2 in L[i:]:
            assert t==t2
            if max(l,r)!=60:
                continue
            key=t,min(l,r),max(l,r)
            stats[key]["rooted shape pairs"]+=1
            for b in (89,90):
                if l+r-t+max(d,d2)<=b:
                    stats[key][b]+=1
print("new 11-common-neighbour shape pairs before relative alignments; budgets passing cut-degree bound:",
      sorted(stats.items()),"elapsed",round(monotonic()-start,2))
```
