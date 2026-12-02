```python
import itertools as it
import subprocess
import tempfile
from pathlib import Path

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std;
using E=pair<int,int>;
using Edges=vector<E>;
constexpr int N=18, ALL=(1<<N)-1;
int pc(int m){return __builtin_popcount(m);}
int low(int m){return __builtin_ctz(m);}
int bit(int i){return 1<<i;}

struct Canon {
    int n,nb[N][3],deg[N]{},adj[N]{};
    string best;
    Canon(int n,const Edges& es):n(n){
        for(auto [u,v]:es){
            nb[u][deg[u]++]=v;nb[v][deg[v]++]=u;
            adj[u]|=bit(v);adj[v]|=bit(u);
        }
        for(int i=0;i<n;i++)assert(deg[i]==3);
    }
    void visit(array<int,N> c,int k){
        for(;;){
            int keys[N];
            for(int i=0;i<n;i++){
                int a=c[nb[i][0]],b=c[nb[i][1]],d=c[nb[i][2]];
                if(a>b)swap(a,b);if(b>d)swap(b,d);if(a>b)swap(a,b);
                keys[i]=((((c[i]*32+a)*32+b)*32+d)*32+i);
            }
            sort(keys,keys+n);
            int last=-1,kk=0;
            for(int j=0;j<n;j++){
                int val=keys[j]>>5;kk+=(val!=last);last=val;
                c[keys[j]&31]=kk-1;
            }
            if(k==kk)break;k=kk;
        }
        if(k==n){
            string key(3*n,' ');
            for(int i=0;i<n;i++){
                int j=3*c[i];
                for(int h=0;h<3;h++)key[j+h]=char(c[nb[i][h]]);
                sort(key.begin()+j,key.begin()+j+3);
            }
            if(best.empty()||key<best)best=key;
            return;
        }
        int sz[N]{},q=-1;
        for(int i=0;i<n;i++)sz[c[i]]++;
        for(int i=0;i<k;i++)if(sz[i]>1&&(q<0||sz[i]<sz[q]))q=i;
        for(int i=0;i<n;i++)if(c[i]==q){auto f=c;f[i]=k;visit(f,k+1);}
    }
    string key(){
        uint64_t z[N];array<int,N> c{};
        for(int i=0;i<n;i++){
            int s=bit(i),seen=s;
            uint64_t t=((adj[i]>>i)&1)*4+pc(adj[i]);
            for(int j=0;j<7;j++){
                int u=0;
                for(int h=s;h;h&=h-1)u|=adj[low(h)];
                s=u&~seen;seen|=s;t=t*32+pc(s);
            }
            z[i]=t*32+i;
        }
        sort(z,z+n);int k=0;
        for(int j=0;j<n;j++){
            k+=(j==0||(z[j]>>5)!=(z[j-1]>>5));c[z[j]&31]=k-1;
        }
        visit(c,k);return best;
    }
};
vector<Edges> grow(const vector<Edges>& parents,int n){
    int p=n-2,m=3*p/2;
    vector<Edges> result;unordered_set<string> seen;
    auto save=[&](Edges h,int type){
        int mult[N][N]{},loops=0,extra=0;
        for(auto &[u,v]:h){
            if(u>v)swap(u,v);loops+=(u==v);extra+=(mult[u][v]++!=0);
        }
        if((type==1&&loops)||(type==2&&(loops||extra)))return;
        if(n==16&&(loops||extra>2))return;
        if(n==18&&(loops||extra))return;
        if(seen.insert(Canon(n,h).key()).second){
            sort(h.begin(),h.end());result.push_back(move(h));
        }
    };
    for(const Edges& e:parents)for(int i=0;i<m;i++){
        auto [a,b]=e[i];
        if(n<16){
            auto h=e;h[i]={a,p};h.emplace_back(b,p);
            h.emplace_back(p,p+1);h.emplace_back(p+1,p+1);save(move(h),0);
        }
        if(n<18){
            auto h=e;h[i]={a,p};h.emplace_back(b,p+1);
            h.emplace_back(p,p+1);h.emplace_back(p,p+1);save(move(h),1);
        }
        if(a==b)continue;
        for(int j=0;j<i;j++){
            auto [s,t]=e[j];if(s==t)continue;
            auto h=e;h[i]={a,p};h[j]={s,p+1};
            h.emplace_back(p,b);h.emplace_back(p+1,t);h.emplace_back(p,p+1);
            save(move(h),2);
        }
    }
    return result;
}

int adj[N],mate[N],tried;
bool even_cycles(){
    int unseen=ALL;
    while(unseen){
        int start=low(unseen),v=start,prev=-1,len=0;
        do{
            assert(unseen&bit(v));unseen^=bit(v);++len;
            int choices=adj[v]&~bit(mate[v]);
            if(prev>=0)choices&=~bit(prev);
            int next=low(choices);prev=v;v=next;
        }while(v!=start);
        if(len&1)return false;
    }
    return true;
}
bool factor(int free){
    if(!free){++tried;return even_cycles();}
    int best=-1,k=4;
    for(int s=free;s;s&=s-1){
        int u=low(s),h=pc(adj[u]&free);
        if(h<k){best=u;k=h;if(!k)return false;}
    }
    for(int s=adj[best]&free;s;s&=s-1){
        int v=low(s);mate[v]=best;mate[best]=v;
        if(factor(free^bit(best)^bit(v)))return true;
    }
    return false;
}
bool connected(int allowed){
    int t=allowed&-allowed,seen=t;
    while(t){
        int u=low(t);t&=t-1;
        int add=allowed&adj[u]&~seen;seen|=add;t|=add;
    }
    return seen==allowed;
}
array<int,N> makeorder(int allowed){
    array<int,N> ord{};int used=0;
    for(int j=0;used!=allowed;j++){
        int best=-1,score=-1;
        for(int s=allowed&~used;s;s&=s-1){
            int u=low(s),z=4*pc(adj[u]&used)+pc(adj[u]&allowed);
            if(z>score){best=u;score=z;}
        }
        ord[j]=best;used|=bit(best);
    }
    return ord;
}
using Perm=array<int,N>;
void autos(const Perm& ord,int i,int dom,int ran,Perm& g,vector<Perm>& out){
    if(i==N){out.push_back(g);return;}
    int u=ord[i],cand=ALL&~ran,prev=adj[u]&dom;
    for(int s=prev;s;s&=s-1)cand&=adj[g[low(s)]];
    for(int s=cand;s;s&=s-1){
        int v=low(s);if(pc(adj[v]&ran)!=pc(prev))continue;
        g[u]=v;autos(ord,i+1,dom|bit(u),ran|bit(v),g,out);
    }
}
int imask(const Perm& g,int m){
    int z=0;for(;m;m&=m-1)z|=bit(g[low(m)]);return z;
}

struct Row{int w,black,free;};
struct States {
    array<int,3> term;
    Perm ord;
    int tab[8][8]{};
    vector<Row> rows;
    States(int x){
        int i=0;for(int s=adj[x];s;s&=s-1)term[i++]=low(s);
        ord=makeorder(ALL^bit(x));
        enumerate(0,0,0,0);
        for(int b=0;b<8;b++)for(int f=0;f<8;f++)
            for(int s=tab[b][f];s;s&=s-1)rows.push_back({2*low(s)-17,b,f});
    }
    void enumerate(int j,int black,int white,int occupied){
        if(j==17){
            int b=0,f=0;
            for(int i=0;i<3;i++){
                if(black&bit(term[i]))b|=bit(i);
                if(!(occupied&bit(term[i])))f|=bit(i);
            }
            tab[b][f]|=bit(pc(black));return;
        }
        int u=ord[j],v=bit(u);
        for(int b=0;b<=1;b++){
            int same=adj[u]&(b?black:white);
            if((same&(same-1))||(same&occupied))continue;
            enumerate(j+1,black|(b?v:0),white|(b?0:v),
                      occupied|(same?(same|v):0));
        }
    }
    bool has(int root,int rr,bool same,int target) const {
        for(auto [w,b,f]:rows){
            if(bool(b&bit(root))!=same||(same&&!(f&bit(root))))continue;
            int base=w,optional=rr&f;
            for(int j=0;j<3;j++)if(j!=root){
                int spin=(b&bit(j))?1:-1;
                base+=(rr&bit(j))?spin:-spin;
            }
            for(int sub=optional;;sub=(sub-1)&optional){
                int z=base+2*(pc(sub&~b)-pc(sub&b));
                if(z==target)return true;
                if(!sub)break;
            }
        }
        return false;
    }
};
int main(int argc,char**argv){
    ofstream profile(argv[1]);assert(profile.good());
    vector<Edges> graphs={{{0,1},{0,1},{0,1}},{{0,0},{0,1},{1,1}}};
    for(int n=4;n<=18;n+=2){
        graphs=grow(graphs,n);
        cout<<"generated "<<n<<": "<<graphs.size()<<endl;
    }
    assert(graphs.size()==41301);
    int ii=0,noPM=0,vertexOrbits=0,connectedPairs=0,rootOrbits=0;
    long long exhausted=0,counts[3][3]{},raw[3][3]{};
    map<int,int> bybridges;
    set<pair<vector<int>,vector<int>>> distinct;
    for(const auto& e:graphs){
        fill(adj,adj+N,0);
        for(auto [u,v]:e){
            assert(u<v&&!(adj[u]&bit(v)));adj[u]|=bit(v);adj[v]|=bit(u);
        }
        for(int a:adj)assert(pc(a)==3);
        assert(connected(ALL));tried=0;
        if(factor(ALL))continue;
        ii++;noPM+=!tried;exhausted+=tried;
        int bridges=0;
        for(auto [u,v]:e){
            adj[u]^=bit(v);adj[v]^=bit(u);bridges+=!connected(ALL);
            adj[u]|=bit(v);adj[v]|=bit(u);
        }
        bybridges[bridges]++;
        Perm g{};vector<Perm> aut;
        autos(makeorder(ALL),0,0,0,g,aut);assert(!aut.empty());
        int multiplicities=0,connectedX=0;
        for(int x=0;x<N;x++){
            if(!connected(ALL^bit(x)))continue;
            ++connectedX;
            if(any_of(aut.begin(),aut.end(),[&](const Perm& h){return h[x]<x;}))continue;
            ++vertexOrbits;
            States state(x);assert(!state.rows.empty());
            vector<const Perm*> stab;
            for(const auto& h:aut)if(h[x]==x)stab.push_back(&h);
            for(int a=0;a<3;a++)for(int rr=0;rr<8;rr++){
                if(rr&bit(a))continue;
                int v=state.term[a],mask=0;
                for(int j=0;j<3;j++)if(rr&bit(j))mask|=bit(state.term[j]);
                E key={v,mask};bool minimal=true;int fixed=0;
                for(const Perm* h:stab){
                    E image={(*h)[v],imask(*h,mask)};
                    if(image<key){minimal=false;break;}fixed+=(image==key);
                }
                if(!minimal)continue;
                assert(fixed>0&&aut.size()%fixed==0);
                rootOrbits+=rr==0;
                int mult=aut.size()/fixed;multiplicities+=mult;
                int type=state.has(a,rr,false,-1)?0:
                    (state.has(a,rr,false,1)&&state.has(a,rr,true,-1)?1:2);
                counts[pc(rr)][type]++;raw[pc(rr)][type]+=mult;
                if(type==2){
                    vector<int> o,s;
                    for(int t=-19;t<=19;t+=2){
                        if(state.has(a,rr,false,t))o.push_back(t);
                        if(state.has(a,rr,true,t))s.push_back(t);
                    }
                    if(distinct.emplace(o,s).second){
                        profile<<x<<" "<<v<<" "<<mask<<" "<<o.size();
                        for(int z:o)profile<<" "<<z;
                        profile<<" "<<s.size();for(int z:s)profile<<" "<<z;
                        for(auto [i,j]:e)profile<<" "<<i<<" "<<j;
                        profile<<"\n";
                    }
                }
            }
        }
        assert(multiplicities==12*connectedX);connectedPairs+=connectedX;
    }
    cout<<"class I "<<graphs.size()-ii<<" class II "<<ii<<" no PM "<<noPM
        <<" perfect matchings exhausted on class II "<<exhausted<<"\n";
    for(auto [b,n]:bybridges)cout<<"class II with "<<b<<" bridges: "<<n<<"\n";
    cout<<"connected (H,x) "<<connectedPairs<<" orbits "<<vertexOrbits
        <<" rooted orbits before caps "<<rootOrbits<<"\n";
    for(int j=0;j<3;j++){
        cout<<"R caps "<<j<<" orbit counts (L, R-only, neither):";
        for(auto k:counts[j])cout<<" "<<k;
        cout<<" ; before symmetry:";for(auto k:raw[j])cout<<" "<<k;
        cout<<"\n";
    }
    cout<<"distinct neither profiles "<<distinct.size()<<endl;
}
'''

with tempfile.TemporaryDirectory(prefix="deletion18_", dir=".") as tmp:
    d = Path(tmp).resolve()
    (d/"run.cpp").write_text(src)
    subprocess.run(["g++", "-std=c++17", "-O3", str(d/"run.cpp"), "-o", str(d/"run")], check=True)
    subprocess.run([str(d/"run"), str(d/"profiles")], check=True)
    records = (d/"profiles").read_text().splitlines()

# Exact L and R suffice as representatives for all arms containing those guarantees:
# replacing either by a larger profile cannot remove a hub coloring.
import networkx as nx
L = nx.complete_bipartite_graph(3, 3)
L.remove_edge(0, 3)
L.add_edges_from([(0, 6), (3, 6)])
R = nx.disjoint_union(L, L)
R.add_edges_from([(6, 14), (13, 14)])
arms = [(L, 6), (R, 14)]
profiles = [((-1,), ()), ((1,), (-1,))]
for line in records:
    itv = iter(map(int, line.split()))
    x, a, rmask = (next(itv) for _ in range(3))
    o = tuple(next(itv) for _ in range(next(itv)))
    s = tuple(next(itv) for _ in range(next(itv)))
    G = nx.Graph(list(zip(itv, itv)))
    assert len(G) == 18 and all(k == 3 for _, k in G.degree())
    terminals = sorted(set(G[x]) - {a})
    G.remove_node(x)
    for t in terminals:
        cap, port = arms[int(bool(rmask & (1 << t)))]
        offset = max(G)+1
        G = nx.compose(G, nx.relabel_nodes(cap, lambda u: u+offset))
        G.add_edge(t, port+offset)
    profiles.append((o, s))
    arms.append((G, a))
    print("new profile", len(profiles)-1, "O", o, "S", s, "construction record", line)

passed = failed = 0
for ids in it.combinations_with_replacement(range(len(arms)), 3):
    support = set()
    for slots in ((0,0,0), (1,0,0), (0,1,0), (0,0,1)):
        support.update(1+sum(ws) for ws in it.product(*(profiles[i][s] for i,s in zip(ids,slots))))
    if max(ids) < 2:
        print("minimal triple", ids, "black-hub D", sorted(support))
    if support & {-2,0,2}:
        passed += 1
        continue
    failed += 1
    if failed != 1:
        continue
    G = nx.Graph()
    G.add_node(0)
    for i in ids:
        A, root = arms[i]
        m = {u: len(G)+j for j,u in enumerate(sorted(A))}
        G = nx.compose(G, nx.relabel_nodes(A, m))
        G.add_edge(0, m[root])
    assert nx.is_connected(G) and not nx.number_of_selfloops(G) and all(k == 3 for _,k in G.degree())
    print("FAILING TRIPLE", ids, "D", sorted(support), "order", len(G),
          "edges", sorted((min(u,v),max(u,v)) for u,v in G.edges()), flush=True)
    from pysat.solvers import Solver
    from pysat.card import CardEnc
    clauses = []
    for v in G:
        for u,w in it.combinations(G[v], 2):
            c = [u+1, v+1, w+1]
            clauses.extend([c, [-z for z in c]])
    lits = list(range(1, len(G)+1))
    lower = CardEnc.atleast(lits, bound=len(G)//2-1)
    upper = CardEnc.atmost(lits, bound=len(G)//2+1, top_id=lower.nv)
    with Solver(name="g4", bootstrap_with=clauses+lower.clauses+upper.clauses, with_proof=True) as solver:
        sat = solver.solve()
        assert not sat
        proof = solver.get_proof()
        print("independent unrestricted-hub CNF: UNSAT; refutation lines", len(proof),
              "last line", proof[-1])
print("profile triples passed", passed, "failed", failed)
```
