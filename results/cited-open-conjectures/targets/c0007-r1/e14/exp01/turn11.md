```python
from itertools import combinations as C, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess
import networkx as nx
from pysat.solvers import Solver

start = monotonic()
library = sorted((int(x,16) for x in """
1eccc71fc0804068211c87cd018406200ff4139
1ecf9042488698260a1a124022d13cc490e11ed
1ecf904249309850c2189240239139c490e11cd
1ecf904249309850c2189240239139c490e11cf
1ecf904249309850c2189240639039c490e11cf
1ecf904286489810e4c5122021b13d4488e10dd
1ecf9042864898260a1c126021d13cc488e10ed
1ecf914249309850c2189240239139c490e11cd
1ecf944249309850c2189240239139c490e11cd
1f4c766025188c5843088940139299c250e09cd
1fbc2128525386218a80079c072500e0396a01f
1fc45c2246478c230a80071c072500e0396a41f
1fc45c2246478c230a80071c072500e0796a01f
""".split()),key=lambda x:(x.bit_count(),x))

# Fix a degree-six anchor u, its 18 red neighbours A, and a RED pair
# x,y among its six blue neighbours. Such a pair is necessary: otherwise
# those six vertices alone make a blue K6. A red K5 inside A+x+y
# exists exactly when A outside N_B(x) union N_B(y) has a red triangle.
# Minimal cut blockers are precisely bipartitions of a minimal triangle
# transversal of A. Test the order of ALL 21 vertices, including u.
def graph(n,h):
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(p for i,p in enumerate(C(range(n),2)) if h>>i&1)
    return G

E=list(C(range(12),2))
v={e:i+1 for i,e in enumerate(E)}
F=[[v[a,b],v[a,c],v[b,c]] for a,b,c in C(range(12),3)]
F += [[-v[a,f],-v[b,f],-v[b,e],-v[c,e],-v[c,d]] for a,b,c,d,e,f in C(range(12),6)]
types=[]
with Solver(name="g4",bootstrap_with=F) as s:
    while s.solve():
        m=s.get_model()[:66]
        h=sum(1<<j for j,t in enumerate(m) if t>0)
        s.add_clause([-t for t in m])
        H=graph(12,h)
        for rep,aut,seqs in types:
            gm=nx.isomorphism.GraphMatcher(H,rep)
            if gm.is_isomorphic():
                seqs.append(tuple(gm.mapping[i] for i in range(12)))
                break
        else:
            aut=[tuple(f[i] for i in range(12)) for f in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
            types.append((H,aut,[tuple(range(12))]))
assert sum(len(seqs) for _,_,seqs in types)==301

data=[str(len(library))]
for gid,h in enumerate(library):
    G=graph(18,h)
    B=[sum(1<<j for j in G[i]) for i in G]
    root=next(i for i in range(18) if len(G[i])==5)
    N=sorted(G[root])
    T=sorted(set(G)-set(N)-{root})
    A=G.subgraph(T)
    rep,aut,seqs=next(t for t in types if nx.is_isomorphic(t[0],A))
    gm=nx.isomorphism.GraphMatcher(rep,A)
    assert gm.is_isomorphic()
    rep_to_A=tuple(gm.mapping[i] for i in range(12))
    # Quotient maps to an ordered T only by automorphisms of the whole
    # rooted 18-wing. Retain one actual original-label order per orbit.
    naut=[p for p in permutations(range(5)) if all(
        G.has_edge(N[i],N[j])==G.has_edge(N[p[i]],N[p[j]]) for i,j in C(range(5),2))]
    variants={}
    for p in aut:
        mp=tuple(rep_to_A[p[i]] for i in range(12))
        w=tuple(sum(1<<j for j,x in enumerate(mp) if G.has_edge(x,y)) for y in N)
        signature=min(tuple(w[i] for i in q) for q in naut)
        variants.setdefault(signature,mp)
    jobs=[tuple(mp[i] for i in seq) for seq in seqs for mp in variants.values()]
    data.append(" ".join(map(str,(gid,root,*B,len(jobs)))))
    data.extend(" ".join(map(str,q)) for q in jobs)
    print("18-wing",gid,hex(h),"T orders modulo rooted-wing symmetry",len(jobs),flush=True)

src=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,21>;
const int all=(1<<18)-1;
int pc(int x){return __builtin_popcount((unsigned)x);}
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
int prior(int x){return x?(1<<(31-__builtin_clz((unsigned)x)))-1:0;}
bool step(int S,int D,int H,int& d,int& h){
    if((S&(S-1))&H)return false;
    d=D|S;h=H|(S&prior(S&D));return true;
}
bool ordered(const Row& B,const int* a,int n){
    int D=0,H=0;
    for(int i=0;i<n;i++){
        int S=0,d,h;
        for(int j=0;j<i;j++)if(B[a[i]]&(1<<a[j]))S|=1<<j;
        if(!step(S,D,H,d,h))return false;
        D=d;H=h;
    }
    return true;
}
void edge(Row& B,int i,int j){B[i]|=1<<j;B[j]|=1<<i;}
struct Search{
    Row B{};int root,gid,T[12],ns[21]{},order1[18],order2[18],old[18]{},tw[6],nt,rem,sgap[18]{};
    int nb1[18]{},nb2[18]{};
    set<array<int,18>> uniqueOrders;
    vector<int> trans,ok=vector<int>(1<<18);
    vector<unsigned char> redmax=vector<unsigned char>(1<<18);
    vector<int> used;
    map<int,int> mins;
    long long partitions=0,jointChecks=0,allOrders=0;
    void init(){
        int e=0;for(int z:B)e+=pc(z);assert(e==116||e==118);
        for(int m=1;m<=all;m++){
            int b=lo(m),r=m^b;
            redmax[m]=max(int(redmax[r]),1+redmax[r&~B[ix(b)]]);
        }
        assert(redmax[all]==3);
        for(int m=0;m<=all;m++)if(redmax[all^m]<=2){
            bool minimal=true;
            for(int q=m;q;q^=lo(q))if(redmax[(all^m)|lo(q)]<=2){minimal=false;break;}
            if(minimal)trans.push_back(m);
        }
        sort(trans.begin(),trans.end(),[](int a,int b){return pc(a)!=pc(b)?pc(a)<pc(b):a<b;});
        nt=rem=0;
        int outside=B[root]|(1<<root);
        for(int q=outside;q;q^=lo(q)){
            int v=ix(q);
            if((B[v]|(1<<v))==(B[root]|(1<<root)))tw[nt++]=v;
            else{
                for(int r=rem;r;r^=lo(r)){
                    int j=ix(r);
                    if((B[j]|(1<<j))==(B[v]|(1<<v)))old[v]|=1<<j;
                }
                rem|=1<<v;
            }
        }
        cout<<"transversal_sizes "<<gid;
        map<int,int> hist;for(int m:trans)hist[pc(m)]++;
        for(auto [k,v]:hist)cout<<" "<<k<<":"<<v;cout<<endl;
    }
    void toggle(int* n,int v,int p){for(int q=B[v];q;q^=lo(q))n[ix(q)]^=1<<p;}
    void subsets(int m,int allowed,int g,const int* pair){
        if(!ok[m])used.push_back(m);
        ok[m]|=1<<g;
        while(allowed){
            int b=lo(allowed);allowed^=b;
            subsets(m|b,allowed&pair[ix(b)],g,pair);
        }
    }
    void domains(){
        // For each gap, all forbidden neighbourhoods of a single added
        // vertex have size one or two, since AP6 has maximum degree two.
        int ban[19]{},adj[19][18];
        for(auto& row:adj)fill(begin(row),end(row),all);
        int pat[5][2]={{0,5},{1,5},{1,4},{2,4},{2,3}};
        for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)
        for(int c=b+1;c<18;c++)for(int d=c+1;d<18;d++)for(int e=d+1;e<18;e++){
            int p[]={a,b,c,d,e};
            for(int j=0;j<6;j++){
                int w[6],req=0;bool hit=true;
                for(int i=0;i<6;i++)w[i]=i==j?-1:order2[p[i-(i>j)]];
                for(auto& ab:pat){
                    int x=w[ab[0]],y=w[ab[1]];
                    if(min(x,y)<0)req|=1<<max(x,y);
                    else if(!(B[x]&(1<<y))){hit=false;break;}
                }
                if(!hit)continue;
                for(int g=j?p[j-1]+1:0;g<=(j==5?18:p[j]);g++){
                    if(pc(req)==1)ban[g]|=req;
                    else{
                        int x=ix(req),y=ix(req^lo(req));
                        adj[g][x]&=~(1<<y);adj[g][y]&=~(1<<x);
                    }
                }
            }
        }
        for(int g=0;g<=18;g++)subsets(0,all&~ban[g],g,adj[g]);
    }
    bool insert_pair(int x,int y){
        Row G=B;edge(G,18,20);edge(G,19,20);
        for(int q=x;q;q^=lo(q))edge(G,18,ix(q));
        for(int q=y;q;q^=lo(q))edge(G,19,ix(q));
        int a[20],b[21];
        for(int p=ok[x];p;p^=lo(p))for(int q=ok[y];q;q^=lo(q)){
            int i=ix(p),j=ix(q);
            for(int reverse=0;reverse<1+(i==j);reverse++){
                int n=0;
                for(int k=0;k<=18;k++){
                    if(k==i&&(!reverse||i!=j))a[n++]=18;
                    if(k==j)a[n++]=19;
                    if(k==i&&reverse)a[n++]=18;
                    if(k<18)a[n++]=order2[k];
                }
                if(!ordered(G,a,20))continue;
                for(int g=0;g<=20;g++){
                    for(int t=0;t<21;t++)b[t]=t==g?20:a[t-(t>g)];
                    if(ordered(G,b,21))return true;
                }
            }
        }
        return false;
    }
    void order(){
        allOrders++;
        array<int,18> sig{};
        for(int i=0;i<18;i++)for(int j=0;j<i;j++)if(B[order2[i]]&(1<<order2[j]))sig[i]|=1<<j;
        if(!uniqueOrders.insert(sig).second)return;
        assert(ordered(B,order2,18));
        domains();
        int val=99;
        for(int u:trans){
            bool found=false;
            for(int x=u;;x=(x-1)&u){
                int y=u^x;
                if(x<=y&&ok[x]&&ok[y]){
                    partitions++;jointChecks++;
                    if(insert_pair(x,y)){found=true;break;}
                }
                if(!x)break;
            }
            if(found){val=pc(u);break;}
        }
        mins[val]++;
        for(int h:used)ok[h]=0;used.clear();
    }
    void merge(int p,int m,int t,int D,int H){
        if(p==m&&t==nt){order();return;}
        for(int mode=0;mode<2;mode++){
            if(mode==0?t==nt:p==m)continue;
            int v=mode==0?tw[t]:order1[p],d,h;
            if(!step(nb2[v],D,H,d,h))continue;
            order2[p+t]=v;toggle(nb2,v,p+t);
            merge(p+(mode==1),m,t+(mode==0),d,h);toggle(nb2,v,p+t);
        }
    }
    void dfs(int p,int r,int n,int D,int H){
        if(p==12&&!r){merge(0,n,0,0,0);return;}
        int domain=p<12?1<<T[p]:0;
        for(int q=r;q;q^=lo(q)){
            int v=ix(q),g=sgap[v]>>p;if(!g)return;
            if((g&1)&&!(r&old[v]))domain|=1<<v;
        }
        for(int q=domain;q;q^=lo(q)){
            int v=ix(q),d,h;
            if(!step(nb1[v],D,H,d,h))continue;
            order1[n]=v;toggle(nb1,v,n);
            dfs(p+!(r&(1<<v)),r&~(1<<v),n+1,d,h);toggle(nb1,v,n);
        }
    }
    void job(){
        for(int q=rem;q;q^=lo(q)){
            int v=ix(q);sgap[v]=0;int a[13];
            for(int g=0;g<=12;g++){
                for(int j=0;j<13;j++)a[j]=j==g?v:T[j-(j>g)];
                if(ordered(B,a,13))sgap[v]|=1<<g;
            }
            if(!sgap[v])return;
        }
        dfs(0,rem,0,0,0);
    }
};
int main(){
    int n;cin>>n;auto st=chrono::steady_clock::now();
    for(int j=0;j<n;j++){
        Search s;int jobs;cin>>s.gid>>s.root;
        for(int i=0;i<18;i++)cin>>s.B[i];cin>>jobs;s.init();
        int done=0;
        for(;done<jobs;done++){
            for(int& v:s.T)cin>>v;s.job();
            if(chrono::duration<double>(chrono::steady_clock::now()-st).count()>195){done++;break;}
        }
        cout<<"wing "<<s.gid<<" jobs "<<done<<"/"<<jobs<<" successful_orders_mod_twin_pruning "<<s.allOrders
            <<" distinct_ordered_masks "<<s.uniqueOrders.size()<<" candidate_partitions_tested "<<s.partitions
            <<" least_jointly_orderable_cut_cost_frequency";
        for(auto [k,v]:s.mins)cout<<" "<<k<<":"<<v;cout<<endl;
        if(done!=jobs)break;
    }
}
'''
with TemporaryDirectory() as tmp:
    exe=str(Path(tmp)/"redpair")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],input="\n".join(data)+"\n",text=True,check=True,timeout=238)
print("99 means no jointly orderable minimal cut blocker, not a cutoff; elapsed",round(monotonic()-start,2))
```
