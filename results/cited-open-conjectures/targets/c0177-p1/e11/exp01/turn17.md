```python
# Close the finite base cases for the periodic-word pumping certificates.
# Both caps are independently relabelled; a reversed motif swaps the caps.
import base64, zlib, itertools, tempfile, pathlib, subprocess
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

blob="eNpVlG2P2jAMx9/3SznBLS6XdiniELedJqcDrTCQcgykQ5r23eekNOnegH/6O36K0/K4L5avH5qK5Xdeye/7Vuz67B1xV9Rf+hWgk38mU3JRHz6gRl/Uf4kIu+LlcQBPCoi4ePmD38A+7d/OWxTbRpsHm+yOkq1udrJ/uDtM9vEnMyZbASpFHooXdaiw5hqCfX/lGD/kundD8r93NfFk21M6e9km/+bM1BuGGnq7gKI5ejrgWgGwUkqwVPQdgMCrStSVd6YlDCqqiKIyMUT8WFv3RsCighN171bX8aziEdscqrvCr3oMFZwHP1zYijohGd6T3WuIyMPFhbNOoYRi/8R9xMHSuQct0SiiqBBC9Qp8QL7giKFBUZsnTs445g0tCJ7RpQZD3jL3G/KWnFU7XKqsPuxuM+jUQkAu0zQEcVjN0G4GM1c31P2PUpWWkQh+hsg+qREZiEe1XlYlUxxOmLNgE5GVViNCp2HChai7jMvKsJshNk4nVHLWccLmxWifGwwoC8gJUXszQ9JXnbE2+ooJQ1XW5iKlKpnPvEhrddirqUjLsHviYwt0wzznLcCtUtMiPdai2jSNT3He+9BCPeGN4+0HXH5yizkUWm4r2ii5tqC2su0+q8eqdfaJ3YhEM5Qa1gtYS4+jqig22Gk74s7OQ8HO5eUP6Al0D0+U743cr+x4N+KO04qybuGNjdILiAuMrfuKlHYyYHga7Ex4zgnjc77Y9450qjkg5o7O9l2ZOKtY1Vm+EehL2CmrpIX25szsrCCaPJz2xoh9uIUuOFfi3Ix5KeQd6DTPO8DJUK6K6WQ4LcOxatY8m7M2GvpKbkzK+Afs555g"
gs=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b64decode(blob)).splitlines()]
assert len(gs)==104
ops=list(itertools.combinations(range(5),2))
ends=[]
for i,g in enumerate(gs):
    p=tuple(sorted(u for u,d in g.degree() if d==2))
    autos=list(GraphMatcher(g,g).isomorphisms_iter())
    ends.extend((i,q) for q in itertools.permutations(p) if q==min(tuple(a[u] for u in q) for a in autos))
data=[str(len(gs))]
for g in gs:data.append(" ".join(map(str,[len(g),len(g.edges),*(u for e in g.edges for u in e)])))
data.append(str(len(ends)))
data.extend(" ".join(map(str,(i,*q))) for i,q in ends)
rules={"0":4,"00":3,"01":7,"07":4,"000":2,"001":6,"007":4,"010":4,"012":6,"014":4,"015":6,"017":6,"019":7,"070":4,"073":7}
for b,ss in [(2,"0000"),(5,"0001 0010 0109 0120 0150 0190"),(4,"0007 0014 0070 0101"),(3,"0011 0077 0104 0110 0114 0140 0707 0770")]:
    rules.update({s:b for s in ss.split()})
tasks=[(w,b) for w,b in rules.items() if (b-1)*len(w)>6]
data.append(str(len(tasks)));data.extend(f"{w} {b}" for w,b in tasks)
print("independently ordered caps",len(ends),"finite-base exponents beyond depth 6",
      sum(b-1-6//len(w) for w,b in tasks),flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;using A=array<int,5>;using V=array<U,4>;
int rad[]={1,1,2,3},P[]={1,10,100,1000,10000};vector<pair<int,int>>op;
auto t0=chrono::steady_clock::now();double sec(){return chrono::duration<double>(chrono::steady_clock::now()-t0).count();}
struct G{int n=0;A p;vector<pair<int,int>>e;};
vector<G>ends0;
G half(int i,string w){
    G g=ends0[i];for(char c:w){
        auto[a,b]=op[c-'0'];int x=g.n;g.e.emplace_back(g.p[a],x);g.e.emplace_back(x,x+1);g.e.emplace_back(x+1,g.p[b]);
        g.p[a]=x;g.p[b]=x+1;g.n+=2;
    }return g;
}
G join(G g,const G&h){
    int n=g.n;for(auto[u,v]:h.e)g.e.emplace_back(u+n,v+n);
    for(int i=0;i<5;i++)g.e.emplace_back(g.p[i],n+h.p[i]);g.n+=h.n;return g;
}
struct Solver{
    U M[4][64]{},all;A p;V occ{};int n;U bd=0;
    Solver(const G&g):p(g.p),n(g.n){
        assert(n<64);all=(U(1)<<n)-1;
        U adj[64]{};for(auto[u,v]:g.e){adj[u]|=U(1)<<v;adj[v]|=U(1)<<u;}
        for(int u=0;u<n;u++){
            U v=U(1)<<u;
            for(int r=1;r<=3;r++){U t=v;while(t){int j=__builtin_ctzll(t);t&=t-1;v|=adj[j];}M[r][u]=v;}
        }for(int i:p)bd|=M[1][i];
    }
    bool solve(U rem,V avail){
        if(!rem)return true;
        U a=avail[0],b=avail[1],c=avail[2],d=avail[3];
        if(rem&~(a|b|c|d))return false;
        U at2=(a&b)|(c&d)|((a|b)&(c|d)),at3=((a&b)&(c|d))|((c&d)&(a|b));
        U z=rem&~at2;if(!z)z=rem&~at3;if(!z)z=rem&~(a&b&c&d);if(!z)z=rem;
        int u=__builtin_ctzll(z);U v=U(1)<<u;
        for(int j=0;j<4;j++)if(v&avail[j]){
            V av=avail;av[j]&=~M[rad[j]][u];
            if(solve(rem^v,av)){occ[j]|=v;return true;}
        }return false;
    }
    vector<int> samples(){
        vector<int>out;V init={all,all,all,all};
        auto rec=[&](auto&self,int k,bool low,U rem,V av,V taken)->void{
            if(k==5){
                occ={};V far=av;far[3]&=~bd;
                if(!solve(rem,far)&&!solve(rem,av))return;
                for(int j=0;j<4;j++)occ[j]|=taken[j];
                int s=0,t=0;for(int i=0;i<5;i++){
                    int u=p[i];U v=U(1)<<u;
                    int a=(v&occ[2])?8:4*bool(v&occ[1])+2*bool(M[1][u]&occ[2]);
                    int d=bool(M[1][u]&occ[3]);s+=(a+d)*P[i];t+=((a<8?a^4:a)+d)*P[i];
                }out.push_back(s);if(s!=t)out.push_back(t);return;
            }
            int u=p[k];U v=U(1)<<u;
            for(int j=0;j<3;j++)if((low||j!=1)&&(av[j]&v)){
                auto a=av,h=taken;a[j]&=~M[rad[j]][u];h[j]|=v;self(self,k+1,low||j<2,rem^v,a,h);
            }
        };rec(rec,0,false,all,init,V{});return out;
    }
};
using Rows=vector<vector<int>>;
Rows gen(string w){Rows r;r.reserve(ends0.size());for(int i=0;i<int(ends0.size());i++)r.push_back(Solver(half(i,w)).samples());return r;}
struct Index{
    int n,K;vector<U>T;
    Index(const Rows&right):n(right.size()),K((n+63)/64),T(size_t(100000)*K){
        for(int i=0;i<n;i++)for(int s:right[i])T[s*K+i/64]|=U(1)<<(i%64);
        vector<U>V(T.size());
        for(int d:P){
            fill(V.begin(),V.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a/4!=b/4&&!(a&b&1)&&!(a>=8&&(b&2))&&!(b>=8&&(a&2)))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=V.data()+(s+a*d)*K,*src=T.data()+(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(V);
        }
    }
};
long long tested=0,full=0;
bool verify(const Rows&l,const Index&ix,const string&w,const string&z){
    vector<U>hit(ix.K);
    for(int i=0;i<int(l.size());i++){
        fill(hit.begin(),hit.end(),0);
        for(int s:l[i])for(int j=0;j<ix.K;j++)hit[j]|=ix.T[s*ix.K+j];
        for(int j=0;j<ix.K;j++){
            U miss=~hit[j];if(j==ix.K-1&&ix.n%64)miss&=(U(1)<<(ix.n%64))-1;
            for(;miss;miss&=miss-1){
                int b=64*j+__builtin_ctzll(miss);full++;
                Solver sol(join(half(i,w),half(b,z)));U all=sol.all;
                if(!sol.solve(all,V{all,all,all,all})){cout<<"ZERO "<<i<<" "<<w<<" "<<b<<" "<<z<<endl;return false;}
                for(int c=0;c<4;c++)for(U bits=sol.occ[c];bits;bits&=bits-1){
                    int u=__builtin_ctzll(bits);assert(__builtin_popcountll(sol.M[rad[c]][u]&sol.occ[c])==1);
                }
            }
        }
    }tested+=1LL*l.size()*ix.n;return true;
}
int main(){
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    int n;cin>>n;vector<G>seeds(n);for(G&g:seeds){int m;cin>>g.n>>m;for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}}
    cin>>n;for(int j=0,i;j<n;j++){cin>>i;G g=seeds[i];for(int&v:g.p)cin>>v;ends0.push_back(g);}
    int tasks;cin>>tasks;
    for(int task=0;task<tasks;task++){
        string w;int b;cin>>w>>b;
        map<string,Rows>cache;map<string,Index>indices;
        for(int e=1;e<b;e++)if(int(w.size())*e>6){
            string seq;for(int j=0;j<e;j++)seq+=w;
            int k=(e+1)/2*w.size();string a=seq.substr(0,k),c=seq.substr(k);reverse(c.begin(),c.end());
            if(!cache.count(a))cache.emplace(a,gen(a));
            if(!indices.count(c)){
                if(!cache.count(c))cache.emplace(c,gen(c));
                indices.try_emplace(c,cache.at(c));
            }
            if(!verify(cache.at(a),indices.at(c),a,c))return 0;
            cout<<"BASE "<<w<<" "<<e<<" cumul_rep_layouts "<<tested<<" unrestricted_fallbacks "<<full<<" seconds "<<sec()<<endl;
            if(sec()>215){cout<<"TRUNCATED after this base"<<endl;return 0;}
        }
    }cout<<"ALL finite bases passed"<<endl;
}
'''
def check(line):
    _,i,w,j,z=line.split()
    def half(h,s):
        idx,ports=ends[int(h)];g=gs[idx].copy();p=list(ports)
        for c in s:
            a,b=ops[int(c)];x=len(g);g.add_edges_from(((p[a],x),(x,x+1),(x+1,p[b])))
            p[a],p[b]=x,x+1
        return g,p
    l,p=half(i,w);r,q=half(j,z);g=nx.disjoint_union(l,r)
    g.add_edges_from((u,len(l)+v) for u,v in zip(p,q))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree()) and len(g)>10
    cs=[]
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row=[4*u+c+1 for c in range(4)]
        cs.append(row);cs.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v<u:cs.extend([-row[c],-(4*v+c+1)] for c,r in enumerate((1,1,2,3)) if d<=r)
    with Minisat22(bootstrap_with=cs) as sol: assert not sol.solve()
    print("INDEPENDENT UNSAT",ends[int(i)],w,ends[int(j)],z,"edges",sorted(g.edges()),flush=True)
with tempfile.TemporaryDirectory(prefix="motif-bases-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    (path/"in").write_text("\n".join(data)+"\n")
    with (path/"in").open() as f, subprocess.Popen([str(path/"s")],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("ZERO "):check(line)
        assert not proc.wait()
```
