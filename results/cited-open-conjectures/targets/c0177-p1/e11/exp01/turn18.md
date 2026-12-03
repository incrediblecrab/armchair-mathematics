```python
# Exhaust lengths 7 and 8. Sampled joint profiles are used only as positive
# certificates; every unresolved layout is solved on its full distance graph.
import base64, zlib, tempfile, pathlib, subprocess, itertools, time
from functools import lru_cache
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

blob="eNpVlG2P2jAMx9/3SznBLS6XdiniELedJqcDrTCQcgykQ5r23eekNOnegH/6O36K0/K4L5avH5qK5Xdeye/7Vuz67B1xV9Rf+hWgk38mU3JRHz6gRl/Uf4kIu+LlcQBPCoi4ePmD38A+7d/OWxTbRpsHm+yOkq1udrJ/uDtM9vEnMyZbASpFHooXdaiw5hqCfX/lGD/kundD8r93NfFk21M6e9km/+bM1BuGGnq7gKI5ejrgWgGwUkqwVPQdgMCrStSVd6YlDCqqiKIyMUT8WFv3RsCighN171bX8aziEdscqrvCr3oMFZwHP1zYijohGd6T3WuIyMPFhbNOoYRi/8R9xMHSuQct0SiiqBBC9Qp8QL7giKFBUZsnTs445g0tCJ7RpQZD3jL3G/KWnFU7XKqsPuxuM+jUQkAu0zQEcVjN0G4GM1c31P2PUpWWkQh+hsg+qREZiEe1XlYlUxxOmLNgE5GVViNCp2HChai7jMvKsJshNk4nVHLWccLmxWifGwwoC8gJUXszQ9JXnbE2+ooJQ1XW5iKlKpnPvEhrddirqUjLsHviYwt0wzznLcCtUtMiPdai2jSNT3He+9BCPeGN4+0HXH5yizkUWm4r2ii5tqC2su0+q8eqdfaJ3YhEM5Qa1gtYS4+jqig22Gk74s7OQ8HO5eUP6Al0D0+U743cr+x4N+KO04qybuGNjdILiAuMrfuKlHYyYHga7Ex4zgnjc77Y9450qjkg5o7O9l2ZOKtY1Vm+EehL2CmrpIX25szsrCCaPJz2xoh9uIUuOFfi3Ix5KeQd6DTPO8DJUK6K6WQ4LcOxatY8m7M2GvpKbkzK+Afs555g"
gs=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b64decode(blob)).splitlines()]
assert len(gs)==104
ops=list(itertools.combinations(range(5),2))
perms=list(itertools.permutations(range(5)))
@lru_cache(None)
def trace(w):
    if not w:return ()
    i=min((i for i in range(len(w)) if all(set(ops[w[j]]).isdisjoint(ops[w[i]]) for j in range(i))),key=w.__getitem__)
    return (w[i],)+trace(w[:i]+w[i+1:])
@lru_cache(None)
def reps(group,d):
    traces={trace(w) for w in itertools.product(range(10),repeat=d)}
    return sorted(w for w in traces if all(w<=trace(tuple(a[t] for t in w)) for a in group))
groups=[]
for g in gs:
    p=sorted(u for u,d in g.degree() if d==2)
    groups.append(tuple(sorted({tuple(ops.index(tuple(sorted((p.index(a[p[j]]),p.index(a[p[k]]))))) for j,k in ops)
                                for a in GraphMatcher(g,g).isomorphisms_iter()})))
words={d:[(i,w) for i,a in enumerate(groups) for w in reps(a,d)] for d in (3,4)}
print("representatives",[(d,len(v)) for d,v in words.items()],flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using A=array<int,5>;using V=array<U,4>;
const int R[]={1,1,2,3},P[]={1,10,100,1000,10000};
vector<pair<int,int>>op;vector<A>ps;int lo[120][1000],hi[120][100];
auto start=chrono::steady_clock::now();double secs(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
U low(int k){return k==64?~U(0):(U(1)<<k)-1;}
struct G{int n=0;A p;vector<pair<int,int>>e;};vector<G>seeds;
struct Half{int id,w,d;vector<int>rows;unsigned lowmask=0;int E=0;};vector<Half>level[5];
G build(const Half&h){
    G g=seeds[h.id];int div=1;for(int z=1;z<h.d;z++)div*=10;
    for(int z=0;z<h.d;z++,div/=10){
        auto[i,j]=op[h.w/div%10];int u=g.n;
        g.e.emplace_back(g.p[i],u);g.e.emplace_back(u,u+1);g.e.emplace_back(u+1,g.p[j]);
        g.p[i]=u;g.p[j]=u+1;g.n+=2;
    }return g;
}
G join(G a,const G&b,int k){
    int n=a.n;for(auto[u,v]:b.e)a.e.emplace_back(n+u,n+v);
    for(int i=0;i<5;i++)a.e.emplace_back(a.p[i],n+b.p[ps[k][i]]);
    a.n+=b.n;return a;
}
struct Solver{
    U M[4][64]{},all,bd=0;V occ{};A p;
    Solver(const G&g):all(low(g.n)),p(g.p){
        U adj[64]{};for(auto[u,v]:g.e){adj[u]|=U(1)<<v;adj[v]|=U(1)<<u;}
        for(int u=0;u<g.n;u++){
            U v=U(1)<<u;
            for(int r=1;r<=3;r++){U t=v;while(t){int j=__builtin_ctzll(t);t&=t-1;v|=adj[j];}M[r][u]=v;}
        }for(int u:p)bd|=M[1][u];
    }
    bool solve(U rem,V av){
        if(!rem)return true;
        U a=av[0],b=av[1],c=av[2],d=av[3];if(rem&~(a|b|c|d))return false;
        U z=rem&~((a&b)|(c&d)|((a|b)&(c|d)));
        if(!z)z=rem&~(((a&b)&(c|d))|((c&d)&(a|b)));if(!z)z=rem&~(a&b&c&d);if(!z)z=rem;
        int u=__builtin_ctzll(z);U v=U(1)<<u;
        for(int j=0;j<4;j++)if(v&av[j]){
            V a=av;a[j]&=~M[R[j]][u];if(solve(rem^v,a)){occ[j]|=v;return true;}
        }return false;
    }
    void sample(Half&h){
        int k=0;for(auto[i,j]:op){if(M[1][p[i]]>>p[j]&1)h.E|=1<<k;k++;}
        auto rec=[&](auto&self,int k,bool phase,U rem,V av,V taken)->void{
            if(k==5){
                occ={};V f=av;f[2]&=~bd;f[3]&=~bd;
                if(!solve(rem,f)){f[2]=av[2];if(!solve(rem,f)&&!solve(rem,av))return;}
                for(int c=0;c<4;c++)occ[c]|=taken[c];
                int s=0,t=0,m=0;bool allLow=true;
                for(int i=0;i<5;i++){
                    int u=p[i];U v=U(1)<<u;
                    int a=(v&occ[2])?8:4*bool(v&occ[1])+2*bool(M[1][u]&occ[2]);
                    int d=bool(M[1][u]&occ[3]);s+=(a+d)*P[i];t+=((a<8?a^4:a)+d)*P[i];
                    if(a>=8)allLow=false;else if(a&4)m|=1<<i;
                }
                h.rows.push_back(s);if(s!=t)h.rows.push_back(t);
                if(allLow)h.lowmask|=1u<<min(m,m^31);
                return;
            }
            int u=p[k];U v=U(1)<<u;
            for(int c=0;c<3;c++)if((phase||c!=1)&&(av[c]&v)){
                V a=av,t=taken;a[c]&=~M[R[c]][u];t[c]|=v;self(self,k+1,phase||c<2,rem^v,a,t);
            }
        };rec(rec,0,false,all,V{all,all,all,all},V{});
    }
};
struct Batch{
    int n,K;vector<U>T;
    Batch(const vector<Half>&v,int pos,int end):n(end-pos),K((n+63)/64),T(100000LL*K){
        for(int j=0;j<n;j++)for(int s:v[pos+j].rows)T[size_t(s)*K+j/64]|=U(1)<<(j%64);
        vector<U>h(T.size());
        for(int d:P){
            fill(h.begin(),h.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(a/4!=b/4&&!(a&b&1)&&!(a>=8&&(b&2))&&!(b>=8&&(a&2)))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=h.data()+size_t(s+a*d)*K,*src=T.data()+size_t(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(h);
        }
    }
};
struct Index{
    const vector<Half>&right;int n,ng,K0,K1;vector<U>L0,L1;array<U,2> univ[100000]{};
    Index(const vector<Half>&r):right(r),n(r.size()),ng((n+63)/64),K0((ng+63)/64),K1((K0+63)/64),
        L0(size_t(100000)*K0),L1(size_t(100000)*K1){
        vector<char> global(100000);
        for(int first=0;first<n;first+=2048){
            Batch b(r,first,min(n,first+2048));
            for(int s=0;s<100000;s++)for(int j=0;j<b.K;j++){
                int g=first/64+j;U v=b.T[size_t(s)*b.K+j];
                if(v==low(min(64,n-64*g)))L0[size_t(s)*K0+g/64]|=U(1)<<(g%64);
            }
        }
        for(int s=0;s<100000;s++){
            bool all=true;
            for(int j=0;j<K0;j++){
                if(L0[size_t(s)*K0+j]==low(min(64,ng-64*j)))L1[size_t(s)*K1+j/64]|=U(1)<<(j%64);
                else all=false;
            }global[s]=all;
        }
        for(int s=0;s<100000;s++)for(int k=0;k<120;k++)
            if(global[lo[k][s%1000]+hi[k][s/1000]])univ[s][k/64]|=U(1)<<(k%64);
        cout<<"right index "<<n<<" globally sufficient single labelled profiles "<<count(global.begin(),global.end(),char(1))
            <<" seconds "<<secs()<<endl;
    }
    bool run(vector<Half>&left,int dep){
        struct Req{int i,k,g;};
        vector<vector<Req>> deferred((n+2047)/2048);
        long long skips=0,nreq=0,fall=0;
        for(int i=0;i<int(left.size());i++){
            auto&a=left[i].rows;
            U hit0=0,hit1=0;
            for(int s:a){hit0|=univ[s][0];hit1|=univ[s][1];}
            skips+=__builtin_popcountll(hit0)+__builtin_popcountll(hit1);
            if(hit0==~U(0)&&hit1==low(56))continue;
            vector<int>cache(a.size());
            for(int w=0;w<2;w++)for(U bits=(w?low(56)&~hit1:~hit0);bits;bits&=bits-1){
                int k=64*w+__builtin_ctzll(bits),have=0;
                auto get=[&](int t){
                    if(t==have){int s=a[have];cache[have++]=lo[k][s%1000]+hi[k][s/1000];}return cache[t];
                };
                for(int h=0;h<K1;h++){
                    U high=low(min(64,K0-64*h));
                    for(int t=0;high&&t<int(a.size());t++)high&=~L1[size_t(get(t))*K1+h];
                    for(;high;high&=high-1){
                        int j=64*h+__builtin_ctzll(high);U mid=low(min(64,ng-64*j));
                        for(int t=0;mid&&t<int(a.size());t++)mid&=~L0[size_t(get(t))*K0+j];
                        for(;mid;mid&=mid-1){int g=64*j+__builtin_ctzll(mid);deferred[g/32].push_back({i,k,g});nreq++;}
                    }
                }
            }
            if((i%2048)==0&&(nreq>6000000||secs()>224)){
                cout<<"TRUNCATED depth "<<dep<<" processed "<<i+1<<"/"<<left.size()<<" pending group checks "<<nreq<<endl;return false;
            }
        }
        for(int b=0;b<int(deferred.size());b++)if(!deferred[b].empty()){
            int pos=b*2048;Batch ix(right,pos,min(pos+2048,n));
            for(auto [i,k,g]:deferred[b]){
                U v=low(min(64,n-64*g));int j=g%32;
                for(int s:left[i].rows){
                    int z=lo[k][s%1000]+hi[k][s/1000];v&=~ix.T[size_t(z)*ix.K+j];if(!v)break;
                }
                for(;v;v&=v-1){
                    int ri=g*64+__builtin_ctzll(v);fall++;
                    auto&l=left[i];auto&r=right[ri];G gr=join(build(l),build(r),k);
                    Solver f(gr);U u=f.all;
                    if(!f.solve(u,V{u,u,u,u})){
                        cout<<"ZERO "<<l.id<<" "<<l.w<<" "<<l.d<<" "<<r.id<<" "<<r.w<<" "<<r.d<<" "<<k<<endl;return false;
                    }
                    for(int c=0;c<4;c++)for(U x=f.occ[c];x;x&=x-1)
                        assert(__builtin_popcountll(f.M[R[c]][__builtin_ctzll(x)]&f.occ[c])==1);
                }
            }
        }
        cout<<"COMPLETE depth "<<dep<<" representative-layouts "<<120LL*left.size()*n
            <<" single-row-universal orientations "<<skips<<" deferred groups "<<nreq<<" full fallbacks "<<fall<<" seconds "<<secs()<<endl;return true;
    }
};
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    A p={0,1,2,3,4};do{
        int k=ps.size();ps.push_back(p);
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)lo[k][s]+=(v%10)*P[p[j]];}
        for(int s=0;s<100;s++)hi[k][s]=(s%10)*P[p[3]]+(s/10)*P[p[4]];
    }while(next_permutation(p.begin(),p.end()));
    int n;cin>>n;seeds.resize(n);
    for(auto&g:seeds){int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}}
    for(int d:{3,4}){
        int m;cin>>m;level[d].reserve(m);long long sum=0;
        for(int j=0,id,w;j<m;j++){
            cin>>id>>w;Half h{id,w,d};Solver(build(h)).sample(h);sum+=h.rows.size();level[d].push_back(move(h));
        }
        cout<<"half-depth "<<d<<" sampled joint witnesses "<<sum<<" seconds "<<secs()<<endl;
    }
    sort(level[4].begin(),level[4].end(),[](const Half&a,const Half&b){
        if(a.E!=b.E)return a.E<b.E;if(a.lowmask!=b.lowmask)return a.lowmask<b.lowmask;
        return a.rows.size()<b.rows.size();
    });
    Index ix(level[4]);if(ix.run(level[3],7))ix.run(level[4],8);
}
'''
def verify(line):
    i,w,d,j,z,e,k=map(int,line.split()[1:])
    def half(i,w,d):
        g=gs[i].copy();p=sorted(u for u,v in g.degree() if v==2)
        for t in str(w).zfill(d):
            a,b=ops[int(t)];x=len(g)
            g.add_edges_from(((p[a],x),(x,x+1),(x+1,p[b])))
            p[a],p[b]=x,x+1
        return g,p
    l,p=half(i,w,d);r,q=half(j,z,e)
    g=nx.disjoint_union(l,r)
    g.add_edges_from((p[t],len(l)+q[perms[k][t]]) for t in range(5))
    assert nx.is_connected(g) and all(a==3 for _,a in g.degree()) and len(g)>10
    cs=[]
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row=[4*u+c+1 for c in range(4)]
        cs.append(row);cs.extend([-a,-b] for a,b in itertools.combinations(row,2))
        for v,h in ds.items():
            if v<u:cs.extend([-row[c],-(4*v+c+1)] for c,r in enumerate((1,1,2,3)) if h<=r)
    with Minisat22(bootstrap_with=cs) as sol: assert not sol.solve()
    print("INDEPENDENT UNSAT",len(cs),"clauses","edges",sorted(g.edges()),flush=True)
with tempfile.TemporaryDirectory(prefix="depth-eight-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    with (path/"in").open("w") as f:
        print(len(gs),file=f)
        for g in gs:
            print(len(g),len(g.edges),*sorted(u for u,d in g.degree() if d==2),*(u for e in g.edges for u in e),file=f)
        for d in (3,4):
            print(len(words[d]),file=f)
            for i,w in words[d]:print(i,int("".join(map(str,w))),file=f)
    with (path/"in").open() as f, subprocess.Popen([str(path/"s")],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            print(line.rstrip(),flush=True)
            if line.startswith("ZERO "):verify(line)
        assert not proc.wait()
```
