```python
# Test two independently chosen periodic blocks in the SAME word, not just
# powers of one motif. Also allow either block to be two constant runs.
# The previously certified strip substitutions reduce these to finite bases.
import base64, zlib, itertools, tempfile, pathlib, subprocess, time
from functools import lru_cache
from collections import Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22, Glucose3

blob="eNpVlG2P2jAMx9/3SznBLS6XdiniELedJqcDrTCQcgykQ5r23eekNOnegH/6O36K0/K4L5avH5qK5Xdeye/7Vuz67B1xV9Rf+hWgk38mU3JRHz6gRl/Uf4kIu+LlcQBPCoi4ePmD38A+7d/OWxTbRpsHm+yOkq1udrJ/uDtM9vEnMyZbASpFHooXdaiw5hqCfX/lGD/kundD8r93NfFk21M6e9km/+bM1BuGGnq7gKI5ejrgWgGwUkqwVPQdgMCrStSVd6YlDCqqiKIyMUT8WFv3RsCighN171bX8aziEdscqrvCr3oMFZwHP1zYijohGd6T3WuIyMPFhbNOoYRi/8R9xMHSuQct0SiiqBBC9Qp8QL7giKFBUZsnTs445g0tCJ7RpQZD3jL3G/KWnFU7XKqsPuxuM+jUQkAu0zQEcVjN0G4GM1c31P2PUpWWkQh+hsg+qREZiEe1XlYlUxxOmLNgE5GVViNCp2HChai7jMvKsJshNk4nVHLWccLmxWifGwwoC8gJUXszQ9JXnbE2+ooJQ1XW5iKlKpnPvEhrddirqUjLsHviYwt0wzznLcCtUtMiPdai2jSNT3He+9BCPeGN4+0HXH5yizkUWm4r2ii5tqC2su0+q8eqdfaJ3YhEM5Qa1gtYS4+jqig22Gk74s7OQ8HO5eUP6Al0D0+U743cr+x4N+KO04qybuGNjdILiAuMrfuKlHYyYHga7Ex4zgnjc77Y9450qjkg5o7O9l2ZOKtY1Vm+EehL2CmrpIX25szsrCCaPJz2xoh9uIUuOFfi3Ix5KeQd6DTPO8DJUK6K6WQ4LcOxatY8m7M2GvpKbkzK+Afs555g"
gs=[nx.from_graph6_bytes(s) for s in zlib.decompress(base64.b64decode(blob)).splitlines()]
assert len(gs)==104
ops=tuple(itertools.combinations(range(5),2))
ps=tuple(itertools.permutations(range(5)))
rename=tuple(tuple(ops.index(tuple(sorted((p[i],p[j])))) for i,j in ops) for p in ps)
rad=(1,1,2,3)
def half(i,w):
    g=gs[i].copy()
    p=sorted(u for u,d in g.degree() if d==2)
    for k in w:
        a,b=ops[k];x=len(g)
        g.add_edges_from(((p[a],x),(x,x+1),(x+1,p[b])))
        p[a],p[b]=x,x+1
    return g,p
def closure(i,w,j,z,k):
    a,p=half(i,w);b,q=half(j,z)
    g=nx.disjoint_union(a,b)
    cut=p+[len(a)+q[ps[k][t]] for t in range(5)]
    g.add_edges_from(zip(cut[:5],cut[5:]))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    cs=[]
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row=[4*u+c+1 for c in range(4)]
        cs.append(row);cs.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v<u:cs.extend([-row[c],-(4*v+c+1)] for c,r in enumerate(rad) if d<=r)
    return g,cut,cs

# Independently count the nonempty forced-D control, with its graph6
# encoding and individual port frequencies rather than just a SAT verdict.
g,cut,cs=closure(0,(1,),18,(),20)
hist=Counter()
with Minisat22(bootstrap_with=cs) as s:
    while s.solve():
        m=set(s.get_model())
        chosen=[next(4*u+c+1 for c in range(4) if 4*u+c+1 in m) for u in g]
        hist[tuple(u for u in cut if 4*u+4 in m)]+=1
        s.add_clause([-x for x in chosen])
print("forced-D control",nx.to_graph6_bytes(g,header=False).decode().strip(),
      "cut",cut,"bijection",ps[20],"number of labelled colourings by exact D-port set",dict(sorted(hist.items())),
      flush=True)
assert hist and () not in hist

# b means the lifting test succeeded from a copies to b copies for some
# 1 <= a < b. A possible end permutation is absorbed by relabelling that
# exterior half, which stays in the same family. Include both orientations.
B={"0":4,"00":3,"01":7,"07":4,"000":2,"001":6,"007":4,"010":4,"012":6,
   "014":4,"015":6,"017":6,"019":7,"070":4,"073":7}
base=set()
for k in (1,2,3):
    for w in itertools.product(range(10),repeat=k):
        key=min(tuple(p[c] for c in v) for v in (w,w[::-1]) for p in rename)
        b=B["".join(map(str,key))]
        base.update(w*t for t in range(1,b))
# Identity-end-map rule (one rung -> five) reduces any positive constant
# run to length 1..4 without touching the rail names of another run.
base.update((i,)*a+(j,)*b for i,j in itertools.permutations(range(10),2)
            for a in range(1,5) for b in range(1,5))
base.update((i,)*a for i in range(10) for a in range(1,5))
mask=[(1<<i)|(1<<j) for i,j in ops]
@lru_cache(None)
def trace(w):
    if not w:return ()
    used=0;best=None
    for i,c in enumerate(w):
        if not (used&mask[c]) and (best is None or c<w[best]):best=i
        used|=mask[c]
    return (w[best],)+trace(w[:best]+w[best+1:])
traces=sorted({trace(w) for w in base})
@lru_cache(None)
def reps(group):
    return [w for w in traces if all(w<=trace(tuple(p[c] for c in w)) for p in group)]
words=[]
for i,g in enumerate(gs):
    p=sorted(u for u,d in g.degree() if d==2)
    group=tuple(sorted({rename[ps.index(tuple(p.index(a[u]) for u in p))]
                        for a in GraphMatcher(g,g).isomorphisms_iter()}))
    words.extend((i,w) for w in reps(group))
print("finite half-words",len(base),"commutation traces",len(traces),"ordered half representatives",len(words),
      "max half-length",max(map(len,base)),"labelled base layouts",120*(104*len(base))**2,flush=True)

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;using A=array<int,5>;using V=array<U,4>;
int R[]={1,1,2,3},P[]={1,10,100,1000,10000},lo[120][1000],hi[120][100];vector<pair<int,int>>op;
U low(int k){return k==64?~U(0):(U(1)<<k)-1;}
auto start=chrono::steady_clock::now();double sec(){return chrono::duration<double>(chrono::steady_clock::now()-start).count();}
struct G{int n=0;A p;vector<pair<int,int>>e;};
struct H{int index,E=0;unsigned lowmask=0;vector<int>a;};
struct S{
    U M[4][64]{},all,bd=0;V occ{};A p;
    S(const G&g):all(low(g.n)),p(g.p){
        assert(g.n<64);U adj[64]{};for(auto[u,v]:g.e){adj[u]|=U(1)<<v;adj[v]|=U(1)<<u;}
        for(int u=0;u<g.n;u++){
            U v=U(1)<<u;for(int r=1;r<=3;r++){
                U t=v;while(t){v|=adj[__builtin_ctzll(t)];t&=t-1;}M[r][u]=v;
            }
        }for(int u:p)bd|=M[1][u];
    }
    bool solve(U rem,V av){
        if(!rem)return true;U a=av[0],b=av[1],c=av[2],d=av[3];
        if(rem&~(a|b|c|d))return false;
        U z=rem&~((a&b)|(c&d)|((a|b)&(c|d)));
        if(!z)z=rem&~(((a&b)&(c|d))|((c&d)&(a|b)));if(!z)z=rem&~(a&b&c&d);if(!z)z=rem;
        int u=__builtin_ctzll(z);U v=U(1)<<u;
        for(int j=0;j<4;j++)if(v&av[j]){
            V a=av;a[j]&=~M[R[j]][u];
            if(solve(rem^v,a)){occ[j]|=v;return true;}
        }return false;
    }
    void sample(H&h){
        int k=0;for(auto[i,j]:op){if(M[1][p[i]]>>p[j]&1)h.E|=1<<k;k++;}
        auto rec=[&](auto&self,int k,bool phase,U rem,V av,V taken)->void{
            if(k==5){
                occ={};V f=av;f[2]&=~bd;f[3]&=~bd;
                if(!solve(rem,f)){f[2]=av[2];if(!solve(rem,f)&&!solve(rem,av))return;}
                for(int c=0;c<4;c++)occ[c]|=taken[c];
                int s=0,t=0,m=0;bool ll=true;
                for(int i=0;i<5;i++){
                    int u=p[i];U v=U(1)<<u;
                    int a=(v&occ[2])?8:4*bool(v&occ[1])+2*bool(M[1][u]&occ[2]);
                    int d=bool(M[1][u]&occ[3]);s+=(a+d)*P[i];t+=((a<8?a^4:a)+d)*P[i];
                    if(a>=8)ll=false;else if(a&4)m|=1<<i;
                }
                h.a.push_back(s);if(s!=t)h.a.push_back(t);if(ll)h.lowmask|=1u<<min(m,m^31);return;
            }
            int u=p[k];U v=U(1)<<u;
            for(int c=0;c<3;c++)if((phase||c!=1)&&(av[c]&v)){
                V a=av,t=taken;a[c]&=~M[R[c]][u];t[c]|=v;self(self,k+1,phase||c<2,rem^v,a,t);
            }
        };rec(rec,0,false,all,V{all,all,all,all},V{});
        h.a.shrink_to_fit();
    }
};
struct Batch{
    int n,K;vector<U>T;
    Batch(const vector<H>&r,int first,int end):n(end-first),K((n+63)/64),T(size_t(100000)*K){
        for(int j=0;j<n;j++)for(int s:r[first+j].a)T[size_t(s)*K+j/64]|=U(1)<<(j%64);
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
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    A p={0,1,2,3,4};int k=0;do{
        for(int s=0;s<1000;s++){int v=s;for(int j=0;j<3;j++,v/=10)lo[k][s]+=v%10*P[p[j]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P[p[3]]+s/10*P[p[4]];k++;
    }while(next_permutation(p.begin(),p.end()));
    int n;cin>>n;vector<G>gs(n);
    for(auto&g:gs){int m;cin>>g.n>>m;for(int&u:g.p)cin>>u;for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}}
    cin>>n;vector<H>r(n);long long sum=0;
    for(int i=0;i<n;i++){
        int id;string w;cin>>id>>w;G g=gs[id];for(char c:w){
            auto[a,b]=op[c-'0'];int x=g.n;g.e.emplace_back(g.p[a],x);g.e.emplace_back(x,x+1);g.e.emplace_back(x+1,g.p[b]);
            g.p[a]=x;g.p[b]=x+1;g.n+=2;
        }
        r[i].index=i;S(g).sample(r[i]);sum+=r[i].a.size();
    }
    sort(r.begin(),r.end(),[](const H&a,const H&b){
        if(a.E!=b.E)return a.E<b.E;if(a.lowmask!=b.lowmask)return a.lowmask<b.lowmask;
        return a.a.size()<b.a.size();
    });
    cout<<"joint witnesses "<<sum<<" seconds "<<sec()<<endl;
    int ng=(n+63)/64,K=(ng+63)/64,J=(K+63)/64;vector<U>L(size_t(100000)*K),T(size_t(100000)*J);
    vector<array<U,2>>uv(100000);vector<char>global(100000);
    for(int first=0;first<n;first+=2048){
        Batch b(r,first,min(n,first+2048));for(int s=0;s<100000;s++)for(int j=0;j<b.K;j++){
            int g=first/64+j;if(b.T[size_t(s)*b.K+j]==low(min(64,n-64*g)))L[size_t(s)*K+g/64]|=U(1)<<(g%64);
        }
    }
    for(int s=0;s<100000;s++){
        global[s]=1;for(int j=0;j<K;j++)if(L[size_t(s)*K+j]==low(min(64,ng-64*j)))T[size_t(s)*J+j/64]|=U(1)<<(j%64);
            else global[s]=0;
    }
    for(int s=0;s<100000;s++)for(int k=0;k<120;k++)if(global[lo[k][s%1000]+hi[k][s/1000]])uv[s][k/64]|=U(1)<<(k%64);
    cout<<"universal single profiles "<<count(global.begin(),global.end(),char(1))<<" seconds "<<sec()<<endl;
    struct Q{int i,k,g;};vector<vector<Q>>pending((n+2047)/2048);
    long long deferred=0,fallback=0;
    for(int i=0;i<n;i++){
        const auto&a=r[i].a;U h0=0,h1=0;for(int s:a){h0|=uv[s][0];h1|=uv[s][1];}
        if(h0!=~U(0)||h1!=low(56)){
            vector<int>cache(a.size());
            for(int w=0;w<2;w++)for(U bits=(w?low(56)&~h1:~h0);bits;bits&=bits-1){
                int k=64*w+__builtin_ctzll(bits),have=0;
                auto get=[&](int t){if(t==have){int v=a[have];cache[have++]=lo[k][v%1000]+hi[k][v/1000];}return cache[t];};
                for(int h=0;h<J;h++){
                    U high=low(min(64,K-64*h));
                    for(int t=0;high&&t<int(a.size());t++)high&=~T[size_t(get(t))*J+h];
                    for(;high;high&=high-1){
                        int j=64*h+__builtin_ctzll(high);U mid=low(min(64,ng-64*j));
                        for(int t=0;mid&&t<int(a.size());t++)mid&=~L[size_t(get(t))*K+j];
                        for(;mid;mid&=mid-1){int g=64*j+__builtin_ctzll(mid);pending[g/32].push_back({i,k,g});deferred++;}
                    }
                }
            }
        }
        if(i%2048==0&&(sec()>217||deferred>8000000)){
            cout<<"TRUNCATED partial left scan "<<i+1<<"/"<<n<<" unresolved groups "<<deferred<<endl;return 0;
        }
    }
    for(int b=0;b<int(pending.size());b++)if(!pending[b].empty()){
        int first=b*2048;Batch ix(r,first,min(n,first+2048));
        for(auto[i,k,g]:pending[b]){
            U v=low(min(64,n-64*g));for(int s:r[i].a){
                int z=lo[k][s%1000]+hi[k][s/1000];v&=~ix.T[size_t(z)*ix.K+g%32];if(!v)break;
            }
            for(;v;v&=v-1){
                int j=64*g+__builtin_ctzll(v);cout<<"FULL "<<r[i].index<<" "<<r[j].index<<" "<<k<<"\n";fallback++;
            }
        }
    }
    cout<<"COMPLETE representative closures "<<120LL*n*n<<" unresolved groups "<<deferred
        <<" full-distance cases "<<fallback<<" seconds "<<sec()<<endl;
}
'''
full=0
with tempfile.TemporaryDirectory(prefix="mixed-periods-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-std=c++17","-march=native",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    with (path/"in").open("w") as f:
        print(len(gs),file=f)
        for g in gs:print(len(g),len(g.edges),*sorted(u for u,d in g.degree() if d==2),*(u for e in g.edges for u in e),file=f)
        print(len(words),file=f)
        for i,w in words:print(i,"".join(map(str,w)),file=f)
    with (path/"in").open() as f, subprocess.Popen([str(path/"s")],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            if not line.startswith("FULL "):
                print(line.rstrip(),flush=True)
                continue
            h,j,k=map(int,line.split()[1:])
            i,w=words[h];v,z=words[j];g,cut,cs=closure(i,w,v,z,k)
            with Minisat22(bootstrap_with=cs) as s:
                if s.solve():
                    m=set(s.get_model())
                    for u,ds in nx.all_pairs_shortest_path_length(g):
                        c=next(c for c in range(4) if 4*u+c+1 in m)
                        assert all(x==u or d>rad[c] or 4*x+c+1 not in m for x,d in ds.items())
                else:
                    with Glucose3(bootstrap_with=cs,with_proof=True) as proof:
                        assert not proof.solve() and len(g)>10
                        print("NON-PETERSEN UNSAT",i,w,v,z,ps[k],"edges",sorted(g.edges()),
                              "DRUP",base64.b64encode(zlib.compress("\n".join(proof.get_proof()).encode())).decode(),flush=True)
                    proc.terminate()
                    raise SystemExit
            full+=1
        assert proc.wait()==0
print("independently verified unrestricted fallback witnesses",full)
```
