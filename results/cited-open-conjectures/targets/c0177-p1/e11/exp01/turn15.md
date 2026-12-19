```python
# Reconstruct the cap IDs instead of transcribing graph6. Then exhaust
# lengths 5 and 6 using commuting half-words and all 120 middle matchings.
import itertools, pathlib, tempfile, subprocess, base64, zlib, time
from functools import lru_cache
from collections import defaultdict, Counter
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher
from pysat.solvers import Minisat22

start=time.monotonic()
atlas=nx.graph_atlas_g()
def bases(b):
    def ok(g,n):
        return len(g)==n and nx.is_connected(g) and max(dict(g.degree()).values())<=3
    if b<8:return [g for g in atlas if ok(g,b)]
    bins=defaultdict(list)
    for g in atlas:
        if not ok(g,7):continue
        for k in (1,2,3):
            for vs in itertools.combinations([u for u in g if g.degree(u)<3],k):
                h=g.copy();h.add_edges_from((7,u) for u in vs)
                bucket=bins[nx.weisfeiler_lehman_graph_hash(h)]
                if not any(nx.is_isomorphic(h,q) for q in bucket):bucket.append(h)
    return list(itertools.chain.from_iterable(bins.values()))

def skeletons(b):
    for g in bases(b):
        edges=sorted({tuple(sorted(e)) for e in g.edges}|{(i,i) for i in g})
        idx={e:i for i,e in enumerate(edges)}
        maps=[tuple(idx[tuple(sorted((p[i],p[j])))] for i,j in edges) for p in GraphMatcher(g,g).isomorphisms_iter()]
        m=[int(i!=j) for i,j in edges];de=[3-g.degree(i) for i in range(b)];seen=set()
        def gen():
            v=next((k for k,d in enumerate(de) if d),None)
            if v is None:
                key=tuple(m)
                if key in seen:return
                seen.update(tuple(m[k] for k in p) for p in maps)
                active=[k for k,a in enumerate(m) if a];ai={k:i for i,k in enumerate(active)}
                autos={tuple(ai[p[k]] for k in active) for p in maps if all(m[p[k]]==m[k] for k in range(len(m)))}
                yield [(edges[k],m[k]) for k in active],autos
                return
            for w in [v,*g[v]]:
                if w<v or de[w]<(2 if w==v else 1):continue
                k=idx[v,w];m[k]+=1;de[v]-=1;de[w]-=1
                yield from gen()
                de[w]+=1;de[v]+=1;m[k]-=1
        yield from gen()
@lru_cache(None)
def options(m,loop):
    return [(sum(a),a) for a in itertools.combinations_with_replacement(range(2 if loop else 0,6),m)
            if sum(a)<=5 and (loop or a.count(0)<=1)]
def census():
    yield nx.cycle_graph(5)
    for b in (2,4,6,8):
        for edges,autos in skeletons(b):
            opts=[options(m,u==v) for (u,v),m in edges];mins=[0]*(len(opts)+1)
            for i in reversed(range(len(opts))):mins[i]=mins[i+1]+min((d for d,_ in opts[i]),default=6)
            seen=set();st=[]
            def rec(i,left):
                if left<mins[i]:return
                if i==len(opts):
                    key=tuple(st)
                    if left or key in seen:return
                    seen.update(tuple(key[k] for k in a) for a in autos)
                    es=[];w=b
                    for ((u,v),m),ds in zip(edges,st):
                        for d in ds:
                            p=[u,*range(w,w+d),v];w+=d;es.extend(zip(p,p[1:]))
                    h=nx.Graph();h.add_nodes_from(range(w));h.add_edges_from(es)
                    yield h;return
                for d,a in opts[i]:
                    if d<=left:
                        st.append(a);yield from rec(i+1,left-d);st.pop()
            yield from rec(0,5)
graphs=list(census())
assert Counter(map(len,graphs))=={5:1,7:6,9:52,11:536,13:6374}
def enc(g):
    return " ".join(map(str,[len(g),len(g.edges),*sorted(v for v,d in g.degree() if d==2),
                             *(v for e in g.edges for v in e)]))
ops=list(itertools.combinations(range(5),2))
perms=list(itertools.permutations(range(5)))
@lru_cache(None)
def trace(w):
    if not w:return ()
    i=min((i for i in range(len(w)) if all(set(ops[w[j]]).isdisjoint(ops[w[i]]) for j in range(i))),key=w.__getitem__)
    return (w[i],)+trace(w[:i]+w[i+1:])
@lru_cache(None)
def reps(group,depth):
    return sorted({min(trace(tuple(a[i] for i in w)) for a in group) for w in itertools.product(range(10),repeat=depth)})

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;using U=uint64_t;using A=array<int,5>;
const int R[]={1,1,2,3},P[]={1,10,100,1000,10000};
int stamp[100000],tag=0,lo[120][1000],hi[120][100];vector<pair<int,int>>op;
struct G{int n=0;A p;vector<pair<int,int>>e;};
vector<int>rows(const G&g){
    int n=g.n,ds[24][24],M[4][24]{},occ[4]{},ord[24]{},front=0,used=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
    for(auto[u,v]:g.e)ds[u][v]=ds[v][u]=1;
    for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)if(ds[i][j]<=r)M[r][i]|=1<<j;
    int k=0;for(int u:g.p){ord[k++]=u;front|=M[1][u];used|=1<<u;}
    int boundary=__builtin_popcount(front);
    for(;k<n;k++){
        int best=-1,score=-1;
        for(int u=0;u<n;u++)if(!(used>>u&1)){
            int a=1000*(front>>u&1)+8*__builtin_popcount(used&M[1][u])+__builtin_popcount(used&M[2][u]);
            if(a>score){best=u;score=a;}
        }ord[k]=best;used|=1<<best;
    }
    auto complete=[&](auto&self,int k)->bool{
        if(k==n)return true;int u=ord[k],b=1<<u;
        for(int c=0;c<4;c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;bool ok=self(self,k+1);occ[c]^=b;if(ok)return true;
        }return false;
    };
    vector<int> out;++tag;
    auto rec=[&](auto&self,int k)->void{
        if(k==boundary){
            int s=0;for(int i=0;i<5;i++){
                int u=g.p[i],b=1<<u;
                int a=(occ[2]&b)?8:4*bool(occ[1]&b)+2*bool(M[1][u]&occ[2]);
                s+=(a+bool(M[1][u]&occ[3]))*P[i];
            }
            if(stamp[s]!=tag&&complete(complete,k)){stamp[s]=tag;out.push_back(s);}return;
        }
        int u=ord[k],b=1<<u;
        for(int c=0;c<(k<5?3:4);c++)if(!(M[R[c]][u]&occ[c])){
            occ[c]^=b;self(self,k+1);occ[c]^=b;
        }
    };rec(rec,0);return out;
}
bool compat(int a,int b){return a/4!=b/4&&!(a&b&1)&&!(a>=8&&(b&2))&&!(b>=8&&(a&2));}
struct Batch{
    int n,K;vector<U>T;vector<int>score;vector<U> universal;
    Batch(const vector<vector<int>>&right,int first,int end):n(end-first),K((n+63)/64),T(100000*K),score(100000),universal(100000){
        assert(K<=64);
        for(int j=0;j<n;j++)for(int s:right[first+j])T[s*K+j/64]|=U(1)<<(j%64);
        vector<U>V(T.size());
        for(int d:P){
            fill(V.begin(),V.end(),0);
            for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(compat(a,b))
                for(int s=0;s<100000;s+=10*d){
                    U*dst=V.data()+(s+a*d)*K,*src=T.data()+(s+b*d)*K;
                    for(int j=0;j<d*K;j++)dst[j]|=src[j];
                }
            T.swap(V);
        }
        for(int s=0;s<100000;s++)for(int j=0;j<K;j++){
            U v=T[s*K+j],full=(j==K-1&&n%64)?(U(1)<<(n%64))-1:~U(0);
            if(v==full)universal[s]|=U(1)<<j;
            score[s]+=__builtin_popcountll(v);
        }
    }
};
vector<G> seeds;set<int>hard;vector<vector<int>>L[4];int mode;
void run(const vector<vector<int>>&left,const vector<vector<int>>&right,int dep){
    int n=right.size();long long zero=0,ordered=0;
    for(int first=0;first<n;first+=4096){
        int end=min(n,first+4096);Batch b(right,first,end);
        for(int i=0;i<int(left.size());i++){
            int lower=first;
            if(!mode){
                while(lower<end&&seeds[lower].n<seeds[i].n)lower++;
                if(lower==end)continue;
            }
            ordered+=120LL*(end-lower);
            vector<int>a;
            for(int s:left[i]){
                int t=s;while(t&&t%10>=8)t/=10;if(t%10<4)a.push_back(s);
            }
            sort(a.begin(),a.end(),[&](int s,int t){return b.score[s]>b.score[t];});
            vector<int> cache(a.size());
            for(int k=0;k<120;k++){
                U miss=b.K==64?~U(0):(U(1)<<b.K)-1;int h=0;
                for(;miss&&h<min(16,int(a.size()));h++){
                    int s=a[h];int z=lo[k][s%1000]+hi[k][s/1000];cache[h]=z;
                    miss&=~b.universal[z];
                }
                for(;miss;miss&=miss-1){
                    int j=__builtin_ctzll(miss);U v=(j==b.K-1&&b.n%64)?(U(1)<<(b.n%64))-1:~U(0);
                    if(first+64*j+64<=lower)continue;
                    if(first+64*j<lower)v&=~U(0)<<(lower-first-64*j);
                    for(size_t t=0;v&&t<a.size();t++){
                        if(t==size_t(h)){cache[h]=lo[k][a[h]%1000]+hi[k][a[h]/1000];h++;}
                        v&=~b.T[cache[t]*b.K+j];
                    }
                    for(;v;v&=v-1){
                        int q=first+64*j+__builtin_ctzll(v);zero++;
                        if(!mode){hard.insert(i);hard.insert(q);}
                        else cout<<"FULL "<<dep<<" "<<i<<" "<<q<<" "<<k<<endl;
                    }
                }
            }
        }
    }
    cout<<"DEPTH "<<dep<<" representative-layouts "<<ordered<<" no-D misses "<<zero<<endl;
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)op.emplace_back(i,j);
    A p={0,1,2,3,4};int k=0;do{
        for(int s=0;s<1000;s++){int v=s;for(int i=0;i<3;i++,v/=10)lo[k][s]+=(v%10)*P[p[i]];}
        for(int s=0;s<100;s++)hi[k][s]=s%10*P[p[3]]+s/10*P[p[4]];k++;
    }while(next_permutation(p.begin(),p.end()));
    int n;cin>>mode>>n;seeds.resize(n);
    for(auto&g:seeds){
        int m;cin>>g.n>>m;for(int&v:g.p)cin>>v;
        for(int j=0,u,v;j<m;j++){cin>>u>>v;g.e.emplace_back(u,v);}
    }
    if(!mode){
        for(auto&g:seeds)L[0].push_back(rows(g));run(L[0],L[0],0);
        cout<<"IDS";for(int i:hard)cout<<" "<<i;cout<<endl;return 0;
    }
    for(int d=2;d<=3;d++){
        int M;cin>>M;auto&L0=L[d];L0.reserve(M);long long sum=0;
        for(int h=0,i;h<M;h++){cin>>i;G g=seeds[i];
            for(int z=0,j;z<d;z++){cin>>j;auto[u,v]=op[j];int x=g.n;
                g.e.emplace_back(g.p[u],x);g.e.emplace_back(x,x+1);g.e.emplace_back(x+1,g.p[v]);
                g.p[u]=x;g.p[v]=x+1;g.n+=2;}
            L0.push_back(rows(g));sum+=L0.back().size();
        }
        cout<<"half-depth "<<d<<" representatives "<<M<<" exact no-D profile sum "<<sum<<endl;
    }
    run(L[3],L[2],5);run(L[3],L[3],6);
}
'''
def half(i,w):
    g=gs[i].copy();p=sorted(u for u,d in g.degree() if d==2)
    for k in w:
        a,b=ops[k];x=len(g)
        g.add_edges_from(((p[a],x),(x,x+1),(x+1,p[b])))
        p[a],p[b]=x,x+1
    return g,p
def check(line):
    dep,i,j,k=map(int,line.split()[1:])
    l,w=words[3][i];r,z=words[dep-3][j]
    a,p=half(l,w);b,q=half(r,z)
    g=nx.disjoint_union(a,b)
    g.add_edges_from((v,len(a)+q[perms[k][i]]) for i,v in enumerate(p))
    assert nx.is_connected(g) and all(d==3 for _,d in g.degree())
    clauses=[]
    for u,ds in nx.all_pairs_shortest_path_length(g):
        row=[4*u+c+1 for c in range(4)]
        clauses.append(row);clauses.extend([-x,-y] for x,y in itertools.combinations(row,2))
        for v,d in ds.items():
            if v<u:clauses.extend([-row[c],-(4*v+c+1)] for c,r in enumerate((1,1,2,3)) if d<=r)
    with Minisat22(bootstrap_with=clauses) as sol:
        if sol.solve():return
    print("INDEPENDENT UNSAT",l,w,r,z,perms[k],"order",len(g),"edges",sorted(g.edges()),flush=True)
    raise RuntimeError("counterexample")
with tempfile.TemporaryDirectory(prefix="port-six-") as td:
    path=pathlib.Path(td)
    (path/"s.cpp").write_text(cpp)
    subprocess.run(["g++","-O3","-march=native","-std=c++17",str(path/"s.cpp"),"-o",str(path/"s")],check=True)
    out=subprocess.check_output([str(path/"s")],input="\n".join(["0",str(len(graphs)),*map(enc,graphs)])+"\n",text=True)
    print(out.split("IDS")[0].strip(),flush=True)
    gs=[graphs[int(i)] for i in out.split("IDS")[1].split()]
    assert len(gs)==104
    blob=b"\n".join(nx.to_graph6_bytes(g,header=False).strip() for g in gs)
    print("CAPS_ZLIB_BASE64",base64.b64encode(zlib.compress(blob,9)).decode(),flush=True)
    data=["1",str(len(gs)),*map(enc,gs)];words={}
    groups=[]
    for g in gs:
        p=sorted(u for u,d in g.degree() if d==2)
        groups.append(tuple(sorted({tuple(ops.index(tuple(sorted((p.index(a[p[j]]),p.index(a[p[k]]))))) for j,k in ops)
                                     for a in GraphMatcher(g,g).isomorphisms_iter()})))
    for d in (2,3):
        fam=[(i,w) for i,group in enumerate(groups) for w in reps(group,d)]
        words[d]=fam;data.append(str(len(fam)))
        data.extend(" ".join(map(str,(i,*w))) for i,w in fam)
    (path/"in").write_text("\n".join(data)+"\n")
    with (path/"in").open() as f, subprocess.Popen([str(path/"s")],stdin=f,stdout=subprocess.PIPE,text=True) as proc:
        for line in proc.stdout:
            if line.startswith("FULL "):check(line)
            else:print(line.rstrip(),flush=True)
        assert not proc.wait()
print("labelled layouts",[(d,104**2*120*10**d) for d in (5,6)],"seconds",round(time.monotonic()-start,2))
```
