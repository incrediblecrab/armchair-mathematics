```python
# Reconstruct the residual cap library in one run; no files from earlier
# turns are assumed to survive. No-D is only a filter, not an UNSAT test.
import itertools, pathlib, tempfile, subprocess, time
from collections import defaultdict, Counter
from functools import lru_cache
import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

start=time.monotonic()
atlas=nx.graph_atlas_g()
def bases(b):
    def eligible(g,n):
        return len(g)==n and nx.is_connected(g) and max(dict(g.degree()).values())<=3
    if b<8:
        return [g for g in atlas if eligible(g,b)]
    buckets=defaultdict(list)
    for g in atlas:
        if not eligible(g,7): continue
        for k in (1,2,3):
            for vs in itertools.combinations([v for v in g if g.degree(v)<3],k):
                h=g.copy(); h.add_edges_from((7,v) for v in vs)
                key=nx.weisfeiler_lehman_graph_hash(h)
                if not any(nx.is_isomorphic(h,q) for q in buckets[key]): buckets[key].append(h)
    return [g for bucket in buckets.values() for g in bucket]

def skeletons(b):
    for g in bases(b):
        edges=sorted({tuple(sorted(e)) for e in g.edges}|{(i,i) for i in g})
        idx={e:i for i,e in enumerate(edges)}
        maps=[tuple(idx[tuple(sorted((p[i],p[j])))] for i,j in edges)
              for p in GraphMatcher(g,g).isomorphisms_iter()]
        m=[int(i!=j) for i,j in edges]
        deficit=[3-g.degree(i) for i in range(b)]
        seen=set()
        def gen():
            v=next((k for k,d in enumerate(deficit) if d),None)
            if v is None:
                key=tuple(m)
                if key in seen: return
                seen.update(tuple(m[k] for k in p) for p in maps)
                active=[k for k,mm in enumerate(m) if mm]
                ai={k:i for i,k in enumerate(active)}
                autos={tuple(ai[p[k]] for k in active) for p in maps if all(m[p[k]]==m[k] for k in range(len(m)))}
                yield [(edges[k],m[k]) for k in active],sorted(autos)
                return
            for w in [v,*g[v]]:
                if w<v or deficit[w]<(2 if w==v else 1): continue
                k=idx[v,w]
                m[k]+=1; deficit[v]-=1; deficit[w]-=1
                yield from gen()
                deficit[w]+=1; deficit[v]+=1; m[k]-=1
        yield from gen()

@lru_cache(None)
def options(mult,loop):
    return tuple((sum(a),a) for a in itertools.combinations_with_replacement(range(2 if loop else 0,6),mult)
                 if sum(a)<=5 and (loop or a.count(0)<=1))

def census():
    yield nx.cycle_graph(5)
    for b in (2,4,6,8):
        for edges,autos in skeletons(b):
            opts=[options(m,u==v) for (u,v),m in edges]
            mins=[0]*(len(opts)+1)
            for i in reversed(range(len(opts))):
                mins[i]=mins[i+1]+min((d for d,_ in opts[i]),default=6)
            seen=set(); st=[]
            def rec(i,left):
                if left<mins[i]: return
                if i==len(opts):
                    if left: return
                    key=tuple(st)
                    if key in seen: return
                    seen.update(tuple(key[k] for k in p) for p in autos)
                    es=[]; w=b
                    for ((u,v),m),a in zip(edges,st):
                        for d in a:
                            path=[u,*range(w,w+d),v]; w+=d
                            es.extend(zip(path,path[1:]))
                    h=nx.Graph(); h.add_nodes_from(range(w)); h.add_edges_from(es)
                    assert w==b+5 and len(es)==h.number_of_edges() and not nx.number_of_selfloops(h)
                    yield h
                    return
                for d,a in opts[i]:
                    if d<=left:
                        st.append(a); yield from rec(i+1,left-d); st.pop()
            yield from rec(0,5)

graphs=list(census())
counts=Counter(map(len,graphs))
print("unlabelled pieces",sorted(counts.items()),"seconds",round(time.monotonic()-start,1),flush=True)
assert counts=={5:1,7:6,9:52,11:536,13:6374}

cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Piece{int n,p[5],N[4][14]{},degree[14]{},ord[14]{},occ[4]{};
    vector<int> prof; int tag;
    void read(int id,vector<int>&stamp){
        tag=id; int m;cin>>n>>m;
        for(int&v:p)cin>>v;
        int ds[14][14];
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)ds[i][j]=(i==j?0:99);
        for(int k=0,u,v;k<m;k++){cin>>u>>v;ds[u][v]=ds[v][u]=1;degree[u]++;degree[v]++;}
        for(int k=0;k<n;k++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            ds[i][j]=min(ds[i][j],ds[i][k]+ds[k][j]);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int r=1;r<=3;r++)
            if(ds[i][j]<=r)N[r][i]|=1<<j;
        // Put the ports first: D is forbidden there ONLY for this census filter.
        copy(p,p+5,ord);
        int k=5;for(int u=0;u<n;u++)if(degree[u]==3)ord[k++]=u;assert(k==n);
        rec(0,stamp);
    }
    void rec(int k,vector<int>&stamp){
        if(k==n){
            int s=0,m=1;
            for(int u:p){
                int bit=1<<u;
                int a=(occ[2]&bit)?8:((occ[1]&bit)?4:0)+((N[1][u]&occ[2])?2:0);
                a+=(N[1][u]&occ[3])?1:0;
                s+=m*a;m*=10;
            }
            if(stamp[s]!=tag){stamp[s]=tag;prof.push_back(s);}
            return;
        }
        int u=ord[k],bit=1<<u,rr[]={1,1,2,3};
        for(int c=0;c<(k<5?3:4);c++)if(!(N[rr[c]][u]&occ[c])){
            occ[c]|=bit;rec(k+1,stamp);occ[c]^=bit;
        }
    }
};
bool compatible(int a,int b){
    // Codes 0..3=A, 4..7=B, 8..9=C. Low bits mark D at distance 1
    // and (for low ports) C at distance 1. Neither port itself is D.
    return a/4!=b/4 && !((a&b)&1) && !(a>=8&&(b&2)) && !(b>=8&&(a&2));
}
int main(){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    int M;cin>>M;int K=(M+63)/64;
    vector<Piece> gs(M);vector<int>stamp(100000,-1);
    vector<U> T(size_t(100000)*K),H(T.size());
    long long nprof=0;
    for(int i=0;i<M;i++){
        gs[i].read(i,stamp);nprof+=gs[i].prof.size();
        for(int s:gs[i].prof)T[size_t(s)*K+i/64]|=U(1)<<(i%64);
    }
    cout<<"distinct joint profiles summed over pieces "<<nprof<<endl;
    // Five independent coordinate transforms. T[s] becomes the bitset
    // of all unpermuted right caps accepting the single joint left profile s.
    for(int stride=1;stride<100000;stride*=10){
        fill(H.begin(),H.end(),0);
        for(int a=0;a<10;a++)for(int b=0;b<10;b++)if(compatible(a,b))
            for(int base=0;base<100000;base+=10*stride){
                U*dst=H.data()+size_t(base+a*stride)*K;
                U*src=T.data()+size_t(base+b*stride)*K;
                for(int j=0;j<stride*K;j++)dst[j]|=src[j];
            }
        T.swap(H);
    }
    vector<U>().swap(H);
    vector<int>score(100000);
    for(int s=0;s<100000;s++)for(int j=0;j<K;j++)score[s]+=__builtin_popcountll(T[size_t(s)*K+j]);
    // Permute the two halves of the decimal encoding separately.
    array<int,5>p={0,1,2,3,4};
    vector<array<int,1000>> lo;vector<array<int,100>> hi;
    do{
        array<int,1000>a{};array<int,100>b{};
        for(int s=0;s<1000;s++){
            int v=s,wt[]={1,10,100,1000,10000};
            for(int j=0;j<3;j++,v/=10)a[s]+=(v%10)*wt[p[j]];
        }
        for(int s=0;s<100;s++)b[s]=(s%10)*int((array<int,5>{1,10,100,1000,10000})[p[3]])+
                                     (s/10)*int((array<int,5>{1,10,100,1000,10000})[p[4]]);
        lo.push_back(a);hi.push_back(b);
    }while(next_permutation(p.begin(),p.end()));
    long long residual=0,layouts=0;
    set<int>hard;
    for(int i=0;i<M;i++){
        auto rows=gs[i].prof;
        // Global A/B reversal preserves every cap's acceptance. Keep just
        // one of the two left profiles (first low port is A).
        rows.erase(remove_if(rows.begin(),rows.end(),[](int s){
            for(int j=0;j<5;j++,s/=10)if(s%10<8)return s%10>=4;
            return false;
        }),rows.end());
        sort(rows.begin(),rows.end(),[&](int a,int b){return score[a]>score[b];});
        int first=i;while(first&&gs[first-1].n==gs[i].n)--first;
        layouts+=120LL*(M-first);
        for(int h=0;h<120;h++){
            U miss[112];int active[112],na=0;assert(K<=112);
            for(int j=first/64;j<K;j++){miss[j]=~U(0);active[na++]=j;}
            miss[first/64]&=~U(0)<<(first%64);
            if(M%64)miss[K-1]&=(U(1)<<(M%64))-1;
            for(int s:rows){
                if(!na)break;
                int t=lo[h][s%1000]+hi[h][s/1000];U*accept=T.data()+size_t(t)*K;
                int w=0;
                for(int k=0;k<na;k++){
                    int j=active[k];if((miss[j]&=~accept[j]))active[w++]=j;
                }
                na=w;
            }
            for(int k=0;k<na;k++){
                int j=active[k];U z=miss[j];
                while(z){int v=j*64+__builtin_ctzll(z);z&=z-1;
                    hard.insert(i);hard.insert(v);residual++;
                }
            }
        }
    }
    cout<<"layouts "<<layouts<<" exact zero-no-D layouts "<<residual<<" cap types "<<hard.size()<<endl;
    cout<<"IDS";for(int i:hard)cout<<" "<<i;cout<<endl;
}
'''
import shutil
with tempfile.TemporaryDirectory(prefix="cap-census-") as td:
    d=pathlib.Path(td)
    (d/"a.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++"),"-O3","-std=c++17","-march=native",str(d/"a.cpp"),"-o",str(d/"run")],check=True)
    data=[str(len(graphs))]
    for g in graphs:
        ports=sorted(v for v,k in g.degree() if k==2)
        data.append(" ".join(map(str,[len(g),g.number_of_edges(),*ports,*(v for e in g.edges for v in e)])))
    ans=subprocess.run([str(d/"run")],input="\n".join(data),text=True,stdout=subprocess.PIPE,check=True)
    print(ans.stdout.partition("IDS")[0],end="")
    ids=list(map(int,ans.stdout.partition("IDS")[2].split()))
    print("residual caps graph6 (ports are ascending degree-two vertices):")
    print(" ".join(nx.to_graph6_bytes(graphs[i],header=False).decode().strip() for i in ids))
print("seconds",round(time.monotonic()-start,1))
```
