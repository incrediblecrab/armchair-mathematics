```python
import itertools as I, pathlib, subprocess, tempfile, time
from collections import Counter
import networkx as nx

bases=[
(24,20,10,5,3),(224,208,168,84,42,21,11,7),(448,416,336,304,140,74,37,19,15),
(896,832,672,400,584,324,178,77,43,23),(1792,1216,1696,1360,680,340,554,278,169,85,15),
(1920,1856,1696,1360,680,340,170,85,43,23,15),(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
(15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]
src=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <vector>
using namespace std;
using U=unsigned;
int n,W[22],lefts[22],base[22],type[22],adj[22],m;
U red[22],M[2][23];
int A[2][22],ord[22];
vector<U> cl[22];
long long nodes,cap;
bool unknown;
int pc(U t){return __builtin_popcount(t);}
bool extendible(int u,U inside,int rank){
    if(rank>=10)return true;
    for(U c:cl[u])if(pc(c&inside)+rank>=10)return true;
    return false;
}
bool bad(const int *w,int k){
    int row[22];fill(row,row+k,1);
    for(int j=1;j<k;j++){
        int col=1;
        for(int i=j-1;i>=0;i--)if(red[w[i]]>>w[j]&1){
            int l=col+1,r=row[i]+1;
            if(l>=10||r>=10)return true;
            row[i]=max(row[i],l);col=max(col,r);
        }
    }
    return false;
}
struct State{int v[2][22]{};};
bool dfs(int d,const State &st){
    if(++nodes>cap){unknown=true;return false;}
    if(d==22){
        for(int i=0;i<11;i++){ord[i]=A[0][i];ord[21-i]=A[1][i];}
        return !bad(ord,22);
    }
    int side=d%2,other=1-side,k=d/2,h=(d+1)/2;
    for(int t=0;t<n;t++)if(lefts[t]){
        int u=base[t]+W[t]-lefts[t];
        M[side][k+1]=M[side][k]|(1u<<u);A[side][k]=u;
        State nx=st;int acc=1;bool fail=false;
        for(int j=0;j<h;j++){
            int v=A[other][j];
            if(!(red[u]>>v&1))continue;
            // Each length counts vertices. The two chains end at opposite
            // endpoints of the crossing edge; earlier edges lie outside it.
            int endU=1+nx.v[other][j],endV=1+acc;
            U inside=~(M[side][k+1]|M[other][j+1]);
            if(extendible(u,inside,endU)||extendible(v,inside,endV)){fail=true;break;}
            acc=max(acc,endU);nx.v[other][j]=max(nx.v[other][j],endV);
        }
        if(fail)continue;
        nx.v[side][k]=acc;
        if(d>=9){
            int partial[22],p=0;
            for(int i=0;i<k+1-side;i++)partial[p++]=A[0][i];
            // For an odd d the new right endpoint gives equal side lengths.
            if(side)partial[p++]=A[0][k];
            for(int i=(side?k+1:k)-1;i>=0;i--)partial[p++]=A[1][i];
            if(p!=d+1)__builtin_trap();
            if(bad(partial,p))continue;
        }
        --lefts[t];
        if(dfs(d+1,nx))return true;
        ++lefts[t];if(unknown)return false;
    }
    return false;
}
int main(){
    int nc;while(scanf("%d %d %d %lld",&n,&nc,&m,&cap)==4){
        for(int i=0;i<n;i++)scanf("%d",&adj[i]);
        int p=0;for(int t=0;t<n;t++){
            scanf("%d",&W[t]);lefts[t]=W[t];base[t]=p;
            for(int k=0;k<W[t];k++)type[p++]=t;
        }
        for(int i=0;i<22;i++){
            cl[i].clear();red[i]=0;
            for(int j=0;j<22;j++)if(i!=j&&!(adj[type[i]]>>type[j]&1))red[i]|=1u<<j;
        }
        for(int k=0;k<nc;k++){
            int s;scanf("%d",&s);U mask=0;
            for(int i=0;i<22;i++)if(s>>type[i]&1)mask|=1u<<i;
            for(int i=0;i<22;i++)if(mask>>i&1)cl[i].push_back(mask);
        }
        nodes=0;unknown=false;State st;
        bool sat=dfs(0,st);
        printf("%d %lld",sat?1:unknown?-1:0,nodes);
        if(sat)for(int u:ord)printf(" %d",type[u]);
        puts("");fflush(stdout);
    }
}
'''
def census(adj):
    n=len(adj)
    G=nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from((i,j) for i,j in I.combinations(range(n),2) if adj[i]>>j&1)
    C=[sum(1<<i for i in s) for s in nx.find_cliques(nx.complement(G))]
    aut=[tuple(f[i] for i in range(n)) for f in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
    hit=[[j for j,s in enumerate(C) if s>>i&1] for i in range(n)]
    slack=[9-s.bit_count() for s in C]
    W=[1]*n
    seen=set()
    def gen(i,left):
        if i==n:
            if left:return
            w=tuple(W)
            if w in seen:return
            m=sum(w[u]*w[v] for u,v in G.edges)
            if m<91:return
            orbit={tuple(w[j] for j in p) for p in aut}
            seen.update(orbit)
            yield m,min(orbit)
            return
        b=min(left,min(slack[j] for j in hit[i]))
        for z in range(left if i==n-1 else 0,b+1):
            W[i]=1+z
            for j in hit[i]:slack[j]-=z
            yield from gen(i+1,left-z)
            for j in hit[i]:slack[j]+=z
    return C,sorted(gen(0,22-n))

start=time.monotonic()
stats=Counter()
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    for bi,adj in enumerate(bases):
        C,items=census(adj)
        data=""
        for m,w in items:
            data+=" ".join(map(str,(len(adj),len(C),m,150000,*adj,*w,*C)))+"\n"
        res=subprocess.run([str(p/"s")],input=data,text=True,capture_output=True,check=True)
        rs=[list(map(int,l.split())) for l in res.stdout.splitlines()]
        assert len(rs)==len(items)
        for (m,w),(status,nodes,*word) in zip(items,rs):
            stats[bi,m,status]+=1
            if status==1:
                blue={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
                def isblue(i,j):return (min(i,j),max(i,j)) in blue
                tri=sum(isblue(i,j) and isblue(i,k) and isblue(j,k) for i,j,k in I.combinations(range(22),3))
                counts=[0,0]
                rank=(0,9,1,8,2,7,3,6,4,5)
                for S in I.combinations(range(22),10):
                    for z,T in enumerate((S,S[::-1])):
                        counts[z]+=not any(isblue(T[a],T[b]) for a,b in zip(rank,rank[1:]))
                print("CANDIDATE",bi,w,word,"blue edges",sorted(blue),"triangles",tri,"paths",counts,flush=True)
                assert tri==0 and counts==[0,0]
                raise SystemExit
        print("basis",bi,"status -1=capped 0=exhausted",sorted(Counter(x[0] for x in rs).items()),
              "nodes total/max",sum(x[1] for x in rs),max(x[1] for x in rs),
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("by (basis,m,status)",sorted(stats.items()))
```
