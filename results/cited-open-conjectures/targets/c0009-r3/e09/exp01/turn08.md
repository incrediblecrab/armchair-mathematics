```python
import itertools as I, pathlib, subprocess, tempfile, time
from collections import Counter
import networkx as nx

bases=[
(24,20,10,5,3),(224,208,168,84,42,21,11,7),(448,416,336,304,140,74,37,19,15),
(896,832,672,400,584,324,178,77,43,23),(1792,1216,1696,1360,680,340,554,278,169,85,15),
(1920,1856,1696,1360,680,340,170,85,43,23,15),(3840,3712,3392,3264,2848,1232,556,298,149,83,47,31),
(15872,15616,14976,13632,10912,5456,2728,1364,682,341,171,87,47,31)]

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
        bound=min(left,min(slack[j] for j in hit[i]))
        for z in range(left if i==n-1 else 0,bound+1):
            W[i]=1+z
            for j in hit[i]:slack[j]-=z
            yield from gen(i+1,left-z)
            for j in hit[i]:slack[j]+=z
    return sorted(gen(0,22-n))

# Peel the INNERMOST edge in each column, then each row, alternately;
# also run the version starting with rows. Round r only sees spans >=r.
# An edge surviving eight rounds extends inward, by reinstating one
# previously removed inner neighbor at each step, to a ten-vertex path.
# Thus there are exactly m_blue-91 empty eligible slots in EACH version.
# The assignment of edge (i,j) depends only on the closed interval [i,j].
src=r'''
#include <algorithm>
#include <cstdio>
#include <cstdlib>
using namespace std;
using U=unsigned;
int n,W[16],B[16],weight[16],deg[16],m,excess,word[2][22],ord[22];
long long nodes,cap,leaf;
bool unknown;
int pc(U x){return __builtin_popcount(x);}
struct Side{
    unsigned char rows[2][22]{},dp[22]{};
    int lost[2]{},toFuture[16]{};
};
int colmask(int p){return p?170:85;}
bool add(int s,int k,int t,const Side &old,Side &nx){
    nx=old;
    for(int u=0;u<n;u++)if(!(B[u]>>t&1))--nx.toFuture[u];
    U c[2]={},col=1;
    for(int i=k-1;i>=0;i--){
        int u=word[s][i];
        if(B[u]>>t&1)continue;
        U a=col+1,b=1u+old.dp[i];
        if(a>=10||b>=10)return false;
        nx.dp[i]=max<int>(old.dp[i],a);col=max(col,b);
        for(int p=0;p<2;p++){
            U free=255u&~(c[p]|nx.rows[p][i]);
            if(!free)return false;
            U bit=free&-free;
            if(bit&colmask(p))c[p]|=bit;
            else nx.rows[p][i]|=bit;
        }
    }
    nx.dp[k]=1;
    for(int i=0;i<k;i++)
        if(nx.dp[i]>=9&&nx.toFuture[word[s][i]]>0)return false;
    int eligible=(1<<min(8,k))-1;
    for(int p=0;p<2;p++)
        nx.lost[p]+=pc(eligible&colmask(p)&~c[p]);
    return true;
}
bool completeOK(){
    int dp[22];fill(dp,dp+22,1);
    for(int j=1;j<22;j++){
        int col=1;
        for(int i=j-1;i>=0;i--)if(!(B[ord[j]]>>ord[i]&1)){
            int a=1+col,b=1+dp[i];
            if(max(a,b)>=10)return false;
            col=max(col,b);dp[i]=max(dp[i],a);
        }
    }
    return true;
}
bool feasible(int s,int k,int h,const Side &l,const Side &r){
    for(int p=0;p<2;p++){
        int lost=l.lost[p]+r.lost[1-p];
        if(lost>excess)return false;
        // A still-unfilled row slot can only be filled by a distinct future
        // red neighbor. These slots and the known column losses are disjoint.
        for(int i=0;i<k;i++){
            int need=pc((255^colmask(p))&~l.rows[p][i]);
            lost+=max(0,need-l.toFuture[word[s][i]]);
        }
        for(int j=0;j<h;j++){
            int need=pc((255^colmask(1-p))&~r.rows[1-p][j]);
            lost+=max(0,need-r.toFuture[word[1-s][j]]);
        }
        if(lost>excess)return false;
        // All side lengths are <=11, hence all four row slots above exist.
        // Each crossing edge needs one still-free slot at one of its ends.
        for(int i=0;i<k;i++){
            int budget=4-pc(l.rows[p][i]),forced=0;
            for(int j=0;j<h;j++)if(!(B[word[s][i]]>>word[1-s][j]&1)
                                      &&pc(r.rows[1-p][j])==4)++forced;
            if(forced>budget)return false;
        }
    }
    return true;
}
bool visit(int d,const Side&left,const Side&right){
    if(++nodes>cap){unknown=true;return false;}
    if(d==22){
        ++leaf;
        for(int i=0;i<11;i++){ord[i]=word[0][i];ord[21-i]=word[1][i];}
        return completeOK();
    }
    int s=d%2,k=d/2,h=(d+1)/2;
    const Side &a=s?right:left,&b=s?left:right;
    for(int t=0;t<n;t++)if(weight[t]){
        Side nx;
        if(!add(s,k,t,a,nx))continue;
        word[s][k]=t;
        if(!feasible(s,k+1,h,nx,b))continue;
        --weight[t];
        if(s?visit(d+1,left,nx):visit(d+1,nx,right))return true;
        ++weight[t];if(unknown)return false;
    }
    return false;
}
int main(){
    while(scanf("%d%d%lld",&n,&m,&cap)==3){
        for(int i=0;i<n;i++)if(scanf("%d",&B[i])!=1)return 2;
        for(int i=0;i<n;i++){if(scanf("%d",&W[i])!=1)return 2;weight[i]=W[i];}
        Side empty;
        // Counts include all class members: remove a vertex when scanned.
        for(int u=0;u<n;u++)for(int t=0;t<n;t++)if(!(B[u]>>t&1))empty.toFuture[u]+=W[t];
        excess=m-91;nodes=leaf=0;unknown=false;
        bool sat=visit(0,empty,empty);
        printf("%d %lld %lld",sat?1:unknown?-1:0,nodes,leaf);
        if(sat)for(int t:ord)printf(" %d",t);
        puts("");fflush(stdout);
    }
}
'''
allg=[(bi,m,w) for bi,a in enumerate(bases) for m,w in census(a)]
assert len(allg)==608
# Start with the tight edge counts, where no peel-slot loss is allowed.
allg.sort(key=lambda t:(t[1],t[0],t[2]))
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-mpopcnt","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data="".join(" ".join(map(str,(len(w),m,220000,*bases[bi],*w)))+"\n" for bi,m,w in allg)
    start=time.monotonic()
    try:
        out=subprocess.run([str(p/"s")],input=data.encode(),capture_output=True,check=True,timeout=255).stdout
    except subprocess.TimeoutExpired as e:
        out=e.stdout or b""
    ans=[list(map(int,l.split())) for l in out.splitlines()]
    stats=Counter()
    for (bi,m,w),(status,nodes,leaves,*word) in zip(allg,ans):
        stats[m,status]+=1
        if status==1:
            adj=bases[bi]
            E={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
            def blue(i,j):return (min(i,j),max(i,j)) in E
            tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in I.combinations(range(22),3))
            counts=[0,0];P=(0,9,1,8,2,7,3,6,4,5)
            for S in I.combinations(range(22),10):
                for h,T in enumerate((S,S[::-1])):
                    counts[h]+=all(not blue(T[a],T[b]) for a,b in zip(P,P[1:]))
            print("CANDIDATE",bi,w,word,"blue edges",sorted(E),"triangles",tri,"paths",counts)
            assert tri==0 and counts==[0,0]
            break
    print("attempted",len(ans),"seconds",round(time.monotonic()-start,2),"by (m,status)",sorted(stats.items()))
    print("nodes/complete words",sum(v[1] for v in ans),sum(v[2] for v in ans))
```
