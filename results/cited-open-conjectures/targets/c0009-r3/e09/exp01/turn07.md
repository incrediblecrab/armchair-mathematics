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
#include <map>
#include <vector>
using namespace std;
using T=array<int,3>;
struct Lang{vector<T> g;int root;};
map<T,Lang> langs;
int rems[3],W3[18],N;
map<T,int> uniqs;
vector<T> go;
int gen(int k,const int*dp){
    if(k==N)return 1;
    T out{};
    for(int t=0;t<3;t++)if(rems[t]){
        int nx[18],col=1;bool ok=true;
        for(int i=k-1;i>=0;i--){
            nx[i]=dp[i];
            if(t+W3[i]==1)continue;
            int a=1+col,b=1+dp[i];
            if(max(a,b)>=10){ok=false;break;}
            nx[i]=max(nx[i],a);col=max(col,b);
        }
        if(ok){nx[k]=1;W3[k]=t;--rems[t];out[t]=gen(k+1,nx);++rems[t];}
    }
    if(out==T{})return 0;
    auto it=uniqs.find(out);if(it!=uniqs.end())return it->second;
    int i=go.size();go.push_back(out);uniqs.emplace(out,i);return i;
}
Lang& get(T shape){
    auto it=langs.find(shape);if(it!=langs.end())return it->second;
    N=0;for(int i=0;i<3;i++){rems[i]=shape[i];N+=rems[i];}
    int dp[18]{};go.assign(2,T{});uniqs.clear();int rt=gen(0,dp);
    return langs.emplace(shape,Lang{move(go),rt}).first->second;
}
int n,adj[16],W[16],C[128],nc,ns,w[22],lefts[16];
struct Step {const T* g;int j,t;};
vector<Step> step[16];
vector<int> st[23];
unsigned long long nodes,cap;
bool unknown;
int sumw(int s){
    int a=0;while(s){int i=__builtin_ctz(s);s&=s-1;a+=W[i];}return a;
}
bool visit(int k,const int*dp){
    if(++nodes>cap){unknown=true;return false;}
    if(k==22)return true;
    for(int t=0;t<n;t++)if(lefts[t]){
        bool ok=true;auto &s=st[k],&ss=st[k+1];
        for(auto e:step[t])if(!e.g[s[e.j]][e.t]){ok=false;break;}
        if(!ok)continue;
        int nx[22],col=1;
        for(int i=k-1;i>=0;i--){
            nx[i]=dp[i];if(adj[t]>>w[i]&1)continue;
            int a=1+col,b=1+dp[i];if(max(a,b)>=10){ok=false;break;}
            nx[i]=max(nx[i],a);col=max(col,b);
        }
        if(!ok)continue;
        ss=s;for(auto e:step[t])ss[e.j]=e.g[s[e.j]][e.t];
        nx[k]=1;w[k]=t;--lefts[t];
        if(visit(k+1,nx))return true;
        ++lefts[t];if(unknown)return false;
    }
    return false;
}
int main(){
    while(scanf("%d%d%llu",&n,&nc,&cap)==3){
        for(int i=0;i<n;i++)if(scanf("%d",&adj[i])!=1)return 2;
        for(int i=0;i<n;i++){if(scanf("%d",&W[i])!=1)return 2;lefts[i]=W[i];step[i].clear();}
        for(int i=0;i<nc;i++)if(scanf("%d",&C[i])!=1)return 2;
        struct Rule{int a,b,c;T z;};
        vector<Rule> rules;
        for(int i=0;i<nc;i++)for(int j=0;j<i;j++){
            int c=C[i]&C[j];if(!c)continue;
            int a=C[i]^c,b=C[j]^c;
            T z{sumw(a),sumw(b),sumw(c)};
            if(z[0]+z[1]+z[2]<10)continue;
            if(z[0]>z[1]){swap(a,b);swap(z[0],z[1]);}
            rules.push_back({a,b,c,z});
        }
        sort(rules.begin(),rules.end(),[](auto a,auto b){
            return a.z[0]+a.z[2]!=b.z[0]+b.z[2]?a.z[0]+a.z[2]>b.z[0]+b.z[2]:a.z[2]>b.z[2];
        });
        ns=0;st[0].clear();
        for(auto rule:rules){
            auto &D=get(rule.z);
            st[0].push_back(D.root);
            for(int t=0;t<n;t++){
                int x=(rule.a>>t&1)?0:(rule.b>>t&1)?1:(rule.c>>t&1)?2:-1;
                if(x>=0)step[t].push_back({D.g.data(),ns,x});
            }
            ns++;
        }
        nodes=0;unknown=false;int dp[22]{};
        bool sat=visit(0,dp);
        printf("%d %llu %d",sat?1:unknown?-1:0,nodes,ns);
        if(sat)for(int t:w)printf(" %d",t);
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

allg=[]
for bi,adj in enumerate(bases):
    C,ww=census(adj)
    allg.extend((bi,m,w,C) for m,w in ww)
assert len(allg)==608
with tempfile.TemporaryDirectory() as d:
    p=pathlib.Path(d)
    (p/"s.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    data="".join(" ".join(map(str,(len(w),len(C),250000,*bases[bi],*w,*C)))+"\n" for bi,m,w,C in allg)
    start=time.monotonic()
    try:
        raw=subprocess.run([str(p/"s")],input=data.encode(),capture_output=True,timeout=255,check=True).stdout
    except subprocess.TimeoutExpired as e:
        raw=e.stdout or b""
    ans=[list(map(int,l.split())) for l in raw.splitlines()]
    stats=Counter()
    for (bi,m,w,C),(status,nodes,nrules,*word) in zip(allg,ans):
        stats[bi,status]+=1
        if status==1:
            adj=bases[bi]
            E={(i,j) for i,j in I.combinations(range(22),2) if adj[word[i]]>>word[j]&1}
            def blue(i,j):return (min(i,j),max(i,j)) in E
            tri=sum(blue(i,j) and blue(i,k) and blue(j,k) for i,j,k in I.combinations(range(22),3))
            counts=[0,0];P=(0,9,1,8,2,7,3,6,4,5)
            for S in I.combinations(range(22),10):
                for h,T in enumerate((S,S[::-1])):
                    counts[h]+=all(not blue(T[a],T[b]) for a,b in zip(P,P[1:]))
            print("CANDIDATE",bi,w,word,"blue edge list",sorted(E),"triangles",tri,"paths",counts,flush=True)
            assert tri==0 and counts==[0,0]
            break
    print("attempted",len(ans),"seconds",round(time.monotonic()-start,2),"exhausted=0 capped=-1",sorted(stats.items()))
    print("completed nodes max",max((v[1] for v in ans if v[0]==0),default=0),"total",sum(v[1] for v in ans))
```
