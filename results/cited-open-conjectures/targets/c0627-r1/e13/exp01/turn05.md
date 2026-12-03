```python
import itertools
import math
import os
import shutil
import subprocess
import tempfile

import networkx as nx
import numpy as np

# Test the whole 4x4-core stratum symbolically, not just its sparsest supports.
# Both physical margins are required to be multiples of 8. This condition
# survives arbitrary choices of the four physical rows and columns. Conversely,
# if a 4x4 matrix avoids these pairs, deleting a middle label on each side
# embeds it into A x A with no other admissible margins.
src = r'''
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using P=array<int,4>;
constexpr int M=15, N=225;
int id(int i,int j){return (i-1)*15+j-1;}
int pc(int i){return __builtin_popcount((unsigned)i);}
struct Box {short lo[N]{}, hi[N]{};};
struct Rel {int a,b,c;};
struct Cut {short q,l;};
struct Pair {P r,c;vector<Cut> cuts;};
vector<Rel> rel;
vector<pair<int,int>> ord;
vector<Pair> allp;
int total,hard[16];
long long nodes,leaves,universal,inconsistent,cases,cap_splits;
auto beginT=chrono::steady_clock::now();
double sec(){return chrono::duration<double>(chrono::steady_clock::now()-beginT).count();}
int subset(const P &r,int m){int n=0;for(int a=0;a<4;a++)if(m>>a&1)n+=r[a];return n;}
void init(){
    for(int i=1;i<=M;i++)for(int j=1;j<=M;j++){
        for(int s=(i-1)&i;s;s=(s-1)&i)if(s<(s^i))
            rel.push_back({id(s,j),id(s^i,j),id(i,j)});
        for(int s=(j-1)&j;s;s=(s-1)&j)if(s<(s^j))
            rel.push_back({id(i,s),id(i,s^j),id(i,j)});
        if(j==M)for(int a=0;a<3;a++)if((i&(3<<a))==(2<<a))
            ord.push_back({id(i^(3<<a),M),id(i,M)});
        if(i==M)for(int a=0;a<3;a++)if((j&(3<<a))==(2<<a))
            ord.push_back({id(M,j^(3<<a)),id(M,j)});
    }
    vector<P> marg;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++)for(int c=0;c<4;c++){
        int d=6-a-b-c;if(d>=0&&d<=3)marg.push_back({8*a,8*b,8*c,8*d});
    }
    for(P r:marg)for(P c:marg){
        Pair p{r,c,{}};bool impossible=false;
        for(int i=1;i<=M;i++)for(int j=1;j<=M;j++){
            int l=subset(r,i)+subset(c,j)-48;
            if(l<=0)continue;
            if(l>7*pc(i)*pc(j)){impossible=true;continue;}
            // Restrict to a maximal maximizer of the cut violation inside
            // the two active supports. Excluded large margins can be added.
            bool keep=true;
            for(int a=0;a<4;a++){
                if(i>>a&1){if(!r[a])keep=false;}
                else if(r[a]>=7*pc(j))keep=false;
                if(j>>a&1){if(!c[a])keep=false;}
                else if(c[a]>=7*pc(i))keep=false;
            }
            if(keep)p.cuts.push_back({(short)id(i,j),(short)l});
        }
        if(!impossible)allp.push_back(p);
    }
    printf("admissible t=0 margins %zu; pair constraints after full-cap check %zu\n",
           marg.size(),allp.size());
}
bool prop(Box &x){
    bool ch=true;
    while(ch){
        ch=false;
        auto lower=[&](int a,int l){if(x.lo[a]<l){x.lo[a]=l;ch=true;}};
        auto upper=[&](int a,int u){if(x.hi[a]>u){x.hi[a]=u;ch=true;}};
        for(auto [a,b,c]:rel){
            lower(c,x.lo[a]+x.lo[b]);upper(c,x.hi[a]+x.hi[b]);
            if(x.lo[c]>x.hi[c])return false;
            lower(a,x.lo[c]-x.hi[b]);upper(a,x.hi[c]-x.lo[b]);
            if(x.lo[a]>x.hi[a])return false;
            lower(b,x.lo[c]-x.hi[a]);upper(b,x.hi[c]-x.lo[a]);
            if(x.lo[b]>x.hi[b])return false;
        }
        for(auto [a,b]:ord){ // The four row totals and column totals are sorted.
            lower(a,x.lo[b]);upper(b,x.hi[a]);
            if(x.lo[a]>x.hi[a]||x.lo[b]>x.hi[b])return false;
        }
    }
    return true;
}
// Return 0 for an empty avoiding domain, 1 for an exact object, -1 on timeout.
int dfs(Box x,const vector<int>& ids){
    if(((++nodes)&1023)==0&&sec()>237)return -1;
    if(!prop(x)){inconsistent++;return 0;}
    int best=10000,chosen=-1,breakscore=-1;
    vector<int> live;live.reserve(ids.size());
    for(int p:ids){
        int n=0,qual=0;bool blocked=false;
        for(auto [q,l]:allp[p].cuts){
            if(x.hi[q]<l){blocked=true;break;}
            if(x.lo[q]<l){n++;qual+=x.hi[q]-l+1;}
        }
        if(blocked)continue;
        if(!n){universal++;return 0;}
        live.push_back(p);
        if(n<best||(n==best&&qual>breakscore))best=n,chosen=p,breakscore=qual;
    }
    if(chosen>=0){
        vector<Cut> cs;
        for(auto e:allp[chosen].cuts)if(x.lo[e.q]<e.l)cs.push_back(e);
        sort(cs.begin(),cs.end(),[&](Cut a,Cut b){
            return (a.l-x.lo[a.q])*(x.hi[b.q]-x.lo[b.q]+1)<
                   (b.l-x.lo[b.q])*(x.hi[a.q]-x.lo[a.q]+1);
        });
        // Disjoint cases: first violated cut. Requiring all preceding cuts
        // to hold is valid and strengthens subsequent rectangle propagation.
        for(auto [q,l]:cs){
            if(x.hi[q]<l)return dfs(x,live);
            if(x.lo[q]>=l)continue;
            Box y=x;y.hi[q]=l-1;
            int ans=dfs(y,live);if(ans)return ans;
            x.lo[q]=l;
            if(cs.size()>2&&!prop(x)){inconsistent++;return 0;}
        }
        return 0;
    }
    // Every pair is blocked, but the rectangle intervals may be incompatible.
    // Complete the cells before accepting a matrix. At singleton cells the
    // rectangle equalities enforce all sums exactly.
    int q=-1;
    for(int a=0;a<4;a++)for(int b=0;b<4;b++){
        int t=id(1<<a,1<<b);
        if(x.lo[t]<x.hi[t]&&(q<0||x.hi[t]-x.lo[t]>x.hi[q]-x.lo[q]))q=t;
    }
    if(q<0){
        int s=0;for(int i=0;i<4;i++)for(int j=0;j<4;j++)
            s+=(hard[4*i+j]=x.lo[id(1<<i,1<<j)]);
        if(s!=total)abort();
        leaves++;return 1;
    }
    cap_splits++;
    int mid=(x.hi[q]+x.lo[q])/2;
    Box y=x;y.hi[q]=mid;
    int ans=dfs(y,live);if(ans)return ans;
    x.lo[q]=mid+1;return dfs(x,live);
}
int run(){
    vector<P> classes;
    for(int a=0;a<4;a++)for(int b=0;b<=a;b++)for(int c=0;c<=b;c++)for(int d=0;d<=c;d++){
        P f={a,b,c,d};int lo=0,hi=0;
        for(int v:f){lo+=8*v;hi+=min(28,8*v+7);}
        if(lo<=total&&total<=hi)classes.push_back(f);
    }
    for(P r:classes)for(P c:classes){
        if(c>r)continue; // transposition
        if(sec()>237)return -1;
        Box x;
        for(int i=1;i<=M;i++)for(int j=1;j<=M;j++)x.hi[id(i,j)]=7*pc(i)*pc(j);
        x.lo[id(M,M)]=x.hi[id(M,M)]=total;
        for(int a=0;a<4;a++){
            int q=id(1<<a,M),u=id(M,1<<a);
            x.lo[q]=8*r[a];x.hi[q]=min(28,8*r[a]+7);
            x.lo[u]=8*c[a];x.hi[u]=min(28,8*c[a]+7);
        }
        vector<int> ids;
        for(int p=0;p<(int)allp.size();p++){
            bool can=true;
            for(int a=0;a<4;a++)if(allp[p].r[a]>8*r[a]||allp[p].c[a]>8*c[a])can=false;
            if(can)ids.push_back(p);
        }
        cases++;
        int ans=dfs(x,ids);
        if(ans)return ans;
    }
    return 0;
}
int main(){
    init();
    for(total=81;total>=48;total--){
        nodes=leaves=universal=inconsistent=cases=cap_splits=0;
        int ans=run();
        printf("total %d status %s floor-class pairs visited %lld nodes %lld universal-pair prunes %lld interval prunes %lld completion splits %lld elapsed %.3f\n",
               total,ans<0?"TIMEOUT":ans?"AVOID":"CLOSED",cases,nodes,universal,inconsistent,cap_splits,sec());
        if(ans==1){
            printf("AVOID %d",total);for(int x:hard)printf(" %d",x);puts("");
        }
        fflush(stdout);
        if(ans)break;
    }
}
'''
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
assert cc
with tempfile.TemporaryDirectory() as tmp:
    path = os.path.join(tmp, "rectangles")
    subprocess.run([cc,"-O3","-std=c++17","-x","c++","-","-o",path],
                   input=src, text=True, check=True)
    p = subprocess.run([path], capture_output=True, text=True, check=True, timeout=250)
print(p.stdout, flush=True)

A = np.array([[0,0,0],[0,1,1],[1,0,1],[1,1,0],[1,1,1]])
B = np.array([[(m>>i)&1 for i in range(5)] for m in range(32)])
def comp(n,d):
    if d==1:
        yield (n,)
    else:
        for i in range(n+1):
            for z in comp(n-i,d-1):
                yield (i,)+z

def check(H,q):
    vv=[]
    for t in range(q):
        b=np.array([(-t)%q,t,t,t,(-2*t)%q])
        for z in comp((6*q-int(b.sum()))//q,5):
            vv.append(b+q*np.array(z))
    v=np.array(vv)
    assert np.all(v.sum(1)==6*q) and not np.any((v@A)%q)
    sub=v@B.T
    cj=np.flatnonzero(np.all(v<=H.sum(0),axis=1))
    first=None
    n=0
    hj=H@B.T
    for i in np.flatnonzero(np.all(v<=H.sum(1),axis=1)):
        k=np.minimum(v[i,:,None],hj).sum(0)
        js=cj[np.all(sub[cj]<=k,axis=1)]
        n+=len(js)
        if first is None and len(js):
            first=(v[i],v[js[0]])
    if first is None:
        return 0,None
    R,C=first
    g=nx.DiGraph()
    for i in range(5):
        g.add_edge(10,i,capacity=int(R[i]))
        g.add_edge(5+i,11,capacity=int(C[i]))
        for j in range(5):
            g.add_edge(i,5+j,capacity=int(H[i,j]))
    f,flow=nx.maximum_flow(g,10,11)
    x=np.array([[flow[i][5+j] for j in range(5)] for i in range(5)])
    assert f==x.sum()==6*q and np.all((0<=x)&(x<=H))
    assert not np.any((x.sum(0)@A)%q) and not np.any((x.sum(1)@A)%q)
    return n,(x.tolist(),math.prod(math.comb(int(a),int(b)) for a,b in zip(H.flat,x.flat)))

for line in p.stdout.splitlines():
    if line.startswith("AVOID "):
        n,*raw=map(int,line.split()[1:])
        h=np.zeros((5,5),dtype=int)
        h[np.ix_([0,1,3,4],[0,1,3,4])]=np.array(raw).reshape(4,4)
        assert h.sum()==n and np.all((0<=h)&(h<=7)) and check(h,8)==(0,None)
        print("independent all-margin verification: exact N48=0, total",n,"h =",h.tolist())
        if n==81:
            for i in range(25):
                M=2*h+1
                M.flat[i]-=1
                assert M.sum()==186 and M.max()<=15
                k,w=check(M,16)
                print("omit",divmod(i,5),"feasible pairs",k,
                      "profile and indexed contribution" if k else "exact N96",
                      w if k else 0,flush=True)
```
