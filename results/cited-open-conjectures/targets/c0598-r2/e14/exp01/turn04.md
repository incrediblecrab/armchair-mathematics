```python
import itertools, subprocess, tempfile
from pathlib import Path
import networkx as nx

# Delete petals with empty K-footprint in a half: their closed neighborhoods
# there are contained in the root's. Test the reduced half, not the full G.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
using P = array<int,7>;
int G[12],K[7],n,id,d,F[3],E[3],V,bit[128],popc[2048];
vector<int> T;
vector<P> aut;
int trans[5040][128], rel[128][128];
long long ct[4][5], corehits[4], hit; bool seen[4];
int pc(int t){return __builtin_popcount((unsigned)t);}
void edge(int x,int y){G[x]|=1<<y;G[y]|=1<<x;}
void build(int k,int mask){
    n=8+k;V=(1<<n)-1;fill(G,G+n,0);copy(K,K+7,G);
    int q=0;
    for(int i=0;i<k;i++){
        edge(7,8+i);
        for(int m=F[i];m;m&=m-1)edge(__builtin_ctz(m),8+i);
        for(int j=0;j<i;j++,q++)if(mask>>q&1)edge(8+i,8+j);
    }
}
bool path(int x,int avail,int left){
    int q=G[x]&avail;
    if(left==2)return q!=0;
    for(;q;q&=q-1){int y=__builtin_ctz(q);
        if(path(y,avail&~G[x]&~(1<<y),left-1))return true;}
    return false;
}
bool p6(){for(int i=0;i<n;i++)if(path(i,V^(1<<i),6))return true;return false;}
int comp(int s){
    int t=s&-s,old=0;
    while(old!=t){
        int a=t&~old;old=t;
        for(;a;a&=a-1)t|=s&G[__builtin_ctz(a)];
    }
    return t;
}
bool dismantles(int s){
    while(s&(s-1)){
        int old=s;
        for(int a=s;a&&s==old;a&=a-1){
            int x=__builtin_ctz(a), X=G[x]&s;
            for(int b=X;b;b&=b-1){int y=__builtin_ctz(b);
                if(!(X&~(G[y]|(1<<y)))){s^=1<<x;break;}}
        }
        if(s==old)return false;
    }
    return true;
}
bool hard(int s){
    while(s){int u=comp(s);if(pc(u)>=4&&!dismantles(u))return true;s^=u;}
    return false;
}
bool resists(){
    int N[11],w[11][11],reach[11][11],tmp[11][11];
    for(int x=0;x<n;x++)N[x]=G[x]|(1<<x);
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)w[x][y]=V&~(N[x]|N[y]);
    while(true){
        for(int x=0;x<n;x++)for(int y=0;y<=x;y++){
            int t=w[x][y],z=t;
            if(!t)return false;
            for(;t;t&=t-1)z|=G[__builtin_ctz(t)];
            reach[x][y]=reach[y][x]=z;
        }
        for(int x=0;x<n;x++)for(int y=0;y<n;y++){
            int m=V;
            for(int a=N[x];a&&m;a&=a-1)m&=reach[__builtin_ctz(a)][y];
            tmp[x][y]=m;
        }
        bool stable=true;
        for(int x=0;x<n;x++)for(int y=0;y<=x;y++){
            int m=w[x][y];
            for(int a=N[y];a&&m;a&=a-1)m&=tmp[x][__builtin_ctz(a)];
            if(!m)return false;
            if(m!=w[x][y])stable=false;
            w[x][y]=w[y][x]=m;
        }
        if(stable)return true;
    }
}
void test(int k,int mask){
    ct[k][0]++;
    build(k,mask);
    if(comp(V)!=V)return;
    for(int i=0;i<n;i++)if(pc(G[i])>7)return;
    ct[k][1]++;
    // A cop at x confines the robber to G-N[x]. A second cop can
    // enter any component, so some component must resist dismantling.
    for(int x=0;x<n;x++)if(!hard(V&~(G[x]|(1<<x))))return;
    ct[k][2]++;
    if(p6())return;
    ct[k][3]++;
    if(!resists())return;
    ct[k][4]++;seen[k]=true;
    if(++hit<=60){
        printf("hit core_atlas=%d petals=",id);
        for(int i=0;i<k;i++)printf("%d,",F[i]);
        printf(" internal=%d\n",mask);
    }
}
bool canonical(int k){
    for(size_t a=1;a<aut.size();a++){
        int Z[3];
        for(int i=0;i<k;i++)Z[i]=trans[a][F[i]];
        sort(Z,Z+k);
        if(lexicographical_compare(Z,Z+k,F,F+k))return false;
    }
    return true;
}
void solve(){
    for(int i=0;i<7;i++)G[i]=K[i];n=7;V=127;
    if(p6()||!hard(127))return;
    aut.clear();P perm={0,1,2,3,4,5,6};
    do{
        bool good=true;
        for(int i=0;i<7&&good;i++)for(int j=0;j<i;j++)
            if(((K[i]>>j)^(K[perm[i]]>>perm[j]))&1){good=false;break;}
        if(good){
            int *r=trans[aut.size()];r[0]=0;
            for(int t=1;t<128;t++)r[t]=r[t&(t-1)]|1<<perm[__builtin_ctz(t)];
            aut.push_back(perm);
        }
    }while(next_permutation(perm.begin(),perm.end()));
    T.clear();fill(seen,seen+4,false);
    for(int t=1;t<127;t++){
        F[0]=t;build(1,0);if(!p6())T.push_back(t);
    }
    for(int s:T)for(int t:T)if(s<=t){
        F[0]=s;F[1]=t;int r=0;
        for(int b=0;b<2;b++){build(2,b);if(!p6())r|=1<<b;}
        rel[t][s]=rel[s][t]=r;
    }
    for(int s:T){
        F[0]=s;
        if(canonical(1))test(1,0);
        for(int t:T)if(s<=t&&rel[s][t]){
            F[1]=t;
            if(canonical(2))for(int b=0;b<2;b++)if(rel[s][t]>>b&1)test(2,b);
            for(int u:T)if(t<=u&&rel[t][u]&&rel[s][u]){
                F[2]=u;if(!canonical(3))continue;
                for(int b=0;b<8;b++){
                    if(!(rel[s][t]>>(b&1)&1)||!(rel[s][u]>>(b>>1&1)&1)||!(rel[t][u]>>(b>>2)&1))continue;
                    test(3,b);
                }
            }
        }
    }
    for(int i=1;i<=3;i++)corehits[i]+=seen[i];
}
int main(){
    while(scanf("%d",&id)==1){
        for(int i=0;i<7;i++)assert(scanf("%d",K+i)==1);
        solve();
    }
    for(int k=1;k<=3;k++){
        printf("active=%d tuples+internal masks, connected/cap, all fixed guards, P6-free, two-cop resistant:",k);
        for(auto c:ct[k])printf(" %lld",c);
        printf("; resistant core classes %lld\n",corehits[k]);
    }
}
'''
atlas = nx.graph_atlas_g()
inp = ''.join(str(i)+' '+' '.join(str(sum(1<<v for v in g[u])) for u in range(7))+'\n'
              for i,g in enumerate(atlas) if len(g)==7)
with tempfile.TemporaryDirectory() as d:
    p=Path(d)/'small.cpp'; p.write_text(src)
    exe=Path(d)/'small'
    subprocess.run(['c++','-std=c++17','-O3',str(p),'-o',str(exe)],check=True)
    subprocess.run([str(exe)],input=inp,text=True,check=True)
```
