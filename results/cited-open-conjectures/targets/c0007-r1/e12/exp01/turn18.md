```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

# Independent census of Z = {v : d_B(v)=6}, using the minimum-anchor
# condition on EVERY red K4. No 12-set is assumed to exist.
#
# Two red-adjacent vertices of Z have <=1 common blue neighbour, since
# their common red neighbourhood has size 11 + blue codegree <= 12.
# For a red triangle in Z the total overlap of its three blue neighbourhoods
# is <=1: its common red neighbourhood has size 4 + overlap and is a
# blue clique. Take a maximum red clique P in Z, of size p<=3. Apart
# from at most one vertex meeting two roots in blue, Z is partitioned
# into p blue cliques (root + singleton group). Between two such cliques
# there is at most one blue edge: two crossing edges either give a red
# pair with two common blues or join one vertex to the opposite root.
cpp=r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <tuple>
#include <vector>
using namespace std;
using U=unsigned;
using G=array<U,16>;
int pc(U x){return __builtin_popcount(x);}
int ct(U x){return __builtin_ctz(x);}
U bit(int x){return 1u<<x;}
int z,p,st[3],sz[3],used[3],core;
G g;
long long marked[17]{}, cls[17]{},pass[3][2][17]{};
int least[3][17],total[3][17];
struct Rep{G g;array<int,16> color;};
map<vector<int>,vector<Rep>> seen;
void flip(int u,int v){g[u]^=bit(v);g[v]^=bit(u);}
bool clique(U a,int k,bool blue){
    if(!k)return true;
    while(pc(a)>=k){int v=ct(a);a&=a-1;if(clique(a&(blue?g[v]:~g[v]),k-1,blue))return true;}
    return false;
}
bool fresh(){
    array<int,16> c{},nxt{},ord{};
    for(int i=0;i<z;++i)c[i]=pc(g[i]),ord[i]=i;
    array<array<int,17>,16> h{};
    for(;;){
        h={};
        for(int i=0;i<z;++i){
            h[i][0]=c[i];for(U a=g[i];a;a&=a-1)++h[i][1+c[ct(a)]];
        }
        sort(ord.begin(),ord.begin()+z,[&](int a,int b){return h[a]<h[b];});
        int t=0;nxt[ord[0]]=0;
        for(int i=1;i<z;++i){t+=h[ord[i]]!=h[ord[i-1]];nxt[ord[i]]=t;}
        if(nxt==c)break;c=nxt;
    }
    vector<int> key{z};
    for(int k=0;k<z;++k)if(!k||c[ord[k]]!=c[ord[k-1]]){
        key.push_back(k);key.push_back(pc(g[ord[k]]));
        for(int j=0;j<=c[ord[z-1]];++j)key.push_back(h[ord[k]][j+1]);
    }
    auto &list=seen[key];
    for(auto &r:list){
        array<U,16> choices{};
        for(int i=0;i<z;++i)for(int j=0;j<z;++j)if(c[i]==r.color[j])choices[i]|=bit(j);
        auto iso=[&](auto&&self,array<U,16> d,U rem,U free)->bool{
            if(!rem)return true;int x=-1,k=17;
            for(U a=rem;a;a&=a-1){
                int v=ct(a),n=pc(d[v]&free);if(!n)return false;if(n<k){k=n;x=v;}
            }
            U opts=d[x]&free;
            while(opts){
                int y=ct(opts);opts&=opts-1;auto e=d;U left=rem^bit(x);
                for(U a=left;a;a&=a-1){int v=ct(a);e[v]&=(g[v]&bit(x))?r.g[y]:~r.g[y];}
                if(self(self,e,left,free^bit(y)))return true;
                for(U a=opts;a;a&=a-1){int v=ct(a);
                    if(!((r.g[v]^r.g[y])&~(bit(v)|bit(y))))opts^=bit(v);}
            }
            return false;
        };
        if(iso(iso,choices,bit(z)-1,bit(z)-1))return false;
    }
    list.push_back({g,c});return true;
}
void columns(){
    int n=25-z,inc=6*z,availPairs=0,tris=0,overlapZ=0;
    U all=bit(z)-1,bad[16]{},red[16]{};
    for(int i=0;i<z;++i){
        inc-=pc(g[i]);red[i]=all&~(g[i]|bit(i));
        for(U a=red[i]&(bit(i)-1);a;a&=a-1){
            int j=ct(a);
            if(g[i]&g[j])bad[i]|=bit(j);else ++availPairs;
            for(U q=red[i]&red[j]&(bit(j)-1);q;q&=q-1){
                int k=ct(q);++tris;
                int ov=pc(g[i])+pc(g[j])+pc(g[k])-pc(g[i]|g[j]|g[k]);
                assert(ov<=1);overlapZ+=ov;
            }
        }
    }
    // For given incidence count k retain the minimum dual cost of one
    // exterior vertex. Its true weight is global degree minus six.
    // Charge red-pair consumption and misses of red zero triangles with
    // integer multipliers. Each red pair is consumed at most once;
    // each red triangle is missed by at least 4+its Z-overlap vertices.
    const int NP=9,INF=1000000;
    const int pr[NP]={0,1,2,4,0,1,2,4,8},pt[NP]={0,0,0,0,1,1,1,1,1};
    int cost[3][NP][17];for(auto&c:cost)for(auto&r:c)fill(r,r+17,INF);
    for(U B=0;B<=all;++B){
        int k=pc(B),rp=0,miss=0,lb=max(1,k-6);
        bool ok=true;
        for(U a=B;a;a&=a-1){
            int i=ct(a);if(B&bad[i]){ok=false;break;}rp+=pc(B&red[i]&(bit(i)-1));
        }
        if(!ok||clique(B,5,true))continue;
        U H=all^B;
        for(U q=H;q;q&=q-1){
            int i=ct(q);
            lb=max(lb,pc(g[i]&B)-1);
            for(U a=red[i]&H&(bit(i)-1);a;a&=a-1){
                int j=ct(a);miss+=pc(red[i]&red[j]&H&(bit(j)-1));
                // Red triangle (i,j,exterior): its common red neighbours
                // form a clique of size <=5; count its known overlaps in Z.
                lb=max(lb,pc(g[i])+pc(g[j])+k-pc(g[i]|g[j]|B)-1);
            }
        }
        for(int t=0;t<3;++t){
            int w=max(lb,miss?2+t:0);
            if(w>n-1+k-6)continue;
            for(int j=0;j<NP;++j)
                cost[t][j][k]=min(cost[t][j][k],4*w+pr[j]*rp-pt[j]*miss);
        }
    }
    for(int t=0;t<3;++t){
        int best=0;
        for(int j=0;j<NP;++j){
            int a[100],b[100];fill(a,a+inc+1,INF);a[0]=0;
            for(int v=0;v<n;++v){
                fill(b,b+inc+1,INF);
                for(int l=0;l<=inc;++l)if(a[l]<INF)
                    for(int k=0;k<=z&&k+l<=inc;++k)if(cost[t][j][k]<INF)
                        b[l+k]=min(b[l+k],a[l]+cost[t][j][k]);
                copy(b,b+inc+1,a);
            }
            if(a[inc]==INF){best=999;break;}
            int f=a[inc]-pr[j]*availPairs+pt[j]*(4*tris+overlapZ);
            best=max(best,(f+3)/4);
        }
        least[t][z]=min(least[t][z],best);
        for(int E=89;E<=90;++E)if(best<=2*E-150)++pass[t][E-89][z];
    }
}
void record(){
    U all=bit(z)-1;
    for(int i=0;i<z;++i)if(!g[i]||pc(g[i])>6)return;
    if(clique(all,p+1,false)||clique(all,6,true))return;
    for(int i=0;i<z;++i)for(U a=(bit(i)-1)&~g[i];a;a&=a-1){
        int j=ct(a);if(pc(g[i]&g[j])>1)return;
        for(U q=(bit(j)-1)&~(g[i]|g[j]);q;q&=q-1){
            int k=ct(q);
            if(pc(g[i])+pc(g[j])+pc(g[k])-pc(g[i]|g[j]|g[k])>1)return;
        }
    }
    ++marked[z];if(!fresh())return;++cls[z];columns();
}
void extra(int mask,int i){
    if(i==p){record();return;}
    U opts=(bit(sz[i])-1)<<st[i];
    vector<U> choices;
    if(mask&bit(i)){
        choices.push_back(bit(st[i]));if(sz[i]>1)choices.push_back(opts);
    }else{
        choices.push_back(0);
        for(int j=1;j<=min(sz[i]-1,used[i]+1);++j)choices.push_back(bit(st[i]+j));
    }
    for(U x:choices){
        for(U a=x;a;a&=a-1)flip(ct(a),core);
        extra(mask,i+1);
        for(U a=x;a;a&=a-1)flip(ct(a),core);
    }
}
void crosses(int i,int j){
    if(i>=p-1){
        z=core;record();
        if(p>=2){z=core+1;for(int u=0;u<p;++u)for(int v=0;v<u;++v)extra(bit(u)|bit(v),0);}
        return;
    }
    if(j==p){crosses(i+1,i+2);return;}
    crosses(i,j+1);
    int a=used[i],c=used[j];
    for(int x=1;x<=min(sz[i]-1,a+1);++x)for(int y=1;y<=min(sz[j]-1,c+1);++y){
        used[i]=max(a,x);used[j]=max(c,y);flip(st[i]+x,st[j]+y);
        crosses(i,j+1);
        flip(st[i]+x,st[j]+y);used[i]=a;used[j]=c;
    }
}
void sizes(int i,int from){
    if(i==p){
        g.fill(0);core=0;
        for(int j=0;j<p;++j){
            st[j]=core;used[j]=0;core+=sz[j];
            for(int x=st[j];x<core;++x)for(int y=st[j];y<x;++y)flip(x,y);
        }
        crosses(0,1);return;
    }
    for(int k=from;k<=5;++k){sz[i]=k;sizes(i+1,k);}
}
int main(){
    for(auto&a:least)fill(a,a+17,999);
    for(p=1;p<=3;++p)sizes(0,1);
    printf("z marked Z-isotypes | number passing necessary incidence test for s>=26,27,28 at 89/90 | least required total excess for those s\n");
    for(int n=2;n<=16;++n){
        printf("%2d %8lld %5lld |",n,marked[n],cls[n]);
        for(int t=0;t<3;++t)printf(" %lld/%lld",pass[t][0][n],pass[t][1][n]);
        printf(" | %d %d %d\n",least[0][n],least[1][n],least[2][n]);
    }
}
'''
with TemporaryDirectory(prefix="anchor_zero_cliques_") as tmp:
    p=Path(tmp)
    (p/"zero.cpp").write_text(cpp)
    subprocess.run([shutil.which("g++") or "c++","-O3","-std=c++17","zero.cpp","-o","zero"],cwd=p,check=True)
    subprocess.run([str(p/"zero")],cwd=p,check=True,timeout=275)
```
