```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <utility>
#include <vector>
using namespace std;
using XY=array<int,2>;
using Pair=array<int,2>;
const int N=8;
int id[9][9], nv;
XY xy[45];
vector<array<int,4>> rh;
vector<Pair> edges[3][128];
int eqpairs[128];
struct UF {
    int p[45];
    UF(){for(int j=0;j<45;j++)p[j]=j;}
    int root(int i){while(i!=p[i]){p[i]=p[p[i]];i=p[i];}return i;}
    void join(int a,int b){a=root(a);b=root(b);if(a!=b)p[b]=a;}
};
int at(XY v){
    if(v[0]<0 || v[1]<0 || v[0]+v[1]>N)return -1;
    return id[v[0]][v[1]];
}
XY add(XY x, XY y,int k=1){return {x[0]+k*y[0],x[1]+k*y[1]};}
void setup(){
    for(int i=0;i<=N;i++)for(int j=0;i+j<=N;j++){
        id[i][j]=nv;xy[nv++]={i,j};
    }
    XY dirs[4]={{1,0},{0,1},{-1,1},{-1,0}};
    for(int t=0;t<3;t++)for(int j=0;j<nv;j++){
        XY x=xy[j],a=add(x,dirs[t]),b=add(x,dirs[t+1]),c=add(a,dirs[t+1]);
        if(at(a)>=0 && at(b)>=0 && at(c)>=0)
            rh.push_back({at(a),at(b),j,at(c)});
    }
    XY corner[3]={{0,0},{N,0},{0,N}};
    XY along[3]={{1,0},{-1,1},{0,-1}};
    XY inward[3]={{0,1},{-1,0},{1,-1}};
    for(int w=0;w<128;w++){
        int a=0;
        for(int b=1;b<=8;b++)if(b==8 || (w>>(b-1)&1)){
            int k=b-a;
            eqpairs[w]+=k*(k-1)/2;
            for(int t=0;t<3;t++)
                for(int h=1;h<k;h++)for(int u=a;u<b-h;u++){
                    XY x=add(add(corner[t],along[t],u),inward[t],h);
                    edges[t][w].push_back({at(x),at(add(x,along[t]))});
                }
            a=b;
        }
    }
}
int main(){
    setup();
    if(nv!=45 || rh.size()!=84)abort();
    UF base;
    for(int i=0;i<nv;i++)if(!xy[i][0] || !xy[i][1] || xy[i][0]+xy[i][1]==8)base.join(0,i);
    map<int,long> upperhist,planes,unproved,movehist;
    map<Pair,long> deficits;
    map<int,array<int,3>> firstfail;
    int bases=0;
    for(int a=0;a<128;a++){
        UF A=base;
        for(auto e:edges[0][a])A.join(e[0],e[1]);
        for(int b=a;b<128;b++){
            UF B=A;
            for(auto e:edges[1][b])B.join(e[0],e[1]);
            for(int c=a;c<128;c++){
                if(c==a && b!=a)continue; // one representative per cyclic orbit
                int mult=(a==b && b==c)?1:3;
                UF C=B;
                for(auto e:edges[2][c])C.join(e[0],e[1]);
                int lab[45],labels[45]{},ub=0;
                int anchor=C.root(0);
                for(int i=0;i<nv;i++){
                    int r=C.root(i);
                    if(r!=anchor && !labels[r])labels[r]=++ub;
                    lab[i]=labels[r];
                }
                upperhist[ub]+=mult;
                int stat=21-eqpairs[a]-eqpairs[b]-eqpairs[c];
                if(stat>=0 && stat<=3)deficits[{stat,ub}]+=mult;
                if(ub!=2)continue;
                bases++;
                planes[stat]+=mult;
                vector<Pair> normals;
                for(auto t:rh){
                    Pair v{};
                    for(int j=0;j<4;j++)if(lab[t[j]])v[lab[t[j]]-1]+=(j<2?1:-1);
                    if(v!=Pair{0,0})normals.push_back(v);
                }
                sort(normals.begin(),normals.end());
                normals.erase(unique(normals.begin(),normals.end()),normals.end());
                // In a two-dimensional fiber with ub=2 the component
                // translations form its whole direction space. At an integral
                // relative-interior hive each nonconstant slack is at least 1.
                int moves=0;
                for(int i=-3;i<=3;i++)for(int j=-3;j<=3;j++){
                    if(!i && !j)continue;
                    bool feasible=true;
                    for(auto n:normals)if(n[0]*i+n[1]*j < -1){feasible=false;break;}
                    moves+=feasible;
                }
                movehist[moves]+=mult;
                if(moves<3){
                    unproved[stat]+=mult;
                    if(!firstfail.count(stat)){
                        firstfail[stat]={a,b,c};
                        printf("unresolved stat=%d oriented gap masks %d,%d,%d moves=%d projected normals",stat,a,b,c,moves);
                        for(auto p:normals)printf(" (%d,%d)",p[0],p[1]);puts("");
                    }
                }
            }
        }
    }
    long total=0;
    printf("all ordered gap patterns by contraction upper bound:");
    for(auto kv:upperhist){printf(" %d:%ld",kv.first,kv.second);total+=kv.second;}
    printf("\ntotal %ld; cyclic plane representatives %d\n",total,bases);
    if(total!=128L*128*128)abort();
    printf("ub=2 by flag statistic:");for(auto kv:planes)printf(" %d:%ld",kv.first,kv.second);
    printf("\nnumber of guaranteed nonzero integral moves in [-3,3]^2:");
    for(auto kv:movehist)printf(" %d:%ld",kv.first,kv.second);
    printf("\nub=2 unresolved by statistic:");for(auto kv:unproved)printf(" %d:%ld",kv.first,kv.second);
    printf("\nsmall nonnegative flag statistics classified by actual contraction bound:");
    for(auto kv:deficits)printf(" (%d,%d):%ld",kv.first[0],kv.first[1],kv.second);
    puts("");
}
'''
with TemporaryDirectory() as d:
    p = Path(d)/"planes.cc"
    p.write_text(src)
    exe = str(Path(d)/"planes")
    subprocess.run(["c++","-O3","-std=c++17",str(p),"-o",exe],check=True)
    subprocess.run([exe],check=True)
```
