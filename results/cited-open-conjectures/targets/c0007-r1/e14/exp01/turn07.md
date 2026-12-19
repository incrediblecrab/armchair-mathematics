```python
from itertools import combinations as C, combinations_with_replacement as CW, permutations
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import subprocess

start = monotonic()
A = range(4)
pairs = list(C(A,2))
P = []
for s in (26,27,28):
    for r in range(5,s-20):
        zs = [z for z in CW([u for u in range(1,16) if u.bit_count()>=2],r)
              if sum(u.bit_count()-1 for u in z)==s-21]
        for m in CW(range(5),4):
            if sum(m)!=21-r:
                continue
            maps = [[sum(1<<p[i] for i in A if h>>i&1) for h in range(16)]
                    for p in permutations(A) if tuple(m[i] for i in p)==m]
            for z in zs:
                d = tuple(m[i]+sum(h>>i&1 for h in z) for i in A)
                if min(d)>=6 and all(2+m[i]+m[j]+z.count(1<<i|1<<j)<=12 for i,j in pairs):
                    if all(tuple(sorted(f[h] for h in z))>=z for f in maps):
                        P.append((s,m,z,d))
assert Counter(p[0] for p in P)=={26:4,27:29,28:177}

# Keep the actual order of each root relative to its singleton clique.
# A global minimal blocker need not restrict to a minimal blocker on a
# sector, so the exact sector catalogue below retains all supergraphs.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
struct Profile{int s,m[4],d[4],q[6],heavy;};
struct Sector{
    int a,b,q,needL,needR;
    int val[5][5][2][2][3][3];
};
struct Dir{int g,p[4];};
vector<Dir> dirs;
vector<Profile> prof;
vector<Sector> sectors;
map<array<int,5>,int> sid;
int ids[256][6],B[12]{},pc[4096]{},before[4096]{};
long long count12=0;
using Bucket=unordered_set<U>;
Bucket cat[5][5][5][5][5][2];
bool wanted[5][5][5]{};
int lo(int x){return x&-x;}
int ix(int x){return __builtin_ctz((unsigned)x);}
int c2(int x){return x*(x-1)/2;}
void save(int i,int j,int l,int r,int u,int opt,int def){
    int a=pc[l],b=pc[r],q=pc[u];
    int L[4]{},R[4]{},k=0;
    for(int z=l;z;z^=lo(z))L[k++]=pc[B[ix(z)]&(r|u)];
    k=0;
    for(int z=r;z;z^=lo(z))R[k++]=pc[B[ix(z)]&(l|u)];
    sort(L,L+a);sort(R,R+b);
    U code=opt|(def<<6);
    for(int h=0;h<a;h++)code|=U(L[h])<<(12+4*h);
    for(int h=0;h<b;h++)code|=U(R[h])<<(28+4*h);
    cat[a][b][q][pc[l&((1<<i)-1)]][pc[r&((1<<j)-1)]][i>j].insert(code);
}
void dfs(int,int,int,int);
void ext(int n,int e,int D,int H,int red,int rem){
    int s=((1<<n)-1)^red;
    if(!((s&(s-1))&H)){
        B[n]=s;
        for(int z=s;z;z^=lo(z))B[ix(z)]|=1<<n;
        dfs(n+1,e+pc[s],D|s,H|(s&before[s&D]));
        for(int z=s;z;z^=lo(z))B[ix(z)]^=1<<n;
        B[n]=0;
    }
    while(rem){
        int v=lo(rem);rem^=v;ext(n,e,D,H,red|v,rem&B[ix(v)]);
    }
}
void dfs(int n,int e,int D,int H){
    if(n==12)count12++;
    int all=(1<<n)-1;
    if(n>=8)for(int i=0;i<n;i++)
    for(int w=all&~B[i]&~((1<<(i+1))-1);w;w^=lo(w)){
        int j=ix(w),u=B[i]&B[j],l=B[i]^u,r=B[j]^u;
        int a=pc[l],b=pc[r],q=pc[u];
        if(a>4||b>4||q>4||!wanted[min(a,b)][max(a,b)][q])continue;
        int opt=e-c2(a+1)-c2(b+1)-2*q,def=0;
        for(int h=u;h;h^=lo(h))def+=max(0,6-pc[B[ix(h)]]);
        if(a<=b)save(i,j,l,r,u,opt,def);
        if(b<=a)save(j,i,r,l,u,opt,def);
    }
    if(n<12)ext(n,e,D,H,0,all);
}
void build(){
    for(Sector& v:sectors){
        for(int i=0;i<=v.a;i++)for(int j=0;j<=v.b;j++)for(int o=0;o<2;o++){
            auto &out=v.val[i][j][o];
            for(auto& G:out)for(auto& L:G)fill(begin(L),end(L),10000);
            for(U h:cat[v.a][v.b][v.q][i][j][o]){
                int opt=h&63,def=(h>>6)&63,L=0,R=0;
                for(int k=0;k<v.a;k++)L+=min(v.needL,int((h>>(12+4*k))&15));
                for(int k=0;k<v.b;k++)R+=min(v.needR,int((h>>(28+4*k))&15));
                for(int g=0;g<=1;g++)for(int p=0;p<=2-g;p++)for(int t=0;t<=2-g;t++)
                    out[g][p][t]=min(out[g][p][t],2*opt+g*def-p*L-t*R);
            }
        }
    }
}
struct Result{int best,b89,b90,total;};
Result evaluate(int id){
    auto &v=prof[id];int fixed=v.s;
    for(int t:v.m)fixed+=c2(t);
    vector<int> constant;
    for(auto &c:dirs){
        int z=2*fixed+c.g*v.heavy;
        for(int i=0;i<4;i++)z+=c.p[i]*v.m[i]*(v.d[i]-v.m[i]);
        constant.push_back(z);
    }
    int perm[]={0,1,2,3},best=999,b89=0,b90=0,total=0;
    do{
        int pos[4];
        for(int i=0;i<4;i++)pos[perm[i]]=i;
        for(int a=0;a<=v.m[0];a++)for(int b=0;b<=v.m[1];b++)
        for(int c=0;c<=v.m[2];c++)for(int d=0;d<=v.m[3];d++){
            int rank[]={a,b,c,d};
            int (*tables[6])[3][3];int k=0;
            for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++)
                tables[k]=sectors[ids[id][k]].val[rank[i]][rank[j]][pos[i]>pos[j]];
            // Lower bound on twice the total blue budget. Singleton
            // deficits charge only missing edges incident to that class;
            // double-support deficits can charge the other endpoint.
            // Each missing edge receives at most two units of charge.
            int lb=0;
            for(int n=0;n<(int)dirs.size();n++){
                auto &w=dirs[n];int z=constant[n],k=0;
                for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++)
                    z+=tables[k][w.g][w.p[i]][w.p[j]];
                lb=max(lb,z);
            }
            best=min(best,(lb+1)/2);total++;b89+=lb<=178;b90+=lb<=180;
        }
    }while(next_permutation(perm,perm+4));
    return {best,b89,b90,total};
}
int main(){
    int n;cin>>n;
    for(int id=0;id<n;id++){
        Profile v;cin>>v.s;
        for(int& x:v.m)cin>>x;for(int& x:v.d)cin>>x;for(int& x:v.q)cin>>x;
        cin>>v.heavy;prof.push_back(v);
        int k=0;
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,k++){
            int a=v.m[i],b=v.m[j],q=v.q[k],x=v.d[i]-a,y=v.d[j]-b;
            wanted[a][b][q]=true;
            array<int,5> key{a,b,q,x,y};
            if(!sid.count(key)){int num=sectors.size();sid[key]=num;sectors.push_back({a,b,q,x,y,{}});}
            ids[id][k]=sid[key];
        }
    }
    for(int h=1;h<4096;h++){pc[h]=pc[h^lo(h)]+1;before[h]=(1<<(31-__builtin_clz(h)))-1;}
    dfs(0,0,0,0);assert(count12==301);build();
    for(int g=0;g<=1;g++)for(int a=0;a<=2-g;a++)for(int b=0;b<=2-g;b++)
    for(int c=0;c<=2-g;c++)for(int d=0;d<=2-g;d++)dirs.push_back({g,{a,b,c,d}});
    for(int id=0;id<n;id++){
        auto r=evaluate(id);
        cout<<id<<" "<<r.best<<" "<<r.b89<<" "<<r.b90<<" "<<r.total<<"\n";
    }
}
'''
data = [str(len(P))]
for s,m,z,d in P:
    q = [z.count(1<<i|1<<j) for i,j in pairs]
    heavy = sum(6-u.bit_count() for u in z if u.bit_count()>2)
    data.append(" ".join(map(str,(s,*m,*d,*q,heavy))))
with TemporaryDirectory() as tmp:
    exe = str(Path(tmp)/"ranks")
    subprocess.run(["c++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   input=src,text=True,check=True)
    res = subprocess.run([exe],input="\n".join(data)+"\n",text=True,capture_output=True,
                         check=True,timeout=255)
records = [tuple(map(int,line.split())) for line in res.stdout.splitlines()]
assert len(records)==len(P)
for s in (26,27,28):
    R=[row for row in records if P[row[0]][0]==s]
    print("s",s,"profile minimum-budget lower bounds",sorted(Counter(x[1] for x in R).items()))
    for col,e in ((2,89),(3,90)):
        live=[x for x in R if x[col]]
        print("budget",e,"profiles surviving",len(live),"anchor order/rank configurations",
              sum(x[col] for x in live),"of",sum(x[4] for x in R))
        print("five sparsest surviving profiles (singletons, residual support masks, surviving ranks)",
              [(P[x[0]][1],P[x[0]][2],x[col]) for x in sorted(live,key=lambda r:r[col])[:5]])
    print("excluded at 90 (first twelve)",[(P[x[0]][1],P[x[0]][2],x[1]) for x in R if not x[3]][:12])
print("elapsed", round(monotonic()-start,2))
```
