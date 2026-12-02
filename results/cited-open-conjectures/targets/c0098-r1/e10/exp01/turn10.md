```python
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil, subprocess

# Apply the same layer and section-profile tests to the p=37 cases previously
# set aside: three sections for every k, and four or more for k >= 7.
# Known uniform capacities are the maxima over the local orbit catalogs;
# using separate maxima per section is a relaxation of the common-axis test.
src = r"""
#include <algorithm>
#include <array>
#include <cstdio>
#include <numeric>
#include <vector>
using namespace std;
using Row=array<int,23>;
struct P {int n,f; Row u;};
int k,r,D[13],E,K[37][37],other[13][13][23],mx[13],idx[13];
vector<P> parts,opt[13];
int uniform(int d){
    if(d==k)return gcd(k-1,36);
    if(k==3 && d<=8){const int a[]={2,3,4,4,6,6};return a[d-3];}
    if(k==4 && d<=8){const int a[]={3,4,4,6,6};return a[d-4];}
    if(k==5 && d<=8){const int a[]={4,4,5,5};return a[d-5];}
    if(k==6 && d<=9){const int a[]={1,6,6,6};return a[d-6];}
    return 36;
}
void gen(int n,int left,int f,int hi,Row &u){
    if(!left){parts.push_back({n,f,u});return;}
    if(f==k)return;
    for(int a=min(hi,left);a*(k-f)>=left;--a){
        u[f]=a;gen(n,left-a,f+1,a,u);u[f]=0;
    }
}
bool dfs(int i,int left,int w,Row L,int mode){
    if(i==r)return !left;
    int start=(i && D[i]==D[i-1])?idx[i-1]:0;
    for(int a=start;a<(int)opt[i].size();++a){
        const auto &U=opt[i][a];
        int n=U.n,rem=left-n,nw=max(w,n+D[i]),space=0;
        if(rem<r-i-1 || n+D[i]+w>36+k)continue;
        for(int j=i+1;j<r;++j)
            space+=min({mx[j],36+k-nw-D[j],D[j]==D[i]?n:36});
        if(space<rem)continue;
        Row T=L;
        bool ok=true;
        for(int j=0;mode && ok && j<i;++j){
            const auto &V=opt[j][idx[j]];
            for(int s=0;ok && s<U.f;++s)for(int t=0;t<V.f;++t){
                int h=s+t+1;
                int b=K[U.u[s]][V.u[t]]-(mode==1?r-2:other[i][j][h-1]);
                if(h*b>E){ok=false;break;}
                if(mode>=2)T[h-1]=max(T[h-1],b);
            }
        }
        if(!ok)continue;
        if(mode>=2){
            for(int h=2*k-3;h>=0;--h)T[h]=max(T[h],T[h+1]);
            if(accumulate(T.begin(),T.end(),0)>E)continue;
        }
        idx[i]=a;
        if(dfs(i+1,rem,nw,T,mode))return true;
    }
    return false;
}
bool possible(int mode){
    int caps[13],total=0;
    for(int i=0;i<r;++i){
        int f=min(k,D[i]-k+1);
        caps[i]=min(36-k-D[i],E+(r-2)*f);
        if(D[i]==k)caps[i]=min(caps[i],gcd(k-1,36));
        if(mode==3)caps[i]=min(caps[i],uniform(D[i]));
        total+=caps[i];
    }
    if(total<37-k)return false;
    for(int i=0;i<r;++i){
        opt[i].clear();
        for(const auto &U:parts){
            if(U.n>caps[i] || U.n+total-caps[i]<37-k ||
               U.f>D[i]-k+1 || (!mode && U.f!=1))continue;
            int z=0;
            if(mode>=2)for(int s=0;s<U.f;++s)z+=max(0,U.u[s]-r+2);
            if(z<=E)opt[i].push_back(U);
        }
        if(opt[i].empty())return false;
        mx[i]=opt[i].front().n;
    }
    return dfs(0,37-k,0,Row{},mode);
}
void budget(int i,int lo,int room){
    if(i<r){
        for(int d=lo;d*(r-i)<=room;++d){D[i]=d;budget(i+1,d,room-d);}
        return;
    }
    E=room;
    for(int a=0;a<r;++a)for(int b=0;b<a;++b)for(int h=1;h<2*k;++h){
        int c=0;
        for(int l=0;l<r;++l)c+=(l!=a && l!=b && D[l]>=h);
        other[a][b][h-1]=c;
    }
    int stage=0;
    while(stage<4 && possible(stage))++stage;
    printf("%d %d %d",k,r,stage);
    for(int a=0;a<r;++a)printf(" %d",D[a]);
    puts("");
}
int main(){
    for(int a=1;a<=36;++a)for(int b=1;b<=36;++b){
        K[a][b]=36;
        for(int q=1;q<=36;++q)if(36%q==0)
            K[a][b]=min(K[a][b],q*((a+q-1)/q+(b+q-1)/q-1));
    }
    for(k=3;k<=12;++k){
        parts.clear();Row u{};
        for(int n=37-k;n;--n)gen(n,n,0,n,u);
        for(r=3;r*k<=36;++r)if(r==3 || k>=7)budget(0,k,36);
    }
}
"""
with TemporaryDirectory() as td:
    exe=str(Path(td)/"outer")
    subprocess.run([shutil.which("c++") or "g++","-x","c++","-std=c++17","-O3","-","-o",exe],
                   text=True,input=src,check=True)
    rows=[tuple(map(int,l.split())) for l in
          subprocess.check_output([exe],text=True,timeout=240).splitlines()]
    counts=Counter(x[:3] for x in rows)
    print("k r | all / arithmetic / old rectangle / layers / uniform local capacities")
    for k,r in sorted({x[:2] for x in rows}):
        print(k,r,[sum(counts[k,r,j] for j in range(t,5)) for t in range(5)])
    live=[(x[0],x[3:]) for x in rows if x[2]==4]
    print("Unresolved (k,D) after the relaxed common-axis test:",len(live),live)
```
