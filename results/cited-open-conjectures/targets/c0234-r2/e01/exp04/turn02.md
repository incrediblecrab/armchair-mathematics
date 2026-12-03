```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Count unrestricted solutions by splitting the normalized cycle into two paths.
# Use the first three coefficient equations to index the second paths; use
# evaluations for cheap rejection, then check every coefficient of each survivor.
src = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
using P = array<int,12>;
int mod(int x){ x%=5; return x<0 ? x+5 : x; }
P path(const vector<int>& e,int l,int r){
    P a{},b{}; a[0]=b[0]=1;
    for(int i=l;i<r;++i){
        P c=b;
        for(int j=1;j<12;++j) c[j]=(b[j]+e[i]*a[j-1])%5;
        a=b;b=c;
    }
    return b;
}
struct Half{
    int first,last,id;
    array<P,4> p;
    array<int,4> eval;
};
unsigned char dotprod[625][625];
Half half(int id,int len,bool right){
    // For right halves the last base-4 digit is implicitly zero: c_n=1.
    vector<int> e(len); int code=id;
    for(int &v:e){v=1+(code&3);code>>=2;}
    Half h{};h.id=id;h.first=e.front();h.last=e.back();
    assert(!right || h.last==1);
    // Order deletions so the correction terms pair across the two cuts.
    h.p[0]=path(e,0,len);
    h.p[1]=right ? path(e,2,len) : path(e,0,len-2);
    h.p[2]=right ? path(e,0,len-2) : path(e,2,len);
    h.p[3]=path(e,2,len-2);
    int s1=right?h.first:h.last, s2=right?h.last:h.first;
    for(int j=0;j<12;++j){
        h.p[1][j]=h.p[1][j]*s1%5;
        h.p[2][j]=h.p[2][j]*s2%5;
        h.p[3][j]=h.p[3][j]*s1*s2%5;
    }
    for(int x=1;x<=4;++x){
        int code=0;
        for(int i=3;i>=0;--i){
            int v=0;
            for(int j=11;j>=0;--j) v=(v*x+h.p[i][j])%5;
            if(!right && (i==1 || i==2)) v=mod(-v*x*x);
            if(!right && i==3) v=v*x*x*x*x%5;
            code=5*code+v;
        }
        h.eval[x-1]=code;
    }
    return h;
}
int key(int b,int u,int v,int w){return (((b-1)*5+u)*5+v)*5+w;}
int conv(const P& a,const P& b,int j){
    int u=0;
    for(int i=0;i<=j;++i) u+=a[i]*b[j-i];
    return u;
}
struct Record{int ev[4],id;};
void run(int n){
    int t=(n-1)/2, s=n-t, m=t;
    int nb=1<<(2*(t-1)), na=1<<(2*s);
    vector<Half> B;
    for(int i=0;i<nb;++i) B.push_back(half(i,t,true));
    long long pass3=0,all=0;
    int wa=-1,wb=-1;
    for(int af=1;af<=4;++af) for(int al=1;al<=4;++al){
        array<vector<Record>,500> bucket;
        for(const auto &b:B){
            int z=mod(b.p[0][3]-al*b.p[1][1]-af*b.p[2][1]);
            auto &v=bucket[key(b.first,b.p[0][1],b.p[0][2],z)];
            v.push_back({{b.eval[0],b.eval[1],b.eval[2],b.eval[3]},b.id});
        }
        for(int id=(af-1)+((al-1)<<(2*(s-1)));
            id<al*(1<<(2*(s-1)));id+=4){
            Half a=half(id,s,false);
            int u=mod(-a.p[0][1]);
            for(int bf=1;bf<=4;++bf){
                int v=mod(-a.p[0][2]-a.p[0][1]*u+al*bf+af);
                int z=mod(-a.p[0][3]-a.p[0][2]*u-a.p[0][1]*v+
                          a.p[1][1]*bf+a.p[2][1]);
                auto &list=bucket[key(bf,u,v,z)]; pass3+=list.size();
                for(auto &r:list){
                    if(dotprod[a.eval[0]][r.ev[0]]!=1 ||
                       dotprod[a.eval[1]][r.ev[1]]!=1 ||
                       dotprod[a.eval[2]][r.ev[2]]!=1 ||
                       dotprod[a.eval[3]][r.ev[3]]!=1) continue;
                    auto &b=B[r.id];
                    bool ok=true;
                    for(int j=1;j<=m && ok;++j)
                        ok=mod(conv(a.p[0],b.p[0],j)-conv(a.p[1],b.p[1],j-2)
                             -conv(a.p[2],b.p[2],j-2)+conv(a.p[3],b.p[3],j-4))==0;
                    if(ok){++all;if(wa<0){wa=id;wb=r.id;}}
                }
            }
        }
    }
    printf("n=%d normalized mu1..3=%lld all=%lld N=%lld orbits=%lld E=%lld c=",
           n,pass3,all,4*all,all/n,
           4*all*[](int m){long long x=1;while(m--)x*=5;return x;}(m)-(1LL<<(2*n)));
    assert(all%n==0 && (n!=13 || (all==910 && pass3==139100)));
    if(wa>=0){
        for(int i=0;i<s;++i){printf("%d",1+(wa&3));wa>>=2;}
        for(int i=0;i<t;++i){printf("%d",1+(wb&3));wb>>=2;}
    }
    puts("");fflush(stdout);
}
int main(){
    for(int a=0;a<625;++a)for(int b=0;b<625;++b){
        int x=a,y=b,v=0;
        for(int j=0;j<4;++j){v+=(x%5)*(y%5);x/=5;y/=5;}
        dotprod[a][b]=v%5;
    }
    for(int n:{13,17,19})run(n);
}
"""
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
if cc:
    with tempfile.TemporaryDirectory() as d:
        p = Path(d)
        (p/"count.cpp").write_text(src)
        subprocess.run([cc,"-std=c++17","-O3",str(p/"count.cpp"),"-o",str(p/"count")],check=True)
        subprocess.run([str(p/"count")],check=True,timeout=275)
else:
    print("No native compiler; use the Python spectral-divisor enumeration instead.")
```
