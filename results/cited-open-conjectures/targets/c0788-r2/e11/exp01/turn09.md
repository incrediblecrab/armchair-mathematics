```python
from pathlib import Path
import tempfile, subprocess

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using H=array<int,6>;
using V=array<int,5>;
constexpr unsigned ALL=(1u<<18)-1;
const int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17};
int R,h[6],y[6],state[6],sf[7],opt[9][4];
V F[9][4][9],anyF[9][9];
// State bits mean nonmonochromatic modulo 2 and 3, respectively.
V sub[2][9][9]; // increments for a monochromatic row inside C9 or C6
unsigned rot(unsigned m,int s){return ((m<<s)&ALL)|(m>>(18-s));}
int pc(unsigned m){return __builtin_popcount(m);}
void tables(){
    for(auto &a:F)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(auto &a:anyF)for(auto &v:a)v.fill(19);
    for(auto &a:sub)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(unsigned m=1;m<=ALL;++m){
        int c=pc(m);if(c>8)continue;
        int s=0;
        for(int p:{2,3}){
            int a=__builtin_ctz(m)%p;
            for(int t=0;t<18;++t)if((m>>t&1) && t%p!=a)s|=p==2?1:2;
        }
        opt[c][s]=1;
        unsigned d[9]={1};int i=0;
        for(int t=0;t<18;++t)if(m>>t&1)
            for(int k=++i;k>0;--k)d[k]|=rot(d[k-1],t);
        for(int k=0;k<=c;++k)for(int j=0;j<5;++j){
            int b=0;
            for(unsigned z=d[k];z;z>>=ds[j])b|=z&((1u<<ds[j])-1);
            int v=pc(b)-1;
            F[c][s][k][j]=min(F[c][s][k][j],v);
            anyF[c][k][j]=min(anyF[c][k][j],v);
            for(int u=0;u<2;++u)if(!(s>>u&1)){
                int p=u+2;
                if((18/p)%ds[j])continue;
                int a=__builtin_ctz(m)%p,w=0;
                for(int t=0;t<18;++t)if(d[k]>>t&1){
                    int z=(t+18*8-k*a)%18;assert(z%p==0);
                    w|=1<<(z/p%ds[j]);
                }
                sub[u][c][k][j]=min(sub[u][c][k][j],pc(w)-1);
            }
        }
    }
}
struct Occ{H k; int ker; I weight;};
vector<Occ> all,zeroes;
I C[9][9],S,T=17672631900LL;
void occ(int i,int rem,int sum,H k,I w){
    if(i==R){
        if(rem)return;
        int a=sum%18;
        Occ z{k,(3*(a%2==0)-1)*(36*(a%9==0)-8*(a%3==0)-1),w};
        S+=z.ker*w;
        if(!a)zeroes.push_back(z);
        return;
    }
    for(int t=max(0,rem-sf[i+1]);t<=min(rem,h[i]);++t){
        k[i]=t;occ(i+1,rem-t,sum+t*y[i],k,w*C[h[i]][t]);
    }
}
bool feasible(int depth){
    for(auto &o:zeroes){
        V v{},w[2]{};int proj[2]{};
        for(int i=0;i<R;++i){
            int k=o.k[i],c=h[i];
            const V &a=i<depth?F[c][state[i]][k]:anyF[c][k];
            for(int j=0;j<5;++j)v[j]+=a[j];
            for(int u=0;u<2;++u){
                if(i<depth && !(state[i]>>u&1)){
                    for(int j=0;j<5;++j)if(18%(ds[j]*(u+2))==0)
                        w[u][j]+=sub[u][c][k][j];
                }else proj[u]+=a[u];
            }
        }
        bool full=true;
        for(int j=0;j<5;++j)full &= v[j]>=ds[j]-1;
        if(full)return false;
        for(int u=0;u<2;++u){
            if(proj[u]<u+1)continue;
            full=true;
            for(int j=0;j<5;++j)if(18%(ds[j]*(u+2))==0)
                full &= w[u][j]>=ds[j]-1;
            if(full)return false;
        }
    }
    return true;
}
I stat[7][8]{},nodes=0,totstates=0;
map<pair<int,int>,I> left;
set<H> survivors[7];
void branch(int i){
    ++nodes;if(!feasible(i))return;
    if(i==R){++totstates;return;}
    for(int s=0;s<4;++s)if(opt[h[i]][s]){state[i]=s;branch(i+1);}
}
vector<H> stab;
void counts(int i,int rem){
    if(i<R){
        for(int c=max(1,rem-8*(R-i-1));c<=min(8,rem-(R-i-1));++c){
            h[i]=c;counts(i+1,rem-c);
        }return;
    }
    for(auto p:stab){
        int cmp=0;for(int j=0;j<R;++j)if((cmp=h[j]-h[p[j]]))break;
        if(cmp>0)return;
    }
    ++stat[R][0];
    sf[R]=0;for(int j=R-1;j>=0;--j)sf[j]=sf[j+1]+h[j];
    zeroes.clear();S=0;occ(0,18,0,{},1);
    if(S>0)return;
    ++stat[R][S==0?2:1];
    if(!feasible(0))return;
    ++stat[R][3];
    I before=totstates;branch(0);
    if(totstates==before)return;
    ++stat[R][4];left[{R,*max_element(h,h+R)}]++;
    if(stat[R][4]<=6){
        printf("Residual profile S=%lld, status patterns=%lld:",S,totstates-before);
        for(int i=0;i<R;++i)printf(" %d:%d",y[i],h[i]);puts("");
    }
}
int main(){
    tables();
    for(int n=0;n<=8;++n){C[n][0]=C[n][n]=1;for(int j=1;j<n;++j)C[n][j]=C[n-1][j]+C[n-1][j-1];}
    for(R=5;R<=6;++R){
        set<unsigned> seen;
        for(unsigned m=0;m<=ALL;++m){
            if(pc(m)!=R || seen.count(m))continue;
            int ix[18]{},rr=0;
            for(int t=0;t<18;++t)if(m>>t&1){ix[t]=rr;y[rr++]=t;}
            stab.clear();
            for(int a:units)for(int b=0;b<18;++b){
                unsigned z=0;H p{};
                for(int i=0;i<R;++i){int t=(a*y[i]+b)%18;z|=1u<<t;p[i]=ix[t];}
                seen.insert(z);if(z==m)stab.push_back(p);
            }
            counts(0,37);
        }
        printf("support=%d orbits=%lld S<0=%lld S=0=%lld unconditional Kneser survivors=%lld "
               "joint row-type survivors=%lld; cumulative valid type patterns=%lld nodes=%lld\n",
               R,stat[R][0],stat[R][1],stat[R][2],stat[R][3],stat[R][4],totstates,nodes);
        fflush(stdout);
    }
    for(auto z:left)printf("  support %d max %d: %lld\n",z.first.first,z.first.second,z.second);
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=Path(td)/"short"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
