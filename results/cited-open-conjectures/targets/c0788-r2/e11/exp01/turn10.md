```python
from fractions import Fraction
from math import factorial
from pathlib import Path
import subprocess, tempfile

# Enumerate the order-9 arm of the high-B disjunction exactly. Keep the
# coarse profile until it is known to have Q9 <= -T/48; opposite lifts
# have the same Q9. The magnitude envelope is only a superset filter.
T = 17672631900
def lg(q):
    return (q.numerator // q.denominator).bit_length() - 1
cost = []
for t in range(9):
    x = Fraction(333*t, 106*18)
    ub = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(5))
    cost.append(lg((1/ub)**64))
cost += [10**6] + cost[1:][::-1]
budget = lg((Fraction(6*2**37, 1)/(Fraction(T,48)-228))**64)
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
constexpr I T=17672631900LL;
using C=array<int,9>;
using H=array<int,18>;
using DP=array<array<I,9>,19>;
const int cost[]={COSTS}, budget=BUDGET;
const int units[]={1,2,4,5,7,8};
C c{},order{};
I binom_[38][38],env[2]{},hit[2]{},minimum=0;
set<C> coarse;
map<int,I> hist;
int j0;
C canon(){
    C p{},best=c;
    for(int u:units)for(int b=0;b<9;++b){
        for(int t=0;t<9;++t)p[t]=c[(u*t+b)%9];
        best=min(best,p);
    }
    return best;
}
int tail[10][38];
void walk(int i,int rem,int w,const DP &pre){
    if(w+tail[i][rem]>budget)return;
    int y=order[i],v=cost[(2*y+j0)%18];
    if(i==8 || !rem){
        if(rem>16)return;
        c[y]=rem;
        ++env[j0];
        I q=0;
        for(int k=0;k<=min(rem,18);++k){
            int s=(9-rem*0-y*k%9)%9;
            q+=binom_[rem][k]*(6*pre[18-k][s]
                -3*(pre[18-k][(s+3)%9]+pre[18-k][(s+6)%9]));
        }
        if(48*q<=-T){++hit[j0];coarse.insert(canon());minimum=min(minimum,q);}
        c[y]=0;return;
    }
    DP d=pre;
    for(int k=0;k<=min(rem,16);++k){
        c[y]=k;
        if(w+k*v+tail[i+1][rem-k]<=budget)walk(i+1,rem-k,w+k*v,d);
        if(k==min(rem,16))break;
        for(int z=min(18,38-rem+k);z>0;--z)
            for(int s=0;s<9;++s)d[z][s]+=d[z-1][(s+9-y)%9];
    }
    c[y]=0;
}
I weight(const C&p){
    int stab=0;
    for(int u:units)for(int b=0;b<9;++b){
        bool eq=true;for(int y=0;y<9;++y)eq&=p[y]==p[(u*y+b)%9];
        stab+=eq;
    }
    return 54/stab;
}
// Universally eliminate many entire mod-9 templates before splitting.
// Select 2*k points from a pair of rows (t,t+9). If the selected
// height sum is 2*k*t mod18 and their horizontal sum is even, divide
// both coordinates by 2 and work in C9. For each local split try every
// even occupancy in both rows and use exact projection-size minima.
// Then minimize over all opposite-row splits of the coarse count.
// Different allocations need not be the same for different splits.
int evenF[9][5][2], pairF[17][10][2];
void tables(){
    for(auto &a:evenF)for(auto &b:a)b[0]=b[1]=19;
    constexpr unsigned ALL=(1u<<18)-1;
    for(unsigned m=0;m<=ALL;++m){
        int n=__builtin_popcount(m);if(n>8)continue;
        unsigned dp[9]={1};int p=0;
        for(int y=0;y<18;++y)if(m>>y&1)
            for(int k=++p;k>0;--k)
                dp[k]|=((dp[k-1]<<y)&ALL)|(dp[k-1]>>(18-y));
        for(int k=0;k<=n/2;++k){
            unsigned a=0,b=0;
            for(int s=0;s<9;++s)if(dp[2*k]>>(2*s)&1){a|=1<<(s%3);b|=1<<s;}
            evenF[n][k][0]=min(evenF[n][k][0],__builtin_popcount(a)-1);
            evenF[n][k][1]=min(evenF[n][k][1],__builtin_popcount(b)-1);
        }
    }
    for(int n=0;n<=16;++n)for(int k=0;k<=9;++k){
        // For each allocation take its guaranteed SIZE in C9 (not its
        // formal increment sum if it has a nontrivial stabilizer).
        int u=19,v=19;
        for(int a=max(0,n-8);a<=min(n,8);++a){
            int b=n-a,gu=-1,gv=-1;
            for(int l=0;l<=min(k,a/2);++l){
                int r=k-l;if(r>b/2)continue;
                auto &e=evenF[a][l],&f=evenF[b][r];
                if(e[0]<0 || f[0]<0)continue;
                int p=min(2,e[0]+f[0]);
                int q=min({8,e[1]+f[1],3*(p+1)-1});
                // Kneser: if a proper sum is periodic its size is
                // exactly three times the number of mod-3 residues.
                gu=max(gu,p);gv=max(gv,q);
            }
            u=min(u,gu);v=min(v,gv);
        }
        pairF[n][k][0]=u;pairF[n][k][1]=v;
    }
}
bool forced(const C &h,int i,int rem,int sum,int u,int v){
    if(!rem)return sum%9==0 && u>=2 && v>=8;
    if(i==9)return false;
    for(int k=min(rem,h[i]/2);k>=0;--k){
        auto &f=pairF[h[i]][k];
        if(f[0]>=0 && forced(h,i+1,rem-k,sum+i*k,u+f[0],v+f[1]))return true;
    }
    return false;
}
int main(){
    for(int n=0;n<=37;++n){
        binom_[n][0]=binom_[n][n]=1;
        for(int k=1;k<n;++k)binom_[n][k]=binom_[n-1][k-1]+binom_[n-1][k];
    }
    DP d{};d[0][0]=1;
    for(j0=0;j0<2;++j0){
        iota(order.begin(),order.end(),0);
        sort(order.begin(),order.end(),[](int a,int b){return cost[(2*a+j0)%18]>cost[(2*b+j0)%18];});
        for(int r=0;r<=37;++r)tail[9][r]=r?1000000:0;
        for(int i=8;i>=0;--i)for(int r=0;r<=37;++r){
            tail[i][r]=1000000;
            for(int n=0;n<=min(16,r);++n)tail[i][r]=min(tail[i][r],
                n*cost[(2*order[i]+j0)%18]+tail[i+1][r-n]);
        }
        walk(0,37,0,d);
        printf("center parity %d envelope=%lld Q9 cutoff hits=%lld\n",j0,env[j0],hit[j0]);
    }
    assert(env[0]==1968607 && env[1]==1592172);
    tables();
    I counts[2][3]{},raworbs=0;
    map<pair<int,int>,I> H;
    for(const C&p:coarse){
        I orb=weight(p),v=orb;
        for(int a:p)v*=1+min(8,a)-max(0,a-8);
        bool has=forced(p,0,9,0,0,0);
        ++counts[has][0];counts[has][1]+=orb;counts[has][2]+=v;
        if(!has)++H[{*max_element(p.begin(),p.end()),
                      int(count_if(p.begin(),p.end(),[](int a){return a>0;}))}];
    }
    printf("Q9<=-T/48 min Q9=%lld; (mod9 orbits, labeled mod9, labeled full lifts)\n",minimum);
    for(int i:{1,0})printf("%s: %lld %lld %lld\n",i?"forced":"unresolved",
                             counts[i][0],counts[i][1],counts[i][2]);
    for(auto p:H)printf("  unresolved (max=%d,support=%d): %lld\n",
                       p.first.first,p.first.second,p.second);
}
'''.replace("COSTS", ",".join(map(str,cost))).replace("BUDGET", str(budget))
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"nine"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
