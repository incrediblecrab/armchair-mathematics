```python
import os, subprocess, tempfile
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using I=long long;
constexpr I T=17672631900LL;
constexpr unsigned ALL=(1u<<18)-1;
unsigned rot(unsigned m,int i){return ((m<<i)&ALL)|(m>>(18-i));}
const int qs[]={2,6}, pow10[]={1,10,100,1000,10000,100000};
int f[2][10][10][2],h[6],rows[6],dec[1000000][6];
unsigned char good[6][1000000];
struct Occ { array<int,6> k; int q; };
vector<Occ> occ[6];
void mk(int delta,int j,int left,int sum,Occ o){
    if(j==6){
        if(!left && sum%18==0)occ[delta].push_back(o);
        return;
    }
    for(int k=0;k<=min(left,9);k+=qs[o.q]){
        o.k[j]=k;mk(delta,j+1,left-k,sum+k*rows[j],o);
    }
}
using H=array<int,6>;
H base{};
I raw[38],binom_[38][38],cap[38];
vector<array<int,3>> lifts[38];
I totals[4][4]{};
map<int,I> unresolved[4];
I bz[4]{};
using Tab=array<array<I,6>,19>;
void visit(int pos,int rem,const Tab &pre) {
    if(pos<5) {
        Tab dp=pre;
        for(int c=0;c<=rem;++c) {
            base[pos]=c; visit(pos+1,rem-c,dp);
            if(c==rem)break;
            for(int k=min(18,38-rem+c);k>0;--k)
                for(int s=0;s<6;++s)dp[k][s]+=dp[k-1][(s+6-pos)%6];
        }
        return;
    }
    base[5]=rem;
    int stab=0;
    for(int u:{1,5})for(int b=0;b<6;++b){
        H z{};
        for(int i=0;i<6;++i)z[(u*i+b)%6]=base[i];
        if(z<base)return;
        stab+=(z==base);
    }
    const int r6[]={2,1,-1,-2,-1,1};
    I B=T;
    for(int k=0;k<=min(rem,18);++k)for(int s=0;s<6;++s){
        int z=(s+5*k)%6;
        B+=pre[18-k][s]*binom_[rem][k]*
            (3*(z%2?-1:1)+4*(z%3?-1:2)+12*r6[z]);
    }
    int cat=B<=0?0:4*B<=T?1:2*B<=T?2:3;
    I orb=12/stab,w=orb,v=orb;
    for(int c:base){w*=raw[c];v*=cap[c];}
    totals[cat][0]+=w;totals[cat][1]+=v;
    if(!v || cat==3)return;
    ++bz[cat];
    int seq[]={0,1,2,3,4,5};
    stable_sort(seq,seq+6,[](int a,int b){return base[a]>base[b];});
    int a=seq[0],b=seq[1],delta=(b+6-a)%6;
    assert(delta);
    I ext=orb;
    for(int i=2;i<6;++i)ext*=cap[base[seq[i]]];
    for(auto X:lifts[base[a]])for(auto Y:lifts[base[b]]){
        // Translate by -a, so the second triple cycles if b<a.
        int ix=0;
        for(int j=0;j<3;++j)ix+=pow10[j]*X[j]+pow10[3+j]*Y[(j+(b<a))%3];
        int m=good[delta][ix];
        if(!(m&1))totals[cat][2]+=ext;
        if(!m){
            totals[cat][3]+=ext;
            unresolved[cat][37-base[a]-base[b]]+=ext;
        }
    }
}
int main(){
    for(int t=0;t<2;++t)for(int c=0;c<=9;++c)for(int k=0;k<=c;++k)
        f[t][c][k][0]=f[t][c][k][1]=19;
    for(unsigned m=0;m<=ALL;++m){
        int c=__builtin_popcount(m);
        if(c>9)continue;
        unsigned dp[10]={1};int i=0;
        for(int y=0;y<18;++y)if(m>>y&1)
            for(int k=++i;k>0;--k)dp[k]|=rot(dp[k-1],y);
        for(int t=0;t<2;++t){
            int q=qs[t];
            for(int k=0;k<=c;k+=q){
                unsigned A=0,P=0;
                for(int j=0;j<18/q;++j)if(dp[k]>>(j*q)&1){
                    A|=1u<<j;P|=1u<<(j%3);
                }
                f[t][c][k][0]=min(f[t][c][k][0],__builtin_popcount(P)-1);
                f[t][c][k][1]=min(f[t][c][k][1],__builtin_popcount(A)-1);
            }
        }
    }
    for(int t=0;t<2;++t){
        printf("Guaranteed projection increments (C3,C%d) for sums divisible by %d:\n",
               18/qs[t],qs[t]);
        for(int c=2;c<=9;++c){
            printf("c=%d:",c);
            for(int k=qs[t];k<=c;k+=qs[t])
                printf(" k%d=(%d,%d)",k,f[t][c][k][0],f[t][c][k][1]);
            puts("");
        }
    }
    for(int x=0;x<1000000;++x)for(int j=0;j<6;++j)dec[x][j]=x/pow10[j]%10;
    for(int delta=1;delta<=5;++delta){
        for(int j=0;j<3;++j){rows[j]=6*j;rows[j+3]=delta+6*j;}
        for(int t=0;t<2;++t){Occ o{};o.q=t;mk(delta,0,18,0,o);}
        for(int x=0;x<1000000;++x){
            int sum=0,m=0;
            for(int j=0;j<6;++j)if((h[j]=dec[x][j])){
                sum+=h[j];m|=good[delta][x-pow10[j]];
            }
            if(sum>=18 && m!=3)for(const auto &o:occ[delta]){
                int t=o.q;
                if(m>>t&1)continue;
                int a=0,b=0;
                for(int j=0;j<6;++j){
                    int k=o.k[j];
                    if(k>h[j] || f[t][h[j]][k][0]<0){a=-100;break;}
                    a+=f[t][h[j]][k][0];b+=f[t][h[j]][k][1];
                }
                // Kneser in C9 or C3: rule out every proper stabilizer.
                if(a>=2 && b>=18/qs[t]-1)m|=1<<t;
                if(m==3)break;
            }
            good[delta][x]=m;
        }
    }
    for(int n=0;n<38;++n){
        binom_[n][0]=binom_[n][n]=1;
        for(int k=1;k<n;++k)binom_[n][k]=binom_[n-1][k-1]+binom_[n-1][k];
        for(int a=0;a<=18;++a)for(int b=0;b<=18;++b){
            int c=n-a-b;
            if(0<=c && c<=18){
                ++raw[n];
                if(max({a,b,c})<=9){++cap[n];lifts[n].push_back({a,b,c});}
            }
        }
    }
    Tab dp{};dp[0][0]=1;visit(0,37,dp);
    for(int cat=0;cat<4;++cat){
        printf("B region %d labeled full profiles: raw=%lld max<=9=%lld",
               cat,totals[cat][0],totals[cat][1]);
        if(cat<3){
            printf(" after two-fiber even occupancy=%lld after sixfold too=%lld base orbits=%lld",
                   totals[cat][2],totals[cat][3],bz[cat]);
            printf("\n remaining by # outside two fibers:");
            for(auto p:unresolved[cat])printf(" %d:%lld",p.first,p.second);
        }
        puts("");
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"quotient")
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
