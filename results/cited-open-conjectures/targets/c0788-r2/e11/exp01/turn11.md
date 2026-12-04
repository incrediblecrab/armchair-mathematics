```python
from pathlib import Path
import tempfile, subprocess

# Resolve the support-5/6 slice jointly, rather than treating each
# cancelling occupancy's required horizontal residue independently.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <vector>
using namespace std;
using I=long long;
using A=array<int,6>;
using V=array<int,5>;
using DP=array<array<I,18>,19>;
constexpr unsigned ALL=(1u<<18)-1;
const int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17};
int ker[18],R,y[6],c[6],typ[6],opts[9],suf[7];
I C[9][9],stats[7][9]{},patterns[7]{},calls[7]{};
V F[9][5][9],inside3[9][4][9];
vector<A> stab;
unsigned rot(unsigned m,int s){return ((m<<s)&ALL)|(m>>(18-s));}
int pc(unsigned m){return __builtin_popcount(m);}
void tables(){
    for(auto &a:F)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(auto &a:inside3)for(auto &b:a)for(auto &v:b)v.fill(19);
    for(unsigned m=1;m<=ALL;++m){
        int n=pc(m);if(n>8)continue;
        int first=__builtin_ctz(m),s=0;
        for(int x=0;x<18;++x)if(m>>x&1){
            if((x-first)%2)s|=1;
            if((x-first)%3)s|=2;
        }
        opts[n]|=1<<s;
        unsigned d[9]={1};int p=0;
        for(int x=0;x<18;++x)if(m>>x&1)
            for(int k=++p;k>0;--k)d[k]|=rot(d[k-1],x);
        for(int k=0;k<=n;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned z=d[k];z;z>>=ds[j])w|=z&((1u<<ds[j])-1);
            int b=pc(w)-1;
            F[n][s][k][j]=min(F[n][s][k][j],b);
            F[n][4][k][j]=min(F[n][4][k][j],b);
            if(!(s&2) && j<3){
                int z=0;
                for(int t=0;t<18;++t)if(d[k]>>t&1){
                    int q=(t+180-k*(first%3))%18;
                    assert(q%3==0);z|=1<<(q/3%ds[j]);
                }
                inside3[n][s][k][j]=min(inside3[n][s][k][j],pc(z)-1);
            }
        }
    }
    for(int n=0;n<=8;++n){
        C[n][0]=C[n][n]=1;for(int k=1;k<n;++k)C[n][k]=C[n-1][k-1]+C[n-1][k];
    }
    for(int z=0;z<18;++z)ker[z]=(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
}
struct Occ{A k;unsigned part,eq;};
vector<Occ> occ;
void makeocc(int i,int rem,int sum,Occ o){
    if(i==R){
        if(!rem && sum%18==0)occ.push_back(o);
        return;
    }
    for(int k=max(0,rem-suf[i+1]);k<=min(c[i],rem);++k){
        Occ n=o;n.k[i]=k;
        if(k==c[i])n.eq|=1u<<(6+i);
        else if(k){n.part|=1u<<i;if(k&1)n.eq|=1u<<i;}
        makeocc(i+1,rem-k,sum+k*y[i],n);
    }
}
struct GF2{
    unsigned piv[12]{};
    bool add(unsigned z){
        while(z&4095){
            int i=__builtin_ctz(z);
            if(!piv[i]){piv[i]=z;return true;}
            z^=piv[i];
        }
        return !z;
    }
};
// tern[linear form] is the bitset of F3 assignments on which it is nonzero.
using Bits=array<unsigned long long,12>;
Bits tern[729],whole;
int pw[]={1,3,9,27,81,243,729};
void ternary(){
    whole={};
    for(int a=0;a<pw[R];++a){
        whole[a/64]|=1ULL<<(a%64);
        for(int f=0;f<pw[R];++f){
            int v=0;
            for(int j=0;j<R;++j)v+=(a/pw[j]%3)*(f/pw[j]%3);
            if(v%3)tern[f][a/64]|=1ULL<<(a%64);
        }
    }
}
bool feasible(int depth,unsigned &mono){
    ++calls[R];
    unsigned mixed=0,m3=0;GF2 sys;Bits allowed=whole;
    for(int i=0;i<depth;++i){
        if(typ[i]&1)mixed|=1u<<i;else mono|=1u<<i;
        if(!(typ[i]&2))m3|=1u<<i;
    }
    if(mono&mixed)return false;
    auto fix=[&](int i){return sys.add((1u<<(6+i))^((c[i]&1)?1u<<i:0));};
    for(unsigned a=mono;a;a&=a-1)if(!fix(__builtin_ctz(a)))return false;
    unsigned old;
    do{
        old=mono;
        for(auto &o:occ){
            V b{},w{};int proj3=0;
            for(int i=0;i<R;++i){
                int k=o.k[i];
                if(!k || k==c[i])continue;
                int s=i<depth?typ[i]:4;
                auto &v=F[c[i]][s][k];
                for(int j=0;j<5;++j)b[j]+=v[j];
                if(m3>>i&1){
                    auto &v3=inside3[c[i]][s][k];
                    for(int j=0;j<3;++j)w[j]+=v3[j];
                }else proj3+=v[1];
            }
            // If all partial rows are parity-pure, projection mod 9
            // identifies the parity coset bijectively with C9.
            // Otherwise exclude indices 3,6,9,18 by Kneser. Any
            // surviving occupancy can then attain only odd sums.
            if(b[1]>=2 && b[3]>=8 &&
               (!(o.part&~mono) || (b[2]>=5 && b[4]>=17))){
                if(o.part&mixed)return false;
                for(unsigned a=o.part&~mono;a;a&=a-1)
                    if(!fix(__builtin_ctz(a)))return false;
                mono|=o.part;
                if(!sys.add(o.eq|4096))return false;
            }
            bool fibre=w[0]>=1 && w[1]>=2 && w[2]>=5;
            if(fibre && proj3>=2)return false;
            bool only3=b[0]>=1 && b[2]>=5 && b[3]>=8 && b[4]>=17;
            if(only3 && b[1]>=2)return false;
            if(depth==R && !(o.part&~m3) && (fibre || only3)){
                // One ternary variable per row: common residue for a
                // pure row, total residue for a mixed row used in full.
                int form=0;
                for(int i=0;i<R;++i)
                    form+=pw[i]*((m3>>i&1)?o.k[i]%3:int(o.k[i]==c[i]));
                bool any=false;
                for(int j=0;j<(pw[R]+63)/64;++j)
                    any|=(allowed[j]&=tern[form][j])!=0;
                if(!any)return false;
            }
        }
    }while(mono!=old);
    return true;
}
void branch(int i,unsigned mono){
    if(!feasible(i,mono))return;
    if(i==R){++patterns[R];return;}
    for(int s=0;s<4;++s)if((opts[c[i]]>>s&1) && (!(mono>>i&1) || !(s&1))){
        typ[i]=s;branch(i+1,mono);
    }
}
void visit(int i,int rem,const DP &pre){
    if(i<R-1){
        DP dp=pre;int hi=min(8,rem-(R-i-1)),lo=max(1,rem-8*(R-i-1));
        for(int a=1;a<=hi;++a){
            for(int k=min(18,37-rem+a);k>0;--k)for(int s=0;s<18;++s)
                dp[k][s]+=dp[k-1][(s+18-y[i])%18];
            if(a>=lo){c[i]=a;visit(i+1,rem-a,dp);}
        }
        return;
    }
    assert(rem>=1 && rem<=8);c[i]=rem;
    for(auto &p:stab){
        int cmp=0;for(int t=0;t<R;++t)if((cmp=c[t]-c[p[t]]))break;
        if(cmp>0)return;
    }
    ++stats[R][0];
    I S=0;
    for(int k=0;k<=rem;++k){
        I x=0;for(int s=0;s<18;++s)x+=pre[18-k][s]*ker[(s+k*y[i])%18];
        S+=x*C[rem][k];
    }
    if(S>0)return;
    ++stats[R][S==0?2:1];suf[R]=0;
    for(int j=R-1;j>=0;--j)suf[j]=suf[j+1]+c[j];
    occ.clear();makeocc(0,18,0,{});
    unsigned mono=0;
    for(int j=0;j<R;++j)if(c[j]==1)mono|=1u<<j;
    if(!feasible(0,mono))return;
    ++stats[R][3];
    I before=patterns[R];branch(0,mono);
    if(before<patterns[R]){
        if(++stats[R][4]<=6){
            printf("residual S=%lld patterns=%lld",S,patterns[R]-before);
            for(int j=0;j<R;++j)printf(" %d:%d",y[j],c[j]);puts("");
        }
    }
}
int main(){
    tables();DP d{};d[0][0]=1;
    for(R=5;R<=6;++R){
        ternary();vector<bool>seen(1<<18);
        for(unsigned m=0;m<=ALL;++m){
            if(seen[m] || pc(m)!=R)continue;
            int ix[18]{},n=0;
            for(int t=0;t<18;++t)if(m>>t&1){y[n]=t;ix[t]=n++;}
            stab.clear();
            for(int u:units)for(int b=0;b<18;++b){
                unsigned w=0;A p{};
                for(int i=0;i<R;++i){
                    int t=(u*y[i]+b)%18;w|=1u<<t;p[i]=ix[t];
                }
                seen[w]=true;if(w==m)stab.push_back(p);
            }
            visit(0,37,d);
        }
        printf("support %d: total=%lld negative=%lld equality=%lld "
               "after unconditional parity equations=%lld after joint row types and residues=%lld "
               "surviving type patterns=%lld feasibility calls=%lld\n",
               R,stats[R][0],stats[R][1],stats[R][2],stats[R][3],stats[R][4],patterns[R],calls[R]);
        assert(stats[R][0]==(R==5?2820:694040) && stats[R][1]==(R==5?279:29624));
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"joint"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
