```python
import os, subprocess, tempfile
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
using H=array<int,18>;
using V=array<int,5>;
using DP=array<unsigned,19>;
const int ds[]={2,3,6,9,18},units[]={1,5,7,11,13,17};
constexpr unsigned ALL=(1u<<18)-1;
unsigned rot(unsigned m,int y){return ((m<<y)&ALL)|(m>>(18-y));}
V f[10][10],mix[10],ff[10][10][10];
int pc(unsigned m){return __builtin_popcount(m);}
void tables(){
    for(int c=0;c<=9;++c)for(int k=0;k<=c;++k){
        f[c][k].fill(19);for(int e=0;e<=c;++e)ff[c][e][k].fill(19);
    }
    for(auto &v:mix)v.fill(19);
    for(unsigned m=0;m<=ALL;++m){
        int c=pc(m);if(c>9)continue;
        int e=pc(m&(ALL/3));
        DP d{};d[0]=1;int old=0;
        for(int y=0;y<18;++y)if(m>>y&1)
            for(int k=++old;k>0;--k)d[k]|=rot(d[k-1],y);
        for(int k=0;k<=c;++k)for(int j=0;j<5;++j){
            unsigned w=0;
            for(unsigned z=d[k];z;z>>=ds[j])w|=z&((1u<<ds[j])-1);
            int b=pc(w)-1;
            f[c][k][j]=min(f[c][k][j],b);
            ff[c][e][k][j]=min(ff[c][e][k][j],b);
            if(c==9 && e && e<9)mix[k][j]=min(mix[k][j],b);
        }
    }
}
H h{};
int anchor,m;
vector<int> ys;
set<H> marked;
I leaves=0;
void scan(int i,int rem,const DP &pre){
    if(!rem){
        ++leaves;H best=h,q{};
        for(int a:units){
            for(int y=0;y<18;++y)q[a*y%18]=h[y];
            best=min(best,q);
        }
        marked.insert(best);return;
    }
    if((16-i)*m<rem)return;
    int y=ys[i],lo=max(0,rem-(15-i)*m),hi=min(m,rem);
    DP d=pre;
    for(int a=0;a<=hi;++a){
        h[y]=a;if(a>=lo)scan(i+1,rem-a,d);
        if(a==hi || ((d[12]|d[13])>>(18-y)&1))break;
        for(int k=min(14,29-rem+a);k>0;--k)d[k]|=rot(d[k-1],y);
    }
    h[y]=0;
}
I score(){
    I dp[19][18]{};dp[0][0]=1;
    for(int y=0;y<18;++y)for(int i=0;i<h[y];++i)
        for(int k=18;k>0;--k)for(int s=0;s<18;++s)
            dp[k][s]+=dp[k-1][(18+s-y)%18];
    I S=0;
    for(int s=0;s<18;++s)
        S+=dp[18][s]*(3*(s%2==0)-1)*(36*(s%9==0)-8*(s%3==0)-1);
    return S;
}
vector<int> R;
int ecount[18],suffix[19];
bool forced(int i,int left,int sum,V w){
    if(!left){
        if(sum%18)return false;
        for(int j=0;j<5;++j)if(w[j]<ds[j]-1)return false;
        return true;
    }
    if(i==(int)R.size() || suffix[i]<left)return false;
    int y=R[i],c=h[y],lo=max(0,left-suffix[i+1]),hi=min(c,left);
    // Prefer partial selections near the middle.
    int mid=(lo+hi)/2;
    for(int step=0;step<=2*(hi-lo);++step){
        int k=mid+((step&1)?(step+1)/2:-step/2);
        if(k<lo||k>hi)continue;
        const V &v=ecount[y]>=0?ff[c][ecount[y]][k]:(y==0?mix[k]:f[c][k]);
        V z=w;for(int j=0;j<5;++j)z[j]+=v[j];
        if(forced(i+1,left-k,sum+y*k,z))return true;
    }
    return false;
}
I nodes=0,surv=0;string first;
void refine(int i){
    ++nodes;if(forced(0,18,0,{}))return;
    if(i==(int)R.size()){
        ++surv;
        if(first.empty())for(int y:R)
            first+=" "+to_string(y)+":"+to_string(h[y])+"/"+to_string(ecount[y]);
        return;
    }
    int y=R[i];
    // For this bound only, interchanging even and odd in an individual
    // row preserves every restricted-sumset projection cardinality.
    for(int e=(y==0);e<=h[y]/2;++e){ecount[y]=e;refine(i+1);}
    ecount[y]=-1;
}
int main(){
    tables();
    assert(mix[4][4]==17 && mix[5][4]==17);
    for(int a:{1,2,3,6,9})for(m=2;m<=9;++m){
        h={};h[0]=9;h[a]=m;DP d{};d[0]=1;
        for(int k=1;k<=m;++k)d[k]=1u<<(k*a%18);
        ys.clear();for(int y=1;y<18;++y)if(y!=a)ys.push_back(y);
        stable_sort(ys.begin(),ys.end(),[a](int u,int v){
            auto cost=[a](int y){
                for(int t=1;t<=18;++t)if((t*a+y)%18==0)return t;
                return 19;
            };return cost(u)<cost(v);
        });
        scan(0,28-m,d);
    }
    I neg=0,eq=0,plain=0,after=0;
    for(auto H0:marked){
        h=H0;I S=score();if(S>0)continue;
        if(S<0)++neg;else ++eq;
        R.clear();for(int y=0;y<18;++y)if(h[y])R.push_back(y);
        stable_sort(R.begin(),R.end(),[](int a,int b){return h[a]>h[b];});
        assert(R[0]==0);suffix[R.size()]=0;
        for(int i=int(R.size())-1;i>=0;--i)suffix[i]=suffix[i+1]+h[R[i]];
        fill(ecount,ecount+18,-1);
        if(forced(0,18,0,{})){++plain;continue;}
        I before=surv;refine(0);after+=surv>before;
    }
    printf("Marked mixed size-9 row at 0: leaves=%lld unit-orbits=%zu "
           "S<0=%lld S=0=%lld forced before splitting=%lld "
           "split nodes=%lld surviving marked profiles=%lld surviving split patterns=%lld\n",
           leaves,marked.size(),neg,eq,plain,nodes,after,surv);
    if(!first.empty())printf("First remaining height:size/min(parity counts):%s\n",first.c_str());

    // Complementary case: size-9 row of one parity. Translate it to
    // the even horizontal residues at height 0. Pair the 28 outsiders
    // within their four (x mod 2,y mod 2) cells. A maximal such pairing
    // gives 12, 13 or 14 disjoint pairs. A zero sum of 5..8 pair labels
    // (sum of heights divided by 2 in C9) forces an 18-point zero sum.
    // Enumerate the exact terminal multisets allowed for EVERY pairing.
    for(int b:{12,13,14}){
        array<int,9> p{};
        map<pair<int,int>,I> hist;
        set<array<int,9>> bad;
        auto rec=[&](auto&&self,int j,int rem,array<unsigned,9>d)->void{
            if(!rem){
                ++hist[{(int)count_if(p.begin(),p.end(),[](int v){return v!=0;}),
                         *max_element(p.begin(),p.end())}];
                bad.insert(p);return;
            }
            if(j==9)return;
            for(int a=0;a<=rem;++a){
                p[j]=a;self(self,j+1,rem-a,d);
                for(int k=8;k>0;--k)
                    d[k]|=((d[k-1]<<j)&511u)|(d[k-1]>>(9-j));
                if((d[5]|d[6]|d[7]|d[8])&1)break;
            }
            p[j]=0;
        };
        array<unsigned,9>d{};d[0]=1;rec(rec,0,b,d);
        printf("Pair labels b=%d: %zu exceptional multisets, (support,max multiplicity):count",b,bad.size());
        for(auto q:hist)printf(" (%d,%d):%lld",q.first.first,q.first.second,q.second);
        puts("");
        array<int,9> pmin{ };
        for(int k=1;k<=5;++k){
            set<array<int,9>> sub;
            for(auto q:bad){
                auto down=[&](auto&&self,int j,int left)->void{
                    if(j==9){if(!left)sub.insert(pmin);return;}
                    for(int i=0;i<=min(left,q[j]);++i){pmin[j]=i;self(self,j+1,left-i);}
                };
                down(down,0,k);
            }
            printf("  extendible %d-pair submultisets: %zu\n",k,sub.size());
        }
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"marked")
    subprocess.run(["c++","-include","string","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
