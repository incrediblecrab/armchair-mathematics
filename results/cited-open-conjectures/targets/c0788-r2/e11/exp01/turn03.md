```python
import os, subprocess, tempfile
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <set>
#include <vector>
using namespace std;
using I=long long;
using H=array<int,18>;
constexpr unsigned ALL=(1u<<18)-1, EVEN=ALL/3;
const int ds[]={2,3,6,9,18}, units[]={1,5,7,11,13,17};
unsigned rot(unsigned m,int h){return ((m<<h)&ALL)|(m>>(18-h));}
int pc(unsigned m){return __builtin_popcount(m);}
int f[19][19][5],regular9[10];
using DP=array<unsigned,19>;
H h{};
set<H> uniqueH;
I leaves,nodes,negative,equalS,passed;
vector<H> examples;
int c,anchor,m,forbid,top;
vector<int> ys;

H canonical(){
    H best=h,q{};
    for(int u:units) for(int b=0;b<18;++b){
        for(int i=0;i<18;++i)q[(i*u+b)%18]=h[i];
        if(q<best)best=q;
    }
    return best;
}
I score(){
    I dp[19][18]{}; dp[0][0]=1;
    for(int y=0;y<18;++y)for(int j=0;j<h[y];++j)
        for(int k=18;k>0;--k)for(int s=0;s<18;++s)
            dp[k][s]+=dp[k-1][(s+18-y)%18];
    I S=0,T=0;
    for(int s=0;s<18;++s){
        S+=dp[18][s]*(3*(s%2==0)-1)*(36*(s%9==0)-8*(s%3==0)-1);
        T+=dp[18][s];
    }
    assert(T==17672631900LL);
    return S;
}
bool rowtest(const vector<int>&R,const vector<int>&suf,int i,int left,int sum,
             array<int,5> w){
    if(left==0){
        if(sum%18)return false;
        for(int j=0;j<5;++j)if(w[j]<ds[j]-1)return false;
        return true;
    }
    if(i==(int)R.size() || suf[i]<left)return false;
    int y=R[i],b=h[y],lo=max(0,left-suf[i+1]),hi=min(b,left);
    for(int k=lo;k<=hi;++k){
        auto v=w;
        for(int j=0;j<5;++j)v[j]+=f[b][k][j];
        if(rowtest(R,suf,i+1,left-k,sum+y*k,v))return true;
    }
    return false;
}
void leaf(){
    ++leaves;
    if(!uniqueH.insert(canonical()).second)return;
    I S=score();
    if(S>0)return;
    if(S==0)++equalS;else ++negative;
    vector<int>R;
    for(int j=0;j<18;++j)if(h[j])R.push_back(j);
    sort(R.begin(),R.end(),[](int a,int b){return h[a]>h[b];});
    vector<int>suf(R.size()+1);
    for(int i=int(R.size())-1;i>=0;--i)suf[i]=suf[i+1]+h[R[i]];
    if(!rowtest(R,suf,0,18,0,{})){
        ++passed;if(examples.size()<5)examples.push_back(canonical());
    }
}
// Once a forbidden outsider subsequence is present, all continuations
// are impossible. Test before updating the bitsets for the new height.
bool append(DP &d,int y,int old){
    unsigned target=1u<<((18-y)%18);
    for(int l=1;l<=min(top,old+1);++l)
        if((forbid>>l&1) && (d[l-1]&target))return false;
    for(int l=min(top,old+1);l>0;--l)d[l]|=rot(d[l-1],y);
    return true;
}
void search(int i,int rem,const DP &pre){
    ++nodes;
    if(rem==0){leaf();return;}
    if((16-i)*m<rem)return;
    int y=ys[i],lo=max(0,rem-(15-i)*m),hi=min(m,rem);
    DP d=pre;
    for(int a=0;a<=hi;++a){
        h[y]=a;
        if(a>=lo)search(i+1,rem-a,d);
        if(a<hi && !append(d,y,37-c-rem+a))break;
    }
    h[y]=0;
}
int main(){
    fill(&regular9[0],&regular9[0]+10,18);
    for(int a=0;a<=18;++a)for(int k=0;k<=a;++k)for(int j=0;j<5;++j)
        f[a][k][j]=18;
    map<int,map<int,int>> centers;
    for(unsigned mask=0;mask<=ALL;++mask){
        int a=pc(mask);
        DP d{};d[0]=1;
        int old=0;
        for(int y=0;y<18;++y)if(mask>>y&1){
            for(int k=++old;k>0;--k)d[k]|=rot(d[k-1],y);
        }
        bool mixed=(mask&EVEN)&&(mask&(ALL^EVEN));
        if(mixed && a>=7 && a<=10)++centers[a][pc(d[a/2])];
        for(int k=0;k<=a;++k){
            if(a==9 && mixed)regular9[k]=min(regular9[k],pc(d[k]));
            for(int j=0;j<5;++j){
                unsigned p=0;
                for(unsigned z=d[k];z;z>>=ds[j])p|=z&((1u<<ds[j])-1);
                f[a][k][j]=min(f[a][k][j],pc(p)-1);
            }
        }
    }
    for(auto &p:centers){
        printf("c=%d mixed-parity masks by |central restricted sumset|:",p.first);
        for(auto q:p.second)printf(" %d:%d",q.first,q.second);
        puts("");
    }
    for(c=18;c>=9;--c){
        uniqueH.clear();examples.clear();leaves=nodes=negative=equalS=passed=0;
        forbid=0;top=0;
        for(int k=1;k<c;++k)
            if(c==9?regular9[k]==18:f[c][k][4]==17){
                forbid|=1<<(18-k);top=max(top,18-k);
            }
        if(!forbid){printf("c=%d no universally full lengths in class\n",c);continue;}
        // Mark a largest row at 0 and a largest outsider row. A unit
        // sends the latter's height to its gcd with 18.
        for(int a:{1,2,3,6,9})for(m=(37-c+16)/17;m<=min(c,37-c);++m){
            anchor=a;h={};h[0]=c;h[a]=m;
            DP d{};d[0]=1;
            bool ok=true;
            for(int i=0;i<m && ok;++i)ok=append(d,a,i);
            if(!ok)continue;
            ys.clear();
            for(int y=1;y<18;++y)if(y!=a)ys.push_back(y);
            // Put heights opposite to the anchor early to expose zero sums.
            stable_sort(ys.begin(),ys.end(),[a](int u,int v){
                auto cost=[a](int y){
                    for(int t=1;t<=18;++t)if((t*a+y)%18==0)return t;
                    return 19;
                };
                return cost(u)<cost(v);
            });
            search(0,37-c-m,d);
        }
        printf("max=%d%s forbidden-length-mask=%x nodes=%lld leaves=%lld "
               "affine-orbits=%zu S<0=%lld S=0=%lld after Kneser=%lld\n",
               c,c==9?" (marked row mixed parity)":"",forbid,nodes,leaves,
               uniqueH.size(),negative,equalS,passed);
        for(auto q:examples){printf("  remaining:");for(int v:q)printf(" %d",v);puts("");}
        fflush(stdout);
    }
}
'''
with tempfile.TemporaryDirectory() as td:
    exe=os.path.join(td,"dense")
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",exe],
                   input=src,text=True,check=True)
    subprocess.run([exe],check=True)
```
