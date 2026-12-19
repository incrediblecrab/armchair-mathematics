```python
from fractions import Fraction
from math import factorial
from pathlib import Path
import tempfile, subprocess

# The outstanding high-B arm for max row <= 4 is the primitive order-18
# arm: every unresolved order-9 template in turn 10 has a row pair >= 9.
# Bound the absolute primitive trace on an ENTIRE fixed height support.
# A rotation term vanishes if its antipodal height occurs. For each
# remaining term greedily place the extra copies at least-cost heights.
T = 17672631900
def lg(q):
    return (q.numerator // q.denominator).bit_length() - 1
scale = 128
cost = []
for t in range(9):
    x = Fraction(333*t, 106*18)
    ub = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(5))
    cost.append(lg((1/ub)**scale))
cost += [20000] + cost[1:][::-1]
# Upper bounds for 2^37 * 2^(-w/128), rounded upwards, without floats.
frac = []
for i in range(scale):
    lo, hi = 0, 1 << 37
    while lo < hi:
        m = (lo + hi)//2
        if m**scale << i >= 1 << (37*scale):
            hi = m
        else:
            lo = m+1
    frac.append(lo)

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
constexpr I T=17672631900LL;
constexpr int scale=128,cost[]={COSTS};
const I frac[]={FRAC};
const int units[]={1,5,7,11,13,17};
using H=array<int,18>;
struct Term {int w;H step;};
H h{},ys{};
int cap,s,nterms,extra,stabilizer;
Term terms[54];
int low[19][38][54];
I ways[19][38],stat[9]{},minQ=0,minS=0;
map<int,I> hist;
I upper(int w){
    int e=w/scale;
    if(e>=37)return 1;
    return (frac[w%scale]+((1LL<<e)-1))>>e;
}
bool prune(int i,int rem,const array<int,54>&w){
    // +/- character pairs and the degree-0/36 alias correction.
    I sum=0;
    for(int j=0;j<nterms;++j){
        sum+=upper(w[j]+low[i][rem][j]);
        if(144*(2*sum+18*228)>=18*T)return false;
    }
    return true;
}
void leaf(){
    ++stat[4];
    I d[19][18]{};d[0][0]=1;int n=0;
    for(int y=0;y<18;++y)for(int a=0;a<h[y];++a)
        for(int k=min(++n,18);k>0;--k){
            for(int z=y;z<18;++z)d[k][z]+=d[k-1][z-y];
            for(int z=0;z<y;++z)d[k][z]+=d[k-1][z+18-y];
        }
    I Q=0,Q9=0,S=0,B=T;const int r6[]={2,1,-1,-2,-1,1};
    for(int z=0;z<18;++z){
        I a=d[18][z];
        Q+=a*(z%2?-1:1)*(9*(z%9==0)-3*(z%3==0));
        Q9+=a*(9*(z%9==0)-3*(z%3==0));
        B+=a*(3*(z%2?-1:1)+4*(z%3?-1:2)+12*r6[z%6]);
        S+=a*(3*(z%2==0)-1)*(36*(z%9==0)-8*(z%3==0)-1);
    }
    assert(6*S==B+12*Q9+36*Q);
    if(144*Q>-T)return;
    ++stat[5];minQ=min(minQ,Q);
    if(2*B<=T || 48*Q9<=-T)return;
    ++stat[6];minS=min(minS,S);
    if(S<=0){++stat[7];++hist[s];}
}
void dfs(int i,int rem,array<int,54>&w){
    if(!rem || rem==(s-i)*(cap-1)){
        if(prune(i,rem,w))return;
        int a=rem?cap:1;
        for(int k=i;k<s;++k)h[ys[k]]=a;
        leaf();for(int k=i;k<s;++k)h[ys[k]]=1;
        return;
    }
    if(prune(i,rem,w))return;
    int a0=max(0,rem-(s-1-i)*(cap-1)),a1=min(cap-1,rem);
    for(int j=0;j<nterms;++j)w[j]+=a0*terms[j].step[i];
    for(int a=a0;a<=a1;++a){
        h[ys[i]]=1+a;dfs(i+1,rem-a,w);
        if(a<a1)for(int j=0;j<nterms;++j)w[j]+=terms[j].step[i];
    }
    for(int j=0;j<nterms;++j)w[j]-=a1*terms[j].step[i];h[ys[i]]=1;
}
void support(unsigned m,bool descend){
    ++stat[0];extra=37-s;I mult=108/stabilizer;
    stat[1]+=mult*ways[s][extra];
    // Choose heights breaking the most concentrated rotations first.
    int n=0;for(int y=0;y<18;++y)if(m>>y&1)ys[n++]=y;
    nterms=0;
    for(int u:{1,5,7})for(int b=0;b<18;++b){
        Term q{};bool zero=false;
        for(int i=0;i<s;++i){
            int a=(b+u*ys[i])%18;
            if(a==9){zero=true;break;}
            q.w+=cost[a];q.step[i]=cost[a];
        }
        if(!zero)terms[nterms++]=q;
    }
    array<int,54>w{};
    I root=0;
    for(int j=0;j<nterms;++j){
        auto &q=terms[j];w[j]=q.w;
        H v=q.step;sort(v.begin(),v.begin()+s);
        int k=extra,x=q.w;
        for(int i=0;k;++i){
            int a=min(cap-1,k);x+=v[i]*a;k-=a;
        }
        root+=upper(x);
    }
    if(144*(2*root+18*228)<18*T)return;
    ++stat[2];stat[3]+=mult*ways[s][extra];
    if(!descend)return;
    for(int j=0;j<nterms;++j){
        for(int i=s;i>=0;--i){
            H q=terms[j].step;
            sort(q.begin()+i,q.begin()+s);
            int x=0;
            for(int k=0;k<=min(extra,(s-i)*(cap-1));++k){
                low[i][k][j]=x;
                if(k<(s-i)*(cap-1))x+=q[i+k/(cap-1)];
            }
        }
    }
    h={};for(int i=0;i<s;++i)h[ys[i]]=1;
    dfs(0,extra,w);
}
int main(){
    for(cap=3;cap<=7;++cap){
        fill(stat,stat+9,0);hist.clear();minQ=minS=0;
        fill(&ways[0][0],&ways[0][0]+19*38,0);ways[0][0]=1;
        for(int i=1;i<=18;++i)for(int k=0;k<=37;++k)
            for(int a=0;a<cap && a<=k;++a)ways[i][k]+=ways[i-1][k-a];
        vector<bool> seen(1<<18);
        for(unsigned m=1;m<(1u<<18);++m){
            s=__builtin_popcount(m);
            if(seen[m] || s*cap<37)continue;
            stabilizer=0;
            for(int u:units)for(int b=0;b<18;++b){
                unsigned q=0;
                for(int y=0;y<18;++y)if(m>>y&1)q|=1u<<((u*y+b)%18);
                seen[q]=true;stabilizer+=q==m;
            }
            support(m,cap<=4);
        }
        printf("cap=%d support orbits=%lld labeled profiles=%lld after support bound: "
               "orbits=%lld labeled profiles=%lld\n",cap,stat[0],stat[1],stat[2],stat[3]);
        if(cap<=4){
            printf("  exact leaves (one support rep, all counts)=%lld Q18 cutoff=%lld "
                   "only-18 high-B=%lld S<=0=%lld min qualifying Q18=%lld "
                   "min(S,0) on only-18 arm=%lld\n",stat[4],stat[5],stat[6],stat[7],minQ,minS);
            for(auto p:hist)printf("  support %d: %lld\n",p.first,p.second);
        }
        fflush(stdout);
    }
}
'''.replace("COSTS", ",".join(map(str,cost))).replace("FRAC", ",".join(map(str,frac)))
with tempfile.TemporaryDirectory() as td:
    exe = Path(td)/"tracebound"
    subprocess.run(["c++","-std=c++17","-O3","-x","c++","-","-o",str(exe)],
                   input=src,text=True,check=True)
    subprocess.run([str(exe)],check=True)
```
