```python
from math import comb, gcd
from collections import Counter
import os, shutil, tempfile, subprocess

# Screen the part of 6*S determined before lifting heights from C6.
# Q_d is the sum of the cardinality-18 Fourier coefficients at exact
# order d. Thus 6*S = B + 12*Q9 + 36*Q18, B=T+3*Q2+4*Q3+12*Q6.
# Count labeled full height profiles too: a C6 row has three lifts,
# each of capacity 18. No orbit-size approximation is needed.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <map>
#include <utility>
using namespace std;
using I=long long;
constexpr I T=17672631900LL;
using H=array<int,6>;
H h{};
I lift[38],binom_[38][38],nprof[4]{},nlift[4]{},norb[4]{};
I most=6*T, tot=0;
H witness{};
map<pair<int,int>,I> bad;
using Tab=array<array<I,6>,19>;
void visit(int pos,int rem,const Tab &pre) {
    if(pos<5) {
        Tab dp=pre;
        for(int c=0;c<=rem;++c) {
            h[pos]=c; visit(pos+1,rem-c,dp);
            if(c==rem) break;
            for(int k=min(18,38-rem+c);k>0;--k)
                for(int s=0;s<6;++s)
                    dp[k][s]+=dp[k-1][(s+6-pos)%6];
        }
        return;
    }
    h[5]=rem;
    for(int u:{1,5}) for(int b=0;b<6;++b) {
        H j{};
        for(int i=0;i<6;++i) j[(u*i+b)%6]=h[i];
        if(j<h) return;
    }
    int stab=0;
    for(int u:{1,5}) for(int b=0;b<6;++b) {
        bool ok=true;
        for(int i=0;i<6;++i) ok &= h[(u*i+b)%6]==h[i];
        stab+=ok;
    }
    I q2=0,q3=0,q6=0,sum=0;
    const int r6[]={2,1,-1,-2,-1,1};
    for(int k=0;k<=min(rem,18);++k) for(int s=0;s<6;++s) {
        int z=(s+5*k)%6;
        I w=pre[18-k][s]*binom_[rem][k];
        sum+=w; q2+=w*(z%2?-1:1); q3+=w*(z%3?-1:2); q6+=w*r6[z];
    }
    assert(sum==T && q2>=-T/37);
    I B=T+3*q2+4*q3+12*q6;
    int cat=B<=0?0:4*B<=T?1:2*B<=T?2:3;
    I orb=12/stab, lifts=orb;
    for(int c:h) lifts*=lift[c];
    ++norb[cat]; nprof[cat]+=orb; nlift[cat]+=lifts; tot+=lifts;
    if(B<most){most=B; witness=h;}
    if(B<=0) {
        auto a=h; sort(a.rbegin(),a.rend());
        bad[{a[0],37-a[0]-a[1]}]+=orb;
    }
}
int main(){
    for(int n=0;n<38;++n){
        binom_[n][0]=binom_[n][n]=1;
        for(int k=1;k<n;++k) binom_[n][k]=binom_[n-1][k-1]+binom_[n-1][k];
        for(int a=0;a<=18;++a)for(int b=0;b<=18;++b)
            if(n-a-b>=0 && n-a-b<=18) ++lift[n];
    }
    assert(binom_[37][18]==T);
    Tab dp{}; dp[0][0]=1; visit(0,37,dp);
    const char* names[]={"B<=0","0<B<=T/4","T/4<B<=T/2","T/2<B"};
    for(int j=0;j<4;++j)
        printf("%s: mod6 orbits=%lld, labeled=%lld, labeled mod18 lifts=%lld\n",
               names[j],norb[j],nprof[j],nlift[j]);
    printf("all full labeled height profiles=%lld; min B=%lld at",tot,most);
    for(int v:witness)printf(" %d",v);
    puts("");
    map<int,I> outside;
    for(auto const& p:bad) outside[p.first.second]+=p.second;
    printf("B<=0 labeled profiles by population outside two largest mod6 fibers:");
    for(auto p:outside)printf(" %d:%lld",p.first,p.second);
    puts("");
}
'''
print("Compiler:", shutil.which("c++") or shutil.which("g++"))
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "screen")
    subprocess.run([shutil.which("c++") or "g++", "-std=c++17", "-O3",
                    "-x", "c++", "-", "-o", exe], input=src, text=True, check=True)
    subprocess.run([exe], check=True)

# For the complementary large-B region, there must be a substantial
# negative order-9 or primitive order-18 term. Verify the short exact
# Fourier filter used to enumerate such profiles subsequently:
# summing over 18 rotations aliases ONLY degrees 0,18,36.
# Use integer cyclic group rings, not complex floating point.
import random
rng=random.Random(18)
for d in (9,18):
    mu={1:1,2:-1,3:-1,6:1,9:0,18:0}
    R=lambda h:sum(v*mu[d//v] for v in range(1,d+1) if d%v==0 and h%v==0)
    for rep in range(10):
        H=[rng.randrange(d) for _ in range(37)]
        E=[[0]*d for _ in range(19)]
        E[0][0]=1
        for i,y in enumerate(H):
            for k in range(min(18,i+1),0,-1):
                E[k]=[a+E[k-1][(s-y)%d] for s,a in enumerate(E[k])]
        Q=sum(R(s)*v for s,v in enumerate(E[18]))
        # In C18 evaluate the trace after filtering the degrees by
        # rotation. Primitive a mod d is handled by R18 and its
        # multiplicity phi(18)/phi(d) (here the ratio is one).
        v=d and 18//d
        tr=0
        for j in range(18):
            p=[1]+[0]*17
            for y in H:
                p=[a+p[(s-j-v*y)%18] for s,a in enumerate(p)]
            def R18(s):
                return sum(t*mu[18//t] for t in (1,2,3,6,9,18) if s%t==0)
            tr+=sum(R18(s)*a for s,a in enumerate(p))
        alias=R(0)+sum(R(sum(H)-y) for y in H)
        assert tr==18*(Q+alias)
print("Exact order-9 and order-18 short Fourier filters checked on 20 profiles.")
```
