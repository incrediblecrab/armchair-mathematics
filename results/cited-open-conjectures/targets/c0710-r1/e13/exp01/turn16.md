```python
from pathlib import Path
from tempfile import TemporaryDirectory
from math import isqrt, gcd
import subprocess

# Independently verify the disjoint-pair half needed by the sign certificate.
# For anchor pairs (i,j),(u,v), write hD', kD' for a difference or sum
# of their positive roots, with gcd(h,k)=1 and h<=k. Put z=lambda/(hk).
# Equality of the two reconstructed progression intercepts gives A*z²+B*z+C=0.
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <vector>
using namespace std;
using I=long long;
using Z=__int128_t;
using U=__uint128_t;
struct Config{int i,j,u,v,last;};
I hist[58]{},solutions,ratios,configs,linear,quadratic,maxM;
int best=0;
I example[11]{};
void check(bool v){if(!v)abort();}
unsigned long long root(U v){
    unsigned long long s=(unsigned long long)sqrtl((long double)v);
    while((U)s*s>v)--s;
    while((U)(s+1)*(s+1)<=v)++s;
    return s;
}
void solution(I n,I d,I h,I k,const Config &c,bool lin){
    // n/d is z. Retain the positive roots with 0<lambda<=1.
    if(d<0){n=-n;d=-d;}
    n*=h*k;
    if(n<=0||n>d)return;
    I g=gcd(n,d),L=n/g,M=d/g;
    maxM=max(maxM,M);
    int i=c.i,j=c.j,u=c.u,v=c.v;
    I X=L*(j-i)-h*h*M;
    Z step=(Z)4*h*h*M*L, a=(Z)X*X-i*step;
    I Y=L*(v-u)-k*k*M;
    check((Z)k*k*(a+u*step)==(Z)h*h*Y*Y);
    for(int t:{i,j,u,v}){
        Z val=a+t*step;check(val>=0);
        auto s=root(val);check((U)s*s==(U)val);
    }
    ++solutions;if(lin)++linear;else ++quadratic;
    int start=c.last-56,pref[115]{};
    for(int t=start;t<=56;t++){
        Z val=a+t*step;
        bool hit=false;
        if(val>=0){auto s=root(val);hit=(U)s*s==(U)val;}
        pref[t-start+1]=pref[t-start]+hit;
    }
    for(int t=start;t<=0;t++){
        int m=pref[t-start+57]-pref[t-start];
        check(m>=4);++hist[m];
        if(m>best){
            best=m;
            I data[]={h,k,i,j,u,v,L,M,t,X,0};
            copy(data,data+11,example);
        }
    }
}
int main(){
    vector<Config> cc;
    for(int b=1;b<55;b++)for(int c=b+1;c<56;c++)for(int d=c+1;d<=56;d++){
        int a[]={0,b,c,d};
        for(int p=0;p<4;p++)for(int q=p+1;q<4;q++){
            int other[2],n=0;
            for(int t=0;t<4;t++)if(t!=p&&t!=q)other[n++]=a[t];
            cc.push_back({a[p],a[q],other[0],other[1],d});
        }
    }
    check(cc.size()==166320);
    bool sq256[256]{};
    for(int i=0;i<256;i++)sq256[(i*i)%256]=true;
    // If root width w<1/2, only sums are possible; their integer
    // coefficients differ by <=2w<1, so h=k=1. Otherwise
    // 2*y_max/D' <= 56/w+w <= 112.5 on [1/2,sqrt(56)].
    // If both coefficients exceed 7 they must be sums, hence k-h<=14.
    for(I h=1;h<=112;h++)for(I k=h;k<=112;k++){
        if(gcd(h,k)!=1||(h>7&&k-h>14))continue;
        ratios++;
        for(auto c:cc){
            if(h==k&&c.i!=0)continue;
            ++configs;
            I P=c.j-c.i,R=c.v-c.u;
            I A=k*k*P*P-h*h*R*R;
            I B=2*h*k*(c.u+c.v-c.i-c.j),C=h*h-k*k;
            if(A==0){
                if(B)solution(-C,B,h,k,c,true);
                else check(C!=0);
                continue;
            }
            I disc=B*B-4*A*C;
            if(disc<0||!sq256[disc&255])continue;
            I s=(I)root(disc);
            if(s*s!=disc)continue;
            solution(-B+s,2*A,h,k,c,false);
            if(s)solution(-B-s,2*A,h,k,c,false);
        }
    }
    printf("coprime ratios %lld; oriented configurations %lld\n",ratios,configs);
    printf("anchor solutions %lld (linear %lld, quadratic %lld); max denominator %lld\n",
           solutions,linear,quadratic,maxM);
    I total=0;printf("windows with anchor multiplicity:");
    for(int i=0;i<=57;i++)if(hist[i]){printf(" %d:%lld",i,hist[i]);total+=hist[i];}
    printf("\ntotal %lld maximum %d\nEX",total,best);
    for(int t=0;t<9;t++)printf(" %lld",example[t]);printf("\n");
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"disjoint.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"disjoint.cpp"),"-o",str(p/"disjoint")],
                   check=True)
    out=subprocess.check_output([str(p/"disjoint")],text=True,timeout=185)
print(out,end="")
h,k,i,j,u,v,L,M,t=map(int,out.split("EX ")[1].split())
q=4*h*h*M*L
a=(L*(j-i)-h*h*M)**2+(t-i)*q
indices=[s for s in range(57) if a+s*q>=0 and isqrt(a+s*q)**2==a+s*q]
print("independent maximizer N=57, a, q, indices:",a,q,indices)
print("benchmark:",[s for s in range(57) if isqrt(1+24*s)**2==1+24*s])
```
