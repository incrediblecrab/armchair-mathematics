```python
from collections import Counter, defaultdict
from functools import reduce
from math import gcd, isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# Classify all ties in both lambda<=1 replays up to rational-square
# scaling. Use sorted anchor indices in both cases, so the first anchor
# in the progression need not be the origin of the signed-root formula.
src = r'''
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using I=long long;
using Z=__int128_t;
using U=__uint128_t;
using Q=array<int,5>;
set<pair<Z,Z>> ties[2];
I solutions[2]{},windows[2]{},tiedWindows[2]{};
int maxima[2]{};
void ck(bool b){if(!b)abort();}
string decimal(Z x){
    if(x<0)return "-"+decimal(-x);
    string s;
    do{s.push_back('0'+int(x%10));x/=10;}while(x);
    reverse(s.begin(),s.end());return s;
}
unsigned long long root(U v){
    unsigned long long s=(unsigned long long)sqrtl((long double)v);
    while((U)s*s>v)--s;
    while((U)(s+1)*(s+1)<=v)++s;
    return s;
}
void replay(int mode,Z a,Z q,int last){
    ++solutions[mode];
    int lo=last-56, pref[115]{};
    for(int n=lo;n<=56;n++){
        Z v=a+n*q;bool hit=false;
        if(v>=0){auto r=root(v);hit=(U)r*r==(U)v;}
        pref[n-lo+1]=pref[n-lo]+hit;
    }
    for(int n=lo;n<=0;n++){
        int m=pref[n-lo+57]-pref[n-lo];
        ++windows[mode];maxima[mode]=max(maxima[mode],m);
        if(m>=12){++tiedWindows[mode];ties[mode].insert({a+n*q,q});}
    }
}
void disjoint(I n,I d,I h,I k,const Q &c){
    if(d<0){n=-n;d=-d;}n*=h*k;
    if(n<=0||n>d)return;
    I g=gcd(n,d),L=n/g,M=d/g;
    I X=L*(c[1]-c[0])-h*h*M;
    Z q=(Z)4*h*h*M*L;
    replay(1,(Z)X*X-c[0]*q,q,c[4]);
}
int main(){
    for(int b=1;b<56;b++)for(int c=b+1;c<=56;c++){
        int off[]={0,b,c};
        for(int i=0;i<3;i++)for(int j=i+1;j<3;j++){
            int u=3-i-j,P=off[j]-off[i],R=off[u]-off[i];
            for(I h=1;h<=7;h++)for(I k=-57;k<=57;k++){
                if(!k||k==h||gcd(h,k)!=1)continue;
                I n=h*k*(k-h),d=h*R-k*P;
                if(d<0){d=-d;n=-n;}
                if(n<=0||n>d)continue;
                I g=gcd(n,d),L=n/g,M=d/g,X=L*P-h*h*M;
                if(X<=0)continue;
                I q=4*h*h*M*L;
                replay(0,(Z)X*X-off[i]*q,q,c);
            }
        }
    }
    vector<Q> cc;
    for(int b=1;b<55;b++)for(int c=b+1;c<56;c++)for(int d=c+1;d<=56;d++){
        int off[]={0,b,c,d};
        for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
            int rem[2],n=0;
            for(int t=0;t<4;t++)if(t!=i&&t!=j)rem[n++]=off[t];
            cc.push_back({off[i],off[j],rem[0],rem[1],d});
        }
    }
    bool sq[256]{};
    for(int i=0;i<256;i++)sq[i*i%256]=true;
    for(I h=1;h<=112;h++)for(I k=h;k<=112;k++){
        if(gcd(h,k)!=1||(h>7&&k-h>14))continue;
        for(const auto &c:cc){
            if(h==k&&c[0])continue;
            I P=c[1]-c[0],R=c[3]-c[2];
            I A=k*k*P*P-h*h*R*R,B=2*h*k*(c[2]+c[3]-c[0]-c[1]),C=h*h-k*k;
            if(!A){if(B)disjoint(-C,B,h,k,c);else ck(C!=0);continue;}
            I delta=B*B-4*A*C;
            if(delta<0||!sq[delta&255])continue;
            I r=root(delta);
            if(r*r!=delta)continue;
            disjoint(-B+r,2*A,h,k,c);
            if(r)disjoint(-B-r,2*A,h,k,c);
        }
    }
    for(int m=0;m<2;m++){
        cout<<"SUMMARY "<<m<<" "<<solutions[m]<<" "<<windows[m]<<" "<<maxima[m]
            <<" "<<tiedWindows[m]<<" "<<ties[m].size()<<"\n";
        for(auto [a,q]:ties[m])cout<<m<<" "<<decimal(a)<<" "<<decimal(q)<<"\n";
    }
}
'''
with TemporaryDirectory() as td:
    p = Path(td)
    (p/"ties.cpp").write_text(src)
    subprocess.run(["c++","-O3","-std=c++17",str(p/"ties.cpp"),"-o",str(p/"ties")],check=True)
    lines = subprocess.check_output([str(p/"ties")],text=True,timeout=195).splitlines()

classes = [set(),set()]
examples = {}
for line in lines:
    if line.startswith("SUMMARY"):
        print("mode (0=overlap, 1=disjoint), anchors, windows, maximum, 12+ windows, distinct raw 12+ progressions:",
              *line.split()[1:])
        continue
    mode,a,q = map(int,line.split())
    hits = [(i,isqrt(a+i*q)) for i in range(57)
            if a+i*q>=0 and isqrt(a+i*q)**2==a+i*q]
    assert len(hits)>=12
    # The gcd of the roots scales by exactly the same rational factor
    # as the roots. Thus (a/d²,q/d²), recorded with common denominator,
    # is a complete invariant here, even if q/d² is not an integer.
    d = reduce(gcd,(x for i,x in hits))
    g = gcd(gcd(a,q),d*d)
    key = a//g,q//g,d*d//g
    classes[mode].add(key)
    pattern = tuple(i for i,x in hits)
    if key in examples:
        assert examples[key]==pattern
    examples[key]=pattern
print("distinct rational-square-scaling classes for overlap, disjoint, intersection, union:",
      len(classes[0]),len(classes[1]),len(classes[0]&classes[1]),len(examples))
groups = defaultdict(list)
for a,q,den in sorted(examples):
    groups[q,den].append(a)
print("canonical (step numerator, common denominator) -> initial numerators:")
for key,aa in sorted(groups.items()):
    print(key,aa)
print("exact maxima by number of hits in canonical union:",
      sorted(Counter(map(len,examples.values())).items()))
```
