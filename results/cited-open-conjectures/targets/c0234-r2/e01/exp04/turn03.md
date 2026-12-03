```python
import shutil, subprocess, tempfile
from pathlib import Path

# Exhaustive n=23 count. Anchor the cycle by the lexicographically least
# normalized reading, over both directions, so a length-five prefix can
# discard halves before the join. Restore each dihedral orbit's exact size.
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using P=array<uint8_t,8>;
const int inv[5]={0,1,3,2,4};
int mod(int x){int a=x%5;return a<0?a+5:a;}
uint8_t dp[625][625];
int pat[1024],backpat[1024];
struct Half{P p[4];uint16_t ev[4];uint8_t first,last,small;};
struct Rec{uint16_t ev[4];int id;};
P path(const int *e,int l,int r){
    P a{},b{};a[0]=b[0]=1;
    for(int i=l;i<r;++i){
        P c=b;for(int j=1;j<=(i-l+2)/2;++j)c[j]=(b[j]+e[i]*a[j-1])%5;
        a=b;b=c;
    }
    return b;
}
Half half(int id,int len,bool right){
    int e[16];for(int i=0;i<len;++i)e[i]=1+((id>>(2*i))&3);
    Half h{};h.first=e[0];h.last=e[len-1];h.small=255;
    for(int i=0;i+5<=len;++i){
        int w=(id>>(2*i))&1023;
        h.small=min<int>(h.small,min(pat[w],backpat[w]));
    }
    h.p[0]=path(e,0,len);
    h.p[1]=right?path(e,2,len):path(e,0,len-2);
    h.p[2]=right?path(e,0,len-2):path(e,2,len);
    h.p[3]=path(e,2,len-2);
    int s1=right?h.first:h.last,s2=right?h.last:h.first;
    int factor[4]={1,s1,s2,s1*s2};
    for(int i=1;i<4;++i)for(auto &a:h.p[i])a=(a*factor[i])%5;
    for(int x=1;x<=4;++x){
        int code=0;
        for(int i=3;i>=0;--i){
            int v=0;for(int j=(len+1)/2;j>=0;--j)v=(v*x+h.p[i][j])%5;
            if(!right && (i==1 || i==2))v=mod(-v*x*x);
            if(!right && i==3)v=v*x*x*x*x%5;
            code=code*5+v;
        }
        h.ev[x-1]=code;
    }
    return h;
}
int key(int bf,int u,int v,int z){return (((bf-1)*5+u)*5+v)*5+z;}
int conv(const P&a,const P&b,int k){
    int r=0;for(int i=max(0,k-7);i<=min(7,k);++i)r+=a[i]*b[k-i];
    return r;
}
// Return zero for noncanonical readings. Otherwise return the number of
// distinct normalized words in the dihedral orbit (n or 2n).
int multiplicity(const vector<int>&c){
    int n=c.size(),ties=0;
    for(int i=0;i<n;++i)for(int d:{-1,1}){
        int cmp=0;
        for(int j=0;j<n && !cmp;++j){
            int a=c[(i+d*j+n)%n]*inv[c[i]]%5;
            cmp=a-c[j];
        }
        if(cmp<0)return 0;
        ties+=cmp==0;
    }
    assert(ties==1 || ties==2);return 2*n/ties;
}
void run(int n){
    int m=(n-1)/2,t=m,s=n-m,nb=1<<(2*(t-1));
    vector<Half>B(nb);array<vector<int>,256>bymin;
    for(int i=0;i<nb;++i){
        B[i]=half(i,t,true);assert(B[i].last==1);
        bymin[B[i].small].push_back(i);
    }
    long long normalized=0,asym=0,sym=0,pass3=0;
    vector<int>witness;
    for(int af=1;af<=4;++af)for(int al=1;al<=4;++al){
        array<vector<Rec>,500> bucket;
        vector<array<int,257>> cnt(500);
        for(int p=255;p>=0;--p)for(int id:bymin[p]){
            auto &b=B[id];
            int z=mod(b.p[0][3]-al*b.p[1][1]-af*b.p[2][1]);
            int k=key(b.first,b.p[0][1],b.p[0][2],z);
            ++cnt[k][p];bucket[k].push_back({{b.ev[0],b.ev[1],b.ev[2],b.ev[3]},id});
        }
        for(auto &a:cnt)for(int p=255;p>=0;--p)a[p]+=a[p+1];
        for(int id=(af-1)+((al-1)<<(2*(s-1)));id<(al<<(2*(s-1)));id+=4){
            // The chosen reading is (1,A...,B without its final 1).
            int p=pat[(id&255)<<2];bool skip=false;
            for(int i=0;i+5<=s && !skip;++i){
                int code=(id>>(2*i))&1023;
                skip=min(pat[code],backpat[code])<p;
            }
            if(skip)continue;
            Half a=half(id,s,false);int u=mod(-a.p[0][1]);
            auto d0=dp[a.ev[0]],d1=dp[a.ev[1]],d2=dp[a.ev[2]],d3=dp[a.ev[3]];
            for(int bf=1;bf<=4;++bf){
                int v=mod(-a.p[0][2]-a.p[0][1]*u+al*bf+af);
                int z=mod(-a.p[0][3]-a.p[0][2]*u-a.p[0][1]*v+
                          a.p[1][1]*bf+a.p[2][1]);
                int k=key(bf,u,v,z),end=cnt[k][p];
                auto list=bucket[k].data();pass3+=end;
                for(int j=0;j<end;++j){
                    const auto&r=list[j];
                    if(d0[r.ev[0]]!=1 || d1[r.ev[1]]!=1 ||
                       d2[r.ev[2]]!=1 || d3[r.ev[3]]!=1)continue;
                    const auto &b=B[r.id];bool ok=true;
                    for(int i=4;i<=m && ok;++i)
                        ok=!mod(conv(a.p[0],b.p[0],i)-conv(a.p[1],b.p[1],i-2)
                          -conv(a.p[2],b.p[2],i-2)+conv(a.p[3],b.p[3],i-4));
                    if(!ok)continue;
                    vector<int>c={1};
                    for(int h=0;h<s;++h)c.push_back(1+((id>>(2*h))&3));
                    for(int h=0;h<t-1;++h)c.push_back(1+((r.id>>(2*h))&3));
                    int mult=multiplicity(c);
                    if(!mult)continue;
                    normalized+=mult;
                    if(mult==n)++sym;else ++asym;
                    if(witness.empty())witness=c;
                }
            }
        }
    }
    long long N=4*normalized,base=1;
    for(int i=0;i<m;++i)base*=5;
    printf("n=%d symmetric_orbits=%lld asymmetric_orbits=%lld normalized=%lld N=%lld E=%lld screened_pairs=%lld c=",
           n,sym,asym,normalized,N,N*base-(1LL<<(2*n)),pass3);
    for(int a:witness)printf("%d",a);puts("");fflush(stdout);
    if(n==13)assert(normalized==910);
    if(n==19)assert(normalized==27360);
}
int main(){
    for(int w=0;w<1024;++w){
        int e[5];for(int i=0;i<5;++i)e[i]=1+((w>>(2*i))&3);
        for(int j=1;j<5;++j){
            pat[w]=4*pat[w]+(e[j]*inv[e[0]]%5)-1;
            backpat[w]=4*backpat[w]+(e[4-j]*inv[e[4]]%5)-1;
        }
    }
    for(int a=0;a<625;++a)for(int b=0;b<625;++b){
        int x=a,y=b,v=0;for(int i=0;i<4;++i){v+=(x%5)*(y%5);x/=5;y/=5;}
        dp[a][b]=v%5;
    }
    for(int n:{13,19,23})run(n);
}
"""
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p/"count.cpp").write_text(src)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    subprocess.run([cc,"-std=c++17","-O3",str(p/"count.cpp"),"-o",str(p/"count")],check=True)
    subprocess.run([str(p/"count")],check=True,timeout=282)
```
