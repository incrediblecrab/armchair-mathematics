```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Independently census all weight-12 profiles, without taking the previously
# reported two-orbit census as an input. Classify unweighted caps first, then
# try every marking of doubled tokens on each representative.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
using namespace std;
using U=__uint128_t;
using H=uint64_t;
const int pw[]={1,3,9,27,81};
const U ALL=(U(1)<<81)-1;
int add3[81][81],neg3[81],lam[40][81];
U dg[4][3],plane[40][3];
U b(int x){return U(1)<<x;}
int low(U u){return uint64_t(u)?__builtin_ctzll(uint64_t(u)):64+__builtin_ctzll(uint64_t(u>>64));}
int pop(U u){return __builtin_popcountll(uint64_t(u))+__builtin_popcountll(uint64_t(u>>64));}
H mix(H a){
    a+=0x9e3779b97f4a7c15ULL; a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;
    a=(a^(a>>27))*0x94d049bb133111ebULL; return a^(a>>31);
}
U shift3(U a,int x){
    for(int j=0,s=1;x;j++,s*=3,x/=3){
        if(x%3==1)a=((a&(dg[j][0]|dg[j][1]))<<s)|((a&dg[j][2])>>(2*s));
        if(x%3==2)a=((a&(dg[j][1]|dg[j][2]))>>s)|((a&dg[j][0])<<(2*s));
    }
    return a;
}
struct Cap {
    U m;
    int d,n;
    vector<int> p;
    array<H,81> sig{};
    H key=0;
    Cap(U m,int d):m(m),d(d),n(pop(m)){
        for(U z=m;z;z&=z-1)p.push_back(low(z));
        for(int t=0;t<40;t++){
            H salt[3];
            for(int j=0;j<3;j++)salt[j]=mix(pop(m&plane[t][j]));
            for(int x:p)sig[x]+=salt[lam[t][x]];
        }
        for(int x:p)key+=mix(sig[x]);
    }
};
// Fingerprints only reject. Acceptance always exhibits an invertible affine
// map of the full sets, respecting the marking if one was supplied.
struct Match {
    const Cap &s,&t;
    U ds,dt,choices[5]{};
    int img[81]{};
    bool rec(int k,U span){
        if(k>s.d)return true;
        for(U opts=choices[k]&~span;opts;opts&=opts-1){
            int y=low(opts);
            if(!k){img[0]=y;if(rec(1,b(y)))return true;continue;}
            int base=pw[k-1],v=add3[y][neg3[img[0]]];
            U ns=span;
            for(int i=0;i<base;i++){
                img[i+base]=add3[img[i]][v];
                img[i+2*base]=add3[img[i+base]][v];
                ns|=b(img[i+base])|b(img[i+2*base]);
            }
            bool ok=true;
            for(int x:s.p)if(x>=base && x<3*base){
                int z=img[x];
                if(!(t.m&b(z)) || s.sig[x]!=t.sig[z] ||
                   bool(ds&b(x))!=bool(dt&b(z))){ok=false;break;}
            }
            if(ok && rec(k+1,ns))return true;
        }
        return false;
    }
    bool run(){
        if(s.n!=t.n || s.d!=t.d || s.key!=t.key || pop(ds)!=pop(dt))return false;
        for(int k=0;k<=s.d;k++){
            int x=k?pw[k-1]:0;
            if(!(s.m&b(x)))abort();
            for(int z:t.p)if(s.sig[x]==t.sig[z] && bool(ds&b(x))==bool(dt&b(z)))
                choices[k]|=b(z);
            if(!choices[k])return false;
        }
        return rec(0,0);
    }
};
using Layers=array<U,13>;
bool four(const Layers &s){
    if((s[12]|s[3])&1)return false;
    U a=ALL&~(s[10]|s[1]), h4=ALL&~s[8], h6=ALL&~s[6], h8=ALL&~s[4];
    if(!a || !h4 || !h6 || !h8)return false;
    while(a){
        int i=low(a); U bs=a&shift3(h4,neg3[i]); a&=a-1;
        while(bs){
            int j=low(bs),ij=add3[i][j];
            U cs=bs&shift3(h4,neg3[j])&shift3(h6,neg3[ij]);bs&=bs-1;
            while(cs){
                int k=low(cs);
                if(cs&shift3(h4,neg3[k])&shift3(h6,neg3[add3[i][k]])
                     &shift3(h6,neg3[add3[j][k]])&shift3(h8,neg3[add3[ij][k]]))
                    return true;
                cs&=cs-1;
            }
        }
    }
    return false;
}
U mask(initializer_list<int> v){U u=0;for(int x:v)u|=b(x);return u;}
int main(){
    for(int x=0;x<81;x++){
        for(int j=0;j<4;j++)dg[j][x/pw[j]%3]|=b(x);
        for(int y=0;y<81;y++){
            int z=0;for(int j=0;j<4;j++)z+=pw[j]*((x/pw[j]%3+y/pw[j]%3)%3);
            add3[x][y]=z;if(!z)neg3[x]=y;
        }
    }
    int t=0;
    for(int a=1;a<81;a++)if(a<neg3[a]){
        for(int x=0;x<81;x++){
            int v=0;for(int j=0;j<4;j++)v+=(a/pw[j]%3)*(x/pw[j]%3);
            lam[t][x]=v%3;plane[t][v%3]|=b(x);
        }
        t++;
    }
    if(t!=40)abort();
    U d0=mask({0,1,3,9,27}),d1=mask({0,1,3,9});
    Cap ref0(d0|mask({13,31}),4),ref1(d1|mask({27,28,30,36}),4);
    vector<Cap> reps;reps.emplace_back(b(0),0);
    long long all=0,miss=0,pass=0,hits[3]={};
    for(int n=1;n<=12;n++){
        long long profiles=0,miss12=0,pass4=0;
        if(n>=6)for(const Cap &c:reps){
            for(int m=0;m<(1<<n);m++)if(__builtin_popcount(unsigned(m))==12-n){
                U doubles=0;Layers s{};s[0]=1;int count=0;
                for(int i=0;i<n;i++){
                    int x=c.p[i],repeat=1+int(bool(m&(1<<i)));
                    if(repeat==2)doubles|=b(x);
                    for(int t=0;t<repeat;t++)
                        for(int k=++count;k;k--)s[k]|=shift3(s[k-1],x);
                }
                if(count!=12 || (s[3]&1))abort();
                profiles++;
                if(s[12]&1)continue;
                miss12++;
                if(!four(s))continue;
                pass4++;
                int id=Match{c,ref0,doubles,d0}.run()?0:
                       Match{c,ref1,doubles,d1}.run()?1:2;
                hits[id]++;
                if(id==2){
                    printf("UNMATCHED:");for(int x:c.p)printf(" %d:%d",x,1+int(bool(doubles&b(x))));
                    puts("");
                }
            }
        }
        printf("support=%d cap-orbits=%zu marked=%lld twelve-miss=%lld four-six-pass=%lld\n",
               n,reps.size(),profiles,miss12,pass4);fflush(stdout);
        all+=profiles;miss+=miss12;pass+=pass4;
        if(n==12)break;
        map<pair<int,H>,vector<int>> buckets;
        vector<Cap> next;
        for(const Cap &c:reps){
            // All extensions outside the current affine span are equivalent
            // under its pointwise stabilizer, so the next unit vector suffices.
            U av=(b(pw[c.d])-1)&~c.m;
            if(c.d<4)av|=b(pw[c.d]);
            for(int i=0;i<n;i++)for(int j=0;j<i;j++)
                av&=~b(neg3[add3[c.p[i]][c.p[j]]]);
            while(av){
                int x=low(av);av&=av-1;
                Cap s(c.m|b(x),c.d+int(x==pw[c.d]));
                auto &bucket=buckets[{s.d,s.key}];
                bool known=false;
                for(int id:bucket)if(Match{s,next[id],0,0}.run()){known=true;break;}
                if(!known){bucket.push_back(next.size());next.push_back(s);}
            }
        }
        reps.swap(next);
    }
    printf("TOTAL marked=%lld twelve-miss=%lld four-six-pass=%lld; matched first/second/neither=%lld/%lld/%lld\n",
           all,miss,pass,hits[0],hits[1],hits[2]);
}
"""
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    cpp, exe = Path(td)/"census.cpp", Path(td)/"census"
    cpp.write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=275)
```
