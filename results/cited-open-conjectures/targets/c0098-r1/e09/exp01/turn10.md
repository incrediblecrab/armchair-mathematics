```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

# The four surviving k=3 signatures have sizes (10,12,12) or (11,11,12)
# and need at least 11 or 12 missing external quotient directions.
# Enumerate at the weaker threshold 11, then measure every surviving triple.
cpp = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using U=uint64_t;
using S=array<int,11>;
int pw[37][11],inv[37],choose_[11][11],sq[37],mult[37][37];
int mod(int x){int z=x%37;return z<0?z+37:z;}
U bit(int x){return 1ULL<<(x-1);}
int elt(U x){return __builtin_ctzll(x)+1;}
U times(int t,U A){
    U r=0;for(;A;A&=A-1)r|=bit(mult[t][elt(A)]);return r;
}
int missing(U A,U B,U C){
    int n=0;
    for(int t=1;t<=35;t++){
        U b=times(t,B),c=times(36-t,C);
        n+=!(A&b)&&!(A&c)&&!(b&c);
    }
    return n;
}
map<pair<int,S>,vector<U>> suppcache;
const vector<U>& supports(int n,const S&m){
    auto [it,inserted]=suppcache.try_emplace({n,m});
    auto &out=it->second;
    if(!inserted)return out;
    int c[13]={1};
    for(int j=1;j<=10;j++){
        int z=0;for(int a=1;a<=j;a++)z+=m[a]*c[j-a];
        c[j]=mod(-inv[j]*z);
    }
    // Newton fixes the leading ten coefficients. For n=12 guess the
    // coefficient of X; in either remaining degree, bin by constant term.
    for(int a=0;a<(n==12?37:1);a++){
        if(n==12)c[11]=a;
        U bins[37]{};
        for(int x=1;x<37;x++){
            int y=1;for(int j=1;j<=n;j++)y=(y*x+c[j])%37;
            bins[y]|=bit(x);
        }
        for(int z=0;z<(n==10?1:37);z++)if(__builtin_popcountll(bins[z])==n){
            U A=bins[z];
            for(int j=1;j<=10;j++){
                int sum=0;for(U h=A;h;h&=h-1)sum+=pw[elt(h)][j];
                if(sum%37!=m[j])abort();
            }
            out.push_back(A);
        }
    }
    return out;
}
struct Result {
    long long parameters=0,triples=0;
    int best=-1;
    array<U,3> witness{};
    map<int,long long> hist;
};
int main(){
    for(int i=1;i<=36;i++){
        for(int j=1;j<=36;j++){
            mult[i][j]=i*j%37;
            if(mult[i][j]==1)inv[i]=j;
        }
        sq[i*i%37]=1;pw[i][0]=1;
        for(int j=1;j<=10;j++)pw[i][j]=pw[i][j-1]*i%37;
    }
    choose_[0][0]=1;for(int j=1;j<=10;j++)for(int s=0;s<=j;s++)
        choose_[j][s]=(choose_[j-1][s]+(s?choose_[j-1][s-1]:0))%37;
    array<array<int,3>,2> sizes={{{10,12,12},{11,11,12}}};
    array<Result,2> results;
    long long polys=0,passed=0;
    for(int u=0;u<=1;u++)for(int v=0;v<(u?37:2);v++)
    for(int a=0;a<37;a++)for(int b=0;b<37;b++)for(int c=0;c<37;c++){
        polys++;
        // Hole polynomial Z^2-(u+v*t)Z+(a+b*t+c*t^2).
        if(mod(u*u*v-u*b-v*a)!=mod(u*v*v-u*c-v*b))continue;
        int split=0;
        for(int t=1;t<=35;t++){
            int l=(u+t*v)%37,q=(a+t*(b+t*c))%37;
            split+=q&&sq[mod(l*l-4*q)];
        }
        if(split<11)continue;
        S prev2{2},prev1{u,v},cur{};
        array<S,3> m{};
        bool ok=true;
        for(int j=2;j<=10&&ok;j++){
            cur.fill(0);
            for(int s=0;s<=j;s++)
                cur[s]=mod(u*prev1[s]-a*prev2[s]+(s?v*prev1[s-1]-b*prev2[s-1]:0)
                           -(s>=2?c*prev2[s-2]:0));
            int gamma=cur[1]*inv[j]%37;
            for(int s=2;s<j;s++)if(cur[s]!=gamma*choose_[j][s]%37)ok=false;
            m[0][j]=mod(gamma-cur[0]);m[1][j]=mod(gamma-cur[j]);
            m[2][j]=mod(j%2?gamma:-gamma);
            prev2=prev1;prev1=cur;
        }
        if(!ok)continue;
        passed++;
        for(int c1=0;c1<37;c1++){
            m[0][1]=mod(c1-u);m[1][1]=mod(c1-v);m[2][1]=c1;
            for(int i=0;i<2;i++){
                auto &r=results[i];auto n=sizes[i];
                auto &A=supports(n[0],m[0]);if(A.empty())continue;
                auto &B=supports(n[1],m[1]);if(B.empty())continue;
                auto &C=supports(n[2],m[2]);if(C.empty())continue;
                r.parameters++;
                for(U aa:A)for(U bb:B)for(U cc:C){
                    int z=missing(aa,bb,cc);r.hist[z]++;r.triples++;
                    if(z>r.best){r.best=z;r.witness={aa,bb,cc};}
                }
            }
        }
    }
    cout<<"normalized quadratics "<<polys<<"; eligible through degree ten "<<passed<<endl;
    for(int i=0;i<2;i++){
        auto &r=results[i];cout<<"sizes";for(int n:sizes[i])cout<<" "<<n;
        cout<<"; joint parameters "<<r.parameters<<"; triples "<<r.triples
            <<"; missing-direction histogram";
        for(auto[z,n]:r.hist)cout<<" "<<z<<":"<<n;
        cout<<"; max "<<r.best;
        if(r.best>=0){
            cout<<"; example supports";
            for(U h:r.witness){cout<<" [";for(;h;h&=h-1)cout<<elt(h)<<",";cout<<"]";}
        }
        cout<<endl;
    }
}
'''
with TemporaryDirectory() as w:
    src=Path(w)/"q.cpp"; exe=Path(w)/"q"
    src.write_text(cpp)
    subprocess.run(["g++","-std=c++17","-O3",str(src),"-o",str(exe)],check=True)
    subprocess.run([str(exe)],check=True,timeout=260)
```
