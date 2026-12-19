```python
from pathlib import Path
from tempfile import TemporaryDirectory
from shutil import which
import subprocess

# Independently close the lower end of the same s <= 8 search, without
# using the earlier reported sieve for q <= 10^6.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=int64_t;
constexpr int H=1000000;
int spf[H+1], stamp[H+1], lastroot[H+1], countroot[H+1];
struct Stats { I q=0,eligible=0,roots=0,windows=0,ties=0; int maxY=0,maxM=0; };
Stats stats[9][2];
I b(I m) { I r=3*m-((m&1)?2:1); return (r*r-1)/24; }
int main() {
    for(int p=2;p<=H;p++) if(!spf[p])
        for(int x=p;x<=H;x+=p) if(!spf[x]) spf[x]=p;
    vector<int> prev;
    for(int q=2;q<=H;q++) {
        if(!(q&1) && q%8) continue;
        int c=(q&1)?1:2, T=q/c, t=T, s=0;
        array<int,9> f{};
        while(t>1) {
            int p=spf[t],v=1;
            do {v*=p;t/=p;} while(t%p==0);
            f[s++]=v;
        }
        assert(s<=8);
        Stats &st=stats[s][c-1];
        ++st.q;
        int G=1<<s, rho=c*G;
        if(3LL*rho*rho>=8LL*q) { assert(q==24); continue; }
        // If Delta >= q, then m <= 2*rho*Delta/q.  Combined with
        // Delta^2 < 3*q*m^2/8, this requires 3*rho^2 > 2*q.
        int top=rho;
        if(3LL*rho*rho>2LL*q) {
            // For m>rho the necessary inequality is monotone in m.
            for(I m=rho+1;8LL*q*(m-rho)*(m-rho)<3LL*rho*rho*m*m;++m) top=m;
        }
        if(top<13) continue;
        sort(f.begin(),f.begin()+s,greater<int>());
        array<I,10> ts{1};
        for(int j=0;j<s;j++) ts[j+1]=ts[j]*f[j];
        assert(ts[s]==T);
        vector<I> threshold(top+1,0);
        int Y=0, maxm=0;
        for(int m=13;m<=top;m++) {
            I z=0,S=I(q)*(b(m)-1);
            for(int j=0;j<=s;j++) z=max(z,ts[j]*((m-1)>>j));
            if(z*z>S) continue;
            // z <= Delta <= sqrt(S); largest root <= (S/Delta+Delta)/2.
            Y=max<I>(Y,(S+z*z)/(2*z));
            threshold[m]=I(q)*b(m);
            maxm=m;
        }
        if(!maxm) continue;
        ++st.eligible; st.roots+=Y;
        st.maxY=max(st.maxY,Y);st.maxM=max(st.maxM,maxm);
        prev.resize(Y+1);
        for(int y=1;y<=Y;y++) {
            int r=I(y)*y%q;
            if(stamp[r]!=q) {stamp[r]=q;lastroot[r]=0;countroot[r]=0;}
            prev[y]=lastroot[r];lastroot[r]=y;
            if(++countroot[r]<13 || gcd(r,q)!=1) continue;
            int x=y, n=min(maxm,countroot[r]);
            for(int m=2;m<=n;m++) {
                x=prev[x];
                if(!threshold[m]) continue;
                ++st.windows;
                I diff=I(y-x)*(y+x);
                assert(diff%q==0);
                st.ties+=(diff==threshold[m]);
                if(diff<threshold[m]) {
                    cout<<"WIN q="<<q<<" a="<<I(x)*x<<" N="<<b(m)<<" indices=";
                    vector<I> inds;
                    for(int u=y;u>=x;u=prev[u]) inds.push_back(I(u-x)*(u+x)/q);
                    for(auto it=inds.rbegin();it!=inds.rend();++it) cout<<" "<<*it;
                    cout<<endl;return 0;
                }
            }
        }
    }
    for(int s=1;s<=8;s++) for(int e=0;e<2;e++) {
        auto z=stats[s][e]; if(!z.q) continue;
        cout<<"s="<<s<<" c="<<1+e<<" normalized_q="<<z.q
            <<" eligible_q="<<z.eligible<<" roots_scanned="<<z.roots
            <<" windows="<<z.windows<<" ties="<<z.ties<<" max_root_limit="<<z.maxY
            <<" max_eligible_m="<<z.maxM<<endl;
    }
}
'''
with TemporaryDirectory() as td:
    source, exe = Path(td)/"lower.cpp", Path(td)/"lower"
    source.write_text(src)
    subprocess.run([which("g++") or which("clang++"), "-std=c++17", "-O3",
                    str(source), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True)
```
