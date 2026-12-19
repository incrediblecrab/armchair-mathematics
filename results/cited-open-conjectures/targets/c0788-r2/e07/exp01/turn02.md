```python
from pathlib import Path
import tempfile, subprocess, shutil, struct
from math import comb

work = Path(tempfile.mkdtemp(prefix="harborth14_", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <vector>
using namespace std;
using U = uint64_t;
using I = int64_t;
using H = array<int,7>;
using D = array<int,105>;
const int T=77558760;
int ch[30][30],p2[30],bd[15];
H h;
vector<H> aff,stab;
ofstream out;
struct Node { D d; U odds; };
using Groups=map<pair<int,int>,vector<Node>>;
struct Stats { I profiles=0,splits=0,passed=0,neg=0,zero=0,cneg=0,czero=0; };
Stats st[8];
I bymax[15]={}, labeled7=0,labeled14=0;
I best=numeric_limits<I>::max();
U bestcode=0;
int seen=0;

int dot(const D& a,const D& b){
    int q=0;
    for(int i=0;i<105;++i) q+=a[i]*b[i];
    return q;
}
D reverse_target(const D& a){
    D b;
    for(int k=0;k<=14;++k) for(int r=0;r<7;++r)
        b[7*k+r]=a[7*(14-k)+(7-r)%7];
    return b;
}
D even_table(const vector<int>& bins){
    D a={}; a[0]=1;
    for(int r:bins) for(int j=0;j<h[r];++j)
        for(int k=14;k>0;--k) for(int t=0;t<7;++t)
            a[7*k+t]+=a[7*(k-1)+(t+7-r)%7];
    return a;
}
// Flip one sign: (1+zX^r)new=(1-zX^r)old.
D flip(const D& a,int r){
    D b;
    copy_n(a.begin(),7,b.begin());
    for(int k=1;k<=14;++k) for(int t=0;t<7;++t){
        int i=7*k+t,j=7*(k-1)+(t+7-r)%7;
        b[i]=a[i]-a[j]-b[j];
    }
    return b;
}
void branch(const vector<int>& bins,int i,int o,int m,U bits,D a,
            bool rev,Groups& g){
    if(i==(int)bins.size()){
        g[{o,m}].push_back({rev?reverse_target(a):a,bits});
        return;
    }
    int r=bins[i],c=h[r],hi=min({14,c,14-o}),lo=max(0,c-14);
    for(int j=0;j<=hi;++j){
        if(j>=lo) branch(bins,i+1,o+j,m+min(j,c-j),bits|(U(j)<<(4*r)),a,rev,g);
        if(j<hi) a=flip(a,r);
    }
}
U permute_odds(U b,const H& p){
    U u=0;
    for(int i=0;i<7;++i) u|=((b>>(4*p[i]))&15)<<(4*i);
    return u;
}
void profile(){
    stab.clear();
    for(const H& p:aff){
        H hh;
        for(int i=0;i<7;++i) hh[i]=h[p[i]];
        if(hh>h) return;
        if(hh==h) stab.push_back(p);
    }
    int mask=0,support=0;
    for(int r=0;r<7;++r) if(h[r]){mask|=1<<r; ++support;}
    Stats& s=st[support];
    ++s.profiles;
    int orbit=42/(int)stab.size();
    labeled7+=orbit;
    // Meet in the middle; choose the split balancing the two table sizes.
    int bestmask=0,balance=1000000000;
    for(int a=mask;a;a=(a-1)&mask){
        int w[2]={1,1};
        for(int r=0;r<7;++r) if(h[r]){
            int c=h[r]; w[(a>>r)&1]*=min(c,14)-max(c-14,0)+1;
        }
        if(max(w[0],w[1])<balance){balance=max(w[0],w[1]); bestmask=a;}
    }
    vector<int> bins[2];
    for(int r=0;r<7;++r) if(h[r]) bins[(bestmask>>r)&1].push_back(r);
    Groups g[2];
    D d0=even_table(bins[0]),d1=even_table(bins[1]);
    int p7=dot(d0,reverse_target(d1));
    branch(bins[0],0,0,0,0,d0,false,g[0]);
    branch(bins[1],0,0,0,0,d1,true,g[1]);
    for(auto& [key0,v0]:g[0]) for(auto& [key1,v1]:g[1]){
        int o=key0.first+key1.first,m=key0.second+key1.second;
        if(o>14) continue;
        I w=I(v0.size())*v1.size();
        s.splits+=w; labeled14+=2*orbit*w;
        I base=T+4LL*p7-3LL*p2[o];
        if(base-12LL*bd[m]>0) continue;
        s.passed+=w;
        for(auto& l:v0) for(auto& r:v1){
            int q=dot(l.d,r.d);
            I score=base+12LL*q;
            if(score>0) continue;
            if(score<0) ++s.neg; else ++s.zero;
            U odds=l.odds|r.odds;
            bool canonical=true;
            if(stab.size()>1) for(const H& p:stab)
                if(permute_odds(odds,p)>odds){canonical=false;break;}
            if(!canonical) continue;
            if(score<0) ++s.cneg; else ++s.czero;
            U code=odds<<28;
            int mx=0;
            for(int t=0;t<7;++t){
                int j=(odds>>(4*t))&15,e=h[t]-j;
                code|=U(e)<<(4*t); mx=max({mx,e,j});
            }
            ++bymax[mx];
            out.write(reinterpret_cast<const char*>(&code),sizeof(code));
            if(score<best){best=score;bestcode=code;}
            if((++seen%131071)==1){
                int a[15][14]={}; a[0][0]=1;
                for(int t=0;t<14;++t){
                    int j=(odds>>(4*(t%7)))&15;
                    int c=(t%2)?j:h[t%7]-j;
                    for(int n=0;n<c;++n) for(int k=14;k>0;--k)
                        for(int z=0;z<14;++z) a[k][z]+=a[k-1][(z+14-t)%14];
                }
                assert(a[14][0]+a[14][7]==p7);
                assert(a[14][0]-a[14][7]==q);
                assert(score==T+24LL*a[14][0]-8LL*p7-3LL*p2[o]);
            }
        }
    }
}
void tails(int i,int rem){
    if(i==7){if(!rem) profile();return;}
    int cap=i==1?h[0]:h[1];
    for(int c=min(cap,rem);c>=0 && rem-c<=(6-i)*(i==1?c:cap);--c){
        h[i]=c; tails(i+1,rem-c);
    }
}
int main(int argc,char** argv){
    out.open(argv[1],ios::binary);
    if(!out) return 2;
    for(int a=0;a<7;++a) for(int b=1;b<7;++b){
        H p; for(int i=0;i<7;++i) p[i]=(a+b*i)%7; aff.push_back(p);
    }
    for(int i=0;i<=29;++i){
        ch[i][0]=1;
        for(int j=1;j<=i;++j) ch[i][j]=(i?ch[i-1][j]+ch[i-1][j-1]:0);
    }
    for(int o=0;o<=29;++o) for(int j=0;j<=14;j+=2)
        p2[o]+=ch[o][j]*ch[29-o][14-j];
    for(int m=0;m<=14;++m) for(int j=0;j<=7;++j)
        bd[m]+=ch[m][j]*ch[29-2*m][14-2*j];
    for(int c=28;c>=5;--c){
        h[0]=c; tails(1,29-c);
        if(c==20 || c==15 || c==10 || c==7)
            cout<<"finished max mod-7 bin >= "<<c<<"; canonical nonpositive "<<seen<<endl;
    }
    out.close(); assert(out);
    cout<<"support : profiles splits passed negative zero canonical_negative canonical_zero\n";
    for(int i=2;i<=7;++i){
        auto s=st[i];
        cout<<i<<": "<<s.profiles<<" "<<s.splits<<" "<<s.passed<<" "<<s.neg
            <<" "<<s.zero<<" "<<s.cneg<<" "<<s.czero<<"\n";
    }
    cout<<"canonical nonpositive by largest exact height bin:";
    for(int i=3;i<=14;++i) cout<<" "<<i<<":"<<bymax[i];
    cout<<"\nminimum S "<<best<<" packed profile "<<bestcode
        <<"\nlabeled checks "<<labeled7<<" "<<labeled14<<endl;
    assert(labeled7==1623153 && labeled14==25237915080LL);
    assert(st[2].neg+st[3].neg==21581 && st[2].zero+st[3].zero==0);
}
'''
(work/"scores.cpp").write_text(src)
cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
assert cc, "No native compiler; use batched NumPy table products next turn"
subprocess.run([cc,"-std=c++17","-O3","-march=native",str(work/"scores.cpp"),"-o",str(work/"scores")], check=True)
subprocess.run([str(work/"scores"),str(work/"nonpositive.u64")],check=True)
f = work/"nonpositive.u64"
print("Saved",f.stat().st_size//8,"representatives; native uint64, nibble r=even count at r mod 7, nibble 7+r=odd count.")
```
