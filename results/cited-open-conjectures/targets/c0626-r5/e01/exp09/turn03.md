```python
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, shutil

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int q=16, budget=2*q-7;
struct Type { int w, m; };
vector<Type> types;
array<Type,6> v;
int ix[6], signs[10], ns=0, widths[6];
long long cases=0, first0=0, left0=0, signedleft=0, hist[7]={};
long long rawleft=0, worst=0;

// Width of the feasible y interval, minimized over all capacity splits
// of a fiber with this deficit. Negative means x cannot be selected.
int width(int w,int x){
    return min({x,max(0,q-1-w),2*q-2-w-x});
}
// Inputs sorted by increasing order. In C_m, adding an interval
// of width w in a generator grows any nonempty set by at least w,
// until the group fills. A filled subgroup can then be quotiented out.
bool fills(int t){
    int H=1,size=1,M=1;
    for(int k=0;k<6;k++){
        int i=ix[k],w=widths[i];
        if(w==-2) continue;  // omitted fiber
        if(w<0) return false;
        M=v[i].m;
        size=min(M/H,size+w);
        if(size==M/H){H=M;size=1;}
    }
    return H==M && t%(q/H)==0;
}
bool positive(int t,int pos){
    int lo[6],hi[6];
    for(int i=0;i<6;i++){
        int r=(pos>>i&1)?t:q-t;
        lo[i]=width(v[i].w,r); hi[i]=width(v[i].w,r+q);
        if(lo[i]<0) return false;
    }
    for(int i=0;i<6;i++) if(hi[i]>=0)
    for(int j=0;j<i;j++) if(hi[j]>=0){
        copy(lo,lo+6,widths); widths[i]=hi[i]; widths[j]=hi[j];
        if(fills(t)) return true;
    }
    return false;
}
void test(){
    ++cases;
    for(int i=0;i<6;i++) ix[i]=i;
    sort(ix,ix+6,[](int a,int b){return v[a].m<v[b].m;});
    for(int omit=0;omit<6;omit++){
        for(int i=0;i<6;i++) widths[i]=i==omit?-2:max(-1,width(v[i].w,q));
        if(fills(0)){++first0;return;}
    }
    ++left0;
    int miss=0;
    const int ts[]={8,4,12,2,6,10,14,1,3,5,7,9,11,13,15};
    if(positive(8,7)) return;
    for(int z=0;z<ns;z++){
        bool ok=false;
        for(int tt=1;tt<15&&!ok;tt++) ok=positive(ts[tt],signs[z]);
        if(!ok) ++miss;
    }
    if(!miss) return;
    signedleft+=miss;
    int nonzero=0;
    long long cost=1;
    for(auto [w,m]:v){
        nonzero+=(m!=1);
        // d=0: only the total capacity matters. Otherwise normalize a<=b.
        int count=1;
        if(m>1){
            count=0;
            for(int f=(w+1)/2;f<=min(q-1,w);f++)
                count+=(f*2==w?max(1,m/4):m/2);
        }
        cost*=count;
    }
    hist[nonzero]+=miss;
    rawleft+=cost*miss;
    if(cost>worst){
        worst=cost;
        if(cost>=1000){
            printf("new largest unresolved split/delta bound %lld, signs %d; (deficit,order)",cost,miss);
            for(auto [w,m]:v) printf(" (%d,%d)",w,m);
            puts("");
        }
    }
}
void gen(int i,int start,int left){
    if(i==6){if(!left)test();return;}
    for(int j=start;j<(int)types.size();j++){
        auto a=types[j];
        if(a.w*(6-i)>left) break;
        if(i==5 && a.w!=left) continue;
        v[i]=a; gen(i+1,j,left-a.w);
    }
}
int main(){
    for(int s=1;s<64;s+=2) if(__builtin_popcount((unsigned)s)==3) signs[ns++]=s;
    assert(ns==10);
    for(int w=0;w<=budget;w++) for(int m=1;m<=q;m*=2) types.push_back({w,m});
    gen(0,0,budget);
    printf("q=%d all order/deficit multisets=%lld t=0 universally certified=%lld survivors=%lld\n",
           q,cases,first0,left0);
    printf("of %lld signed multiset tests, not certified=%lld; by number of nonzero deltas:",
           10*cases,signedleft);
    for(int i=0;i<=6;i++) printf(" %d:%lld",i,hist[i]);
    printf("\nremaining explicit signed capacity/delta tuples (upper bound, before h)=%lld worst=%lld\n",
           rawleft,worst);
}
'''
with TemporaryDirectory() as td:
    p=Path(td)
    (p/"s.cpp").write_text(src)
    subprocess.run([shutil.which("c++") or "g++","-std=c++17","-O3",
                    str(p/"s.cpp"),"-o",str(p/"s")],check=True)
    subprocess.run([str(p/"s")],check=True)
```
