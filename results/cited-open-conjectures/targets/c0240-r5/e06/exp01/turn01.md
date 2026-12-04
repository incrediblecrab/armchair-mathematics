```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="witness-tails-", dir=".")).resolve()
print("Work directory:", work, flush=True)
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using U = uint32_t;
using I = int64_t;
int n, a[32];
U F, perm8[30][4][256];
vector<uint64_t> seen;
ofstream survivors;
struct Row {
    int classes=0, prior=0, mean=0, tails[2]={}, live[2]={};
};
Row rows[16];
I labelled, worstNum[2], worstDen[2];
U worstB[2];
int worstR[2], byR[2][31];
array<I,31> worstHist[2];
int pc(U x) { return __builtin_popcount(x); }
U rot(U x) { return ((x<<1)&F)|(x>>(n-1)); }
bool mark(U x) {
    auto &word=seen[x>>6];
    uint64_t bit=uint64_t(1)<<(x&63);
    if(word&bit) return false;
    word|=bit; return true;
}
vector<pair<U,int>> halfgroups(const vector<U>& keep, U all) {
    vector<U> v={all};
    v.reserve(1u<<keep.size());
    for(U x:keep) {
        size_t z=v.size();
        for(size_t i=0;i<z;i++) {
            U y=v[i]&x;
            if(pc(y)>=2) v.push_back(y);
        }
    }
    sort(v.begin(),v.end());
    vector<pair<U,int>> g;
    for(U x:v) {
        if(!g.empty() && g.back().first==x) ++g.back().second;
        else g.emplace_back(x,1);
    }
    return g;
}
void tails(U B, const vector<U>& tr, int side, Row& row) {
    int m=tr.size(), k=n-pc(B);
    I star=I(1)<<k;
    U all=(U(1)<<m)-2;
    vector<U> parts[2];
    int j=0;
    for(int i=0;i<n;i++) if(!(B>>i&1)) {
        U keep=all;
        for(int t=1;t<m;t++) if(tr[t]>>i&1) keep&=~(1u<<t);
        parts[j++%2].push_back(keep);
    }
    auto left=halfgroups(parts[0],all), right=halfgroups(parts[1],all);
    array<I,31> h{};
    // Each omission in the star has one unique decomposition into two halves.
    for(auto [x,c]:left)
        for(auto [y,d]:right)
            h[pc(x&y)]+=I(c)*d;
    I first=0, count=0;
    for(int t=1;t<m;t++) first+=star>>pc(tr[t]&~B);
    for(int i=2;i<m;i++) { first-=i*h[i]; count+=h[i]; }
    h[1]=first; h[0]=star-first-count;
    assert(h[0]>=0 && h[1]>=0 && h[m-1]==1);
    I tail=0;
    U rs=0;
    for(int r=m;r>=3;r--) {
        tail+=h[r-1];
        I num=r*tail;
        if(num>worstNum[side]*star/worstDen[side]) {
            worstNum[side]=num; worstDen[side]=star;
            worstR[side]=r; worstB[side]=B; worstHist[side]=h;
        }
        if(num>star && h[r-1]>0) { rs|=1u<<r; byR[side][r]++; }
    }
    if(rs) {
        row.live[side]++;
        survivors<<n<<" "<<B<<" "<<rs<<" "<<star;
        for(int i=0;i<m;i++) survivors<<" "<<h[i];
        survivors<<"\n";
    } else row.tails[side]++;
}
void visit(U x,int b,int period) {
    if((seen[x>>6]>>(x&63))&1) return;
    int distinct=0;
    for(int u=1;u<n;u++) if(gcd(u,n)==1) {
        U y=0;
        for(int j=0;j<4;j++) y|=perm8[u][j][(x>>(8*j))&255];
        U low=y;
        for(int j=1;j<period;j++) { y=rot(y); low=min(low,y); }
        assert(low>=x);
        distinct+=mark(low);
    }
    labelled+=I(distinct)*period;
    Row& row=rows[b]; row.classes++;
    vector<U> tr={x};
    vector<int> d;
    for(U y=rot(x);y!=x;y=rot(y)) {
        tr.push_back(y); d.push_back(pc(y&~x));
    }
    assert(int(tr.size())==period);
    sort(d.begin(),d.end());
    int den=1<<b, e=0, l=0;
    for(int i=0;i<int(d.size());i++) {
        int p=den>>d[i]; e+=p;
        if(i<6) l+=p;
    }
    if(2*l>den) { row.prior++; return; } // previously certified unrestricted
    if(3*e<=2*den) { row.mean++; return; }
    tails(x,tr,0,row);
    for(U& y:tr) y^=F;
    tails(F^x,tr,1,row);
}
void necklaces(int t,int p,U x,int b) {
    if(2*b>n) return;
    if(t>n) { if(n%p==0) visit(x,b,p); return; }
    int z=a[t-p];
    a[t]=z; necklaces(t+1,p,(x<<1)|z,b+z);
    if(!z) { a[t]=1; necklaces(t+1,t,(x<<1)|1,b+1); }
}
int main(int argc,char** argv) {
    n=stoi(argv[1]); F=(1u<<n)-1;
    survivors.open(argv[2]); assert(survivors.good());
    seen.assign((uint64_t(F)+64)/64,0);
    for(int u=1;u<n;u++) for(int j=0;j<4;j++) for(int v=1;v<256;v++) {
        int i=8*j+__builtin_ctz(unsigned(v));
        perm8[u][j][v]=perm8[u][j][v&(v-1)]|(i<n ? 1u<<((i*u)%n):0u);
    }
    worstDen[0]=worstDen[1]=1;
    necklaces(1,1,0,0);
    assert(labelled==(I(1)<<(n-1)));
    cout<<"n="<<n<<" labelled masks including complements="<<2*labelled<<"\n";
    cout<<"small_weight classes prior_basis L6_remaining_mean_eliminated "
          "small_tail_eliminated small_live complement_tail_eliminated complement_live\n";
    for(int b=0;b<=n/2;b++) {
        auto z=rows[b];
        assert(z.classes==z.prior+z.mean+z.tails[0]+z.live[0]);
        assert(z.classes==z.prior+z.mean+z.tails[1]+z.live[1]);
        cout<<b<<" "<<z.classes<<" "<<z.prior<<" "<<z.mean<<" "
            <<z.tails[0]<<" "<<z.live[0]<<" "<<z.tails[1]<<" "<<z.live[1]<<"\n";
    }
    for(int s=0;s<2;s++) {
        cout<<"side="<<s<<" counts by feasible r:";
        for(int r=3;r<=n;r++) if(byR[s][r]) cout<<" "<<r<<":"<<byR[s][r];
        cout<<"\nlargest raw tail ratio "<<worstNum[s]<<"/"<<worstDen[s]
            <<" B=0x"<<hex<<worstB[s]<<dec<<" r="<<worstR[s]<<" N histogram:";
        for(int i=0;i<n;i++) if(worstHist[s][i]) cout<<" "<<i<<":"<<worstHist[s][i];
        cout<<"\n";
    }
}
'''
(work / "tails.cpp").write_text(src)
compiler = shutil.which("g++") or shutil.which("clang++")
if compiler is None:
    print("No C++ compiler; use a NumPy enumeration on the next turn.")
else:
    subprocess.run([compiler, "-std=c++17", "-O3", "-march=native",
                    str(work/"tails.cpp"), "-o", str(work/"tails")], check=True)
    for n in (25, 27, 29):
        out = work/f"live{n}.txt"
        subprocess.run([str(work/"tails"), str(n), str(out)], check=True)
        lines = out.read_text().splitlines()
        print("Surviving oriented classes:", len(lines), flush=True)
        if len(lines) <= 35:
            for line in lines:
                _, b, rs, star, *_ = map(int, line.split())
                print(hex(b), "star", star, "r", [r for r in range(3,n+1) if rs>>r&1])
        print(flush=True)
```
