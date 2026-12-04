```python
import shutil
import subprocess
import tempfile
from pathlib import Path

# Independent check of the empty q=8 frontier: enumerate the two row pairs
# directly, without flooring capacities, quotienting by symmetry, or using cuts.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <vector>
using namespace std;

using Bits = __uint128_t;
using Row = array<int,3>;
using Pair = array<Row,2>;
using Sig = array<Bits,4>;

struct Class {
    long long count = 0;
    Pair example{};
};
struct Axis {
    int step, order;
    Bits low = 0, high = 0;
    Bits shift(Bits x, int sign) const {
        if(order == 1) return x;
        int wrap = (order-1)*step;
        if(sign > 0) return ((x & ~high)<<step) | ((x & high)>>wrap);
        return ((x & ~low)>>step) | ((x & low)<<wrap);
    }
};

int main() {
    for(int q : {2,4,8}) {
        int h=q/2;
        array<Axis,3> ax{{{h*h,q},{h,h},{1,h}}};
        for(auto &a:ax) for(int i=0;i<q*h*h;i++) {
            int digit=(i/a.step)%a.order;
            if(digit==0) a.low |= Bits(1)<<i;
            if(digit==a.order-1) a.high |= Bits(1)<<i;
        }
        vector<Row> rows;
        for(int x=0;x<q;x++) for(int y=0;y<q;y++) for(int z=0;z<q;z++)
            if(x/h+y/h+z/h<2) rows.push_back({x,y,z});

        using Classes = map<pair<int,Sig>,Class>;
        array<Classes,2> halves;
        for(int d : {1,2}) for(const Row &a:rows) for(const Row &b:rows) {
            Pair m{a,b};
            // Store negative residues on the first half, positive on the second.
            int sign=(d==1?-1:1), n=0;
            array<Bits,25> dp{};
            dp[0]=1;
            for(int r=0;r<2;r++) for(int c=0;c<3;c++)
                for(int copy=0;copy<m[r][c];copy++) {
                    ++n;
                    for(int l=min(n,3*q);l>=1;l--) {
                        Bits x=dp[l-1];
                        if(r) for(int s=0;s<d;s++) x=ax[0].shift(x,sign);
                        if(c) x=ax[c].shift(x,sign);
                        dp[l] |= x;
                    }
                }
            if(dp[q]&1) continue; // a q-zero in this half alone
            Sig s{dp[0],dp[q],dp[2*q],dp[3*q]};
            Class &group=halves[d-1][{n,s}];
            group.count++;
            group.example=m;
        }
        vector<long long> qfree(12*q+1), bothfree(12*q+1);
        int best=-1;
        array<Row,4> bestM{};
        for(const auto &[ka,A]:halves[0]) for(const auto &[kb,B]:halves[1]) {
            int n=ka.first+kb.first;
            auto &a=ka.second; auto &b=kb.second;
            // For length kq, the first coordinate forces the number of
            // d=2 terms to be a multiple of q. At length q there is no
            // mixed split; at length 3q there are exactly four splits.
            long long mult=A.count*B.count;
            qfree[n]+=mult;
            if((a[0]&b[3]) || (a[1]&b[2]) || (a[2]&b[1]) || (a[3]&b[0]))
                continue;
            bothfree[n]+=mult;
            if(n>best) {
                best=n;
                bestM={A.example[0],A.example[1],B.example[0],B.example[1]};
            }
        }
        cout<<"q="<<q<<" maximum avoiding both lengths="<<best
            <<" number of labelled matrices at maximum="<<bothfree[best]
            <<" example:";
        for(Row r:bestM) cout<<" ("<<r[0]<<","<<r[1]<<","<<r[2]<<")";
        cout<<"\n";
        for(int n : {6*q-11,6*q-4})
            cout<<"  length "<<n<<": q-free="<<qfree[n]
                <<", also 3q-free="<<bothfree[n]<<"\n";
    }
}
'''
compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "halves.cpp").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++17", str(p / "halves.cpp"),
                    "-o", str(p / "halves")], check=True)
    subprocess.run([str(p / "halves")], check=True, timeout=250)
```
