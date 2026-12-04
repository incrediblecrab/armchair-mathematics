```python
import subprocess
import tempfile
from pathlib import Path

# After translating a paired label to zero, all 20 paired terms lie in H.
# For a full-layer mask M, each indexed subset of j odd terms with zero
# quotient sum contributes at least one distinct 15-sum if bit j of M is set.
src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;

using DP = array<array<int,27>,10>;
int n, plusv[27][27];
vector<int> masks, minima, terms;
vector<vector<int>> witnesses;
long long profiles;

DP append(const DP& f, int len, int x) {
    DP g=f;
    for(int j=0;j<=len;j++)
        for(int s=0;s<n;s++)
            g[j+1][plusv[s][x]]+=f[j][s];
    return g;
}

void visit(const DP& f,int lo) {
    int len=terms.size();
    if(len==9) {
        ++profiles;
        for(int i=0;i<(int)masks.size();i++) {
            int bound=0;
            for(int j=1;j<=9;j++)
                if(masks[i]&(1<<j)) bound+=f[j][0];
            if(bound<minima[i]) {minima[i]=bound;witnesses[i]=terms;}
        }
        return;
    }
    for(int x=lo;x<n;x++) {
        terms.push_back(x);
        visit(append(f,len,x),x);
        terms.pop_back();
    }
}

long long choose(int a,int b) {
    long long c=1;
    for(int i=1;i<=b;i++) c=c*(a-i+1)/i;
    return c;
}

int main() {
    for(int i=0;i<27;i++) for(int j=0;j<27;j++)
        plusv[i][j]=3*plusv[i/3][j/3]+(i%3+j%3)%3;
    for(int q=0;q<=3;q++) {
        n=1;for(int i=0;i<q;i++) n*=3;
        // q is the actual rank of the nine quotient terms. Choose a basis
        // among them and send it to the standard basis; repetitions remain legal.
        masks=q<=2 ? vector<int>{248,508,682,1022} : vector<int>{1022};
        minima.assign(masks.size(),512);witnesses.assign(masks.size(),{});
        terms.clear();profiles=0;DP f{};f[0][0]=1;
        int e=1;
        for(int i=0;i<q;i++,e*=3) {f=append(f,i,e);terms.push_back(e);}
        visit(f,0);
        assert(profiles==choose(n+9-q-1,9-q));
        cout<<"quotient rank "<<q<<", basis-normalized profiles "<<profiles<<"\n";
        for(int i=0;i<(int)masks.size();i++) {
            cout<<"  mask "<<masks[i]<<" minimum certified 15-sums "<<minima[i]
                <<"; minimizing quotient profile:";
            for(int x:witnesses[i]) cout<<" "<<x;
            cout<<"\n";
        }
    }
}
'''
with tempfile.TemporaryDirectory() as d:
    p = Path(d)
    (p / "quot.cpp").write_text(src)
    subprocess.run(["g++", "-O3", "-std=c++17", "quot.cpp", "-o", "quot"],
                   cwd=p, check=True)
    subprocess.run(["./quot"], cwd=p, check=True, timeout=260)
```
