```python
import os, shutil, subprocess, tempfile
from pathlib import Path

# Test whether all 16-caps admit the four-six reserve packing. A squarefree
# zero six in the 16-cap can be used twice, leaving a doubled 10-cap.
src = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
using U = __uint128_t;
using Layers = array<U,6>;
int add3[81][81], neg3[81], p[17], dim;
U digit[4][3];
long long nodes[17], bad10;
int example[17];

U bit(int x) { return U(1)<<x; }
int low(U a) {
    uint64_t l=(uint64_t)a;
    return l ? __builtin_ctzll(l) : 64+__builtin_ctzll((uint64_t)(a>>64));
}
U shift3(U a,int x) {
    for(int j=0,s=1;x;j++,s*=3,x/=3) {
        int t=x%3;
        if(t==1) a=((a&(digit[j][0]|digit[j][1]))<<s)|((a&digit[j][2])>>(2*s));
        if(t==2) a=((a&(digit[j][1]|digit[j][2]))>>s)|((a&digit[j][0])<<(2*s));
    }
    return a;
}
Layers insert_point(Layers a,int x) {
    for(int k=5;k;k--) a[k]|=shift3(a[k-1],neg3[x]);
    return a;
}
bool two_sixes_on_doubled_ten() {
    // In a six-free, triple-free squarefree cap, a six on the doubled
    // cap uses either one doubled point and four single points, or two
    // doubled points and two singles. Their residue sums must agree.
    int sm[1024]={};
    vector<int> buckets[3][81];
    for(int m=1;m<1024;m++) {
        int i=__builtin_ctz((unsigned)m), k=__builtin_popcount((unsigned)m);
        sm[m]=add3[sm[m&(m-1)]][p[i]];
        if(k==2 || k==4) buckets[k==4?1:2][sm[m]].push_back(m);
    }
    vector<pair<int,int>> prev;
    for(int d=1;d<1024;d++) {
        int k=__builtin_popcount((unsigned)d);
        if(k>2) continue;
        for(int s:buckets[k][sm[d]]) if(!(s&d)) {
            int used=s|d;
            for(auto [D,A]:prev) if(!(D&used) && !(d&A)) return true;
            prev.push_back({d,used});
        }
    }
    return false;
}
void dfs(int n,U avail,const Layers &a) {
    nodes[n]++;
    if(n==10 && !two_sixes_on_doubled_ten()) {
        if(!bad10) copy(p,p+n,example);
        bad10++;
    }
    if(n==16) return;
    avail &= ~(a[2]|a[5]);  // Adding x may not close a triple or a six.
    while(avail) {
        int x=low(avail);
        avail &= avail-1;
        p[n]=x;
        dfs(n+1,avail,insert_point(a,x));
    }
}
int main() {
    for(int x=0;x<81;x++) {
        for(int j=0,s=1;j<4;j++,s*=3) digit[j][(x/s)%3]|=bit(x);
        for(int y=0;y<81;y++) {
            int z=0;
            for(int s=1;s<=27;s*=3) z+=s*((x/s%3+y/s%3)%3);
            add3[x][y]=z;
            if(z==0) neg3[x]=y;
        }
    }
    for(dim=1;dim<=4;dim++) {
        fill(nodes,nodes+17,0); bad10=0;
        int size=1;
        Layers a{}; a[0]=1;
        p[0]=0; a=insert_point(a,0);
        U frame=bit(0);
        for(int j=1;j<=dim;j++,size*=3) {
            p[j]=size; frame|=bit(size); a=insert_point(a,size);
        }
        // Every spanning cap in this dimension has an affine basis that
        // maps to this fixed frame. Counts are frame-normalized sets, not orbits.
        dfs(dim+1,(bit(size)-1)&~frame,a);
        printf("dim=%d squarefree caps avoiding zero six (size:count):",dim);
        for(int j=dim+1;j<=16;j++) printf(" %d:%lld",j,nodes[j]);
        printf("; doubled 10-caps without two disjoint sixes=%lld",bad10);
        if(bad10) {
            printf("; first=");
            for(int i=0;i<10;i++) printf("%d,",example[i]);
        }
        puts(""); fflush(stdout);
    }
}
"""
with tempfile.TemporaryDirectory() as td:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    assert cc, "C++ compiler unavailable"
    cpp, exe = Path(td)/"packing.cpp", Path(td)/"packing"
    cpp.write_text(src)
    subprocess.run([cc, "-O3", "-std=c++17", str(cpp), "-o", str(exe)], check=True)
    subprocess.run([str(exe)], check=True, timeout=270)
```
