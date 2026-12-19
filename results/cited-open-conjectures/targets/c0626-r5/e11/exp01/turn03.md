```python
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
from math import comb
import numpy as np

# Recover the missing parent at full check rank seven. Fingerprints only
# discard search branches; the new parent's support and DP are checked exactly.
source = r"""
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr int Q = 2187;
using Parent = array<int,6>;
int tr[Q][7], negv[Q], wt[Q], compo[Q], bad[Q], p3[8];
uint16_t ad[Q][Q];
U salt[256][3];
U mix(U x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x = (x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
int main() {
    p3[0]=1;
    for(int j=0;j<7;j++) p3[j+1]=3*p3[j];
    for(int s=0;s<Q;s++) {
        for(int j=0;j<7;j++) {
            int z=tr[s][j]=s/p3[j]%3;
            negv[s]+=(3-z)%3*p3[j];
            wt[s]+=z;
            compo[s]+=(z==1)+16*(z==2);
        }
        int bit=0;
        for(int j=1;j<7;j++) for(int i=0;i<j;i++,bit++)
            if(tr[s][i]>tr[s][j]) bad[s]|=1<<bit;
        for(int t=0;t<Q;t++)
            ad[s][t]=3*ad[s/3][t/3]+(s%3+t%3)%3;
    }
    for(int c=0;c<256;c++) for(int t=1;t<=2;t++) salt[c][t]=mix(3*c+t);
    vector<Parent> level(1,Parent{});
    for(int d=1;d<=6;d++) {
        vector<Parent> next;
        unordered_set<U> seen;
        for(Parent h:level) {
            array<uint32_t,Q> f{}, tmp{};
            int kernel[729]={};
            for(int s=0;s<Q;s++) f[s]=1u<<wt[s];
            for(int k=0;k<d-1;k++) {
                int v=h[k], nv=negv[v];
                for(int s=0;s<Q;s++)
                    tmp[s]=f[s]|(f[ad[s][nv]]<<1)|(f[ad[s][v]]<<2);
                f.swap(tmp);
                for(int i=0;i<p3[k];i++) {
                    kernel[i+p3[k]]=ad[kernel[i]][nv];
                    kernel[i+2*p3[k]]=ad[kernel[i]][v];
                }
            }
            int tie=0, bit=0;
            for(int j=1;j<7;j++) for(int i=0;i<j;i++,bit++) {
                bool equal=true;
                for(int k=0;k<d-1;k++) equal &= tr[h[k]][i]==tr[h[k]][j];
                if(equal) tie|=1<<bit;
            }
            for(int v=0;v<Q;v++) {
                if((bad[v]&tie) || (f[negv[v]]&((1u<<13)|(1u<<14))) ||
                   (f[v]&((1u<<12)|(1u<<13)))) continue;
                h[d-1]=v;
                if(d==6) {
                    int active=6;
                    for(int j=0;j<7;j++) {
                        bool touched=false;
                        for(int k=0;k<6;k++) touched |= tr[h[k]][j]!=0;
                        active+=touched;
                    }
                    if(active>=10) {
                        cout<<"FOUND";
                        for(int x:h) cout<<' '<<x;
                        cout<<endl;
                        return 0;
                    }
                    continue;
                }
                array<U,13> marks{};
                U hist=0;
                for(int t=0;t<3;t++) {
                    int shift=t==0 ? 0 : (t==1 ? negv[v] : v);
                    for(int i=0;i<p3[d-1];i++) {
                        int s=ad[kernel[i]][shift], m=i+t*p3[d-1];
                        int c=compo[s]+compo[m];
                        hist+=salt[c][1];
                        for(int j=0;j<7;j++) marks[j]+=salt[c][tr[s][j]];
                        for(int j=0;j<d;j++) marks[7+j]+=salt[c][tr[m][j]];
                    }
                }
                sort(marks.begin(),marks.begin()+7+d);
                U key=mix(hist);
                for(int j=0;j<7+d;j++) key=mix(key^marks[j]);
                if(seen.insert(key).second) next.push_back(h);
            }
        }
        cout<<"dimension "<<d<<" retained "<<next.size()<<endl;
        level.swap(next);
    }
}
"""

with tempfile.TemporaryDirectory() as td:
    src, exe = Path(td)/"parents.cpp", Path(td)/"parents"
    src.write_text(source)
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not cc:
        raise RuntimeError("C++ compiler unavailable")
    subprocess.run([cc, "-O3", "-std=c++17", str(src), "-o", str(exe)], check=True)
    found = None
    with subprocess.Popen([str(exe)], stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            print(line.strip(), flush=True)
            if line.startswith("FOUND "):
                found = list(map(int, line.split()[1:]))
        assert proc.wait() == 0

if found is not None:
    p = 3**np.arange(7)
    g = (np.arange(2187)[:, None] // p) % 3
    h = list(map(int, p)) + found
    active = 6 + int(np.count_nonzero(g[found].any(axis=0)))
    assert active >= 10
    terms = [v for v in h for _ in range(2)]
    def indexed(seq):
        f = np.zeros((16, 2187), dtype=np.int64)
        f[0, 0] = 1
        for v in seq:
            src = ((g - g[v]) % 3) @ p
            f[1:] = f[1:] + f[:-1][:, src]
        assert [int(r.sum()) for r in f] == [comb(len(seq), j) for j in range(16)]
        return f
    f = indexed(terms)
    assert f[14, 0] == f[15, 0] == 0
    neg = ((-g) % 3) @ p
    A = np.flatnonzero((f[13, neg] == 0) & (f[14, neg] == 0))
    A = A[A != 0]
    count = 0
    for i, a in enumerate(A):
        bs = A[i+1:]
        t = ((-g[a]-g[bs]) % 3) @ p
        hits = bs[(f[12, t] == 0) & (f[13, t] == 0)]
        if len(hits) and not count:
            seq = terms + [0, int(a), int(hits[0])]
            value = int(indexed(seq)[15, 0])
            assert value == 0
            print("COUNTEREXAMPLE:", seq, "F(15,0) =", value)
        count += len(hits)
    print("H =", h, "active =", active, "|A| =", len(A), "unordered pairs =", count)
    print("|R12|, |R13|, |R14| =", [int((row != 0).sum()) for row in f[12:15]])
```
