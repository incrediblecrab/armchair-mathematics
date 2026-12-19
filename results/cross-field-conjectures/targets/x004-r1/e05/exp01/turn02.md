```python
# Exhaust the same square template at m=12 by normalizing the first
# differing pick, rather than sampling additional full reports.
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

src = r"""
#include <algorithm>
#include <cassert>
#include <cstdio>

int s, q[12];

// The first differing picker is now A. Her two reports on the remaining
// items are 0,1,2,... and 1,0,2,... . After her first pick both induce
// the same order on what remains. q stores B's items as one-hot bits.
template<bool track>
int play(int first, unsigned &cuts) {
    int rest = ((1 << s) - 1) ^ first, a = first, j = 0;
    while (rest) {
        while (!(q[j] & rest)) ++j;
        const int u = q[j];
        if (track && j+1 < s && (q[j+1] & rest)) {
            // If A's top is outside this pair, A would take that outsider
            // under both B bids, then B would take the other pair member.
            // Neither bundle would change.
            if ((rest & -rest) & (u | q[j+1])) cuts |= 1u << j;
        }
        rest ^= u;
        if (!rest) break;
        const int v = rest & -rest;
        a |= v;
        rest ^= v;
        ++j;
    }
    return a;
}

int main() {
    // Delete the common pick prefix. B's cut must still have both members
    // and be disjoint from {0,1}, or one B edge cannot change. Thus s>=4.
    // If B's first remaining item is outside {0,1}, she takes it in both
    // A rows, then A takes the other of {0,1}: that A edge is unchanged.
    // Exchange names 0,1 and A rows if necessary to normalize q[0]=1<<0.
    for (s=4; s<=12; ++s) {
        for (int j=0; j<s; ++j) q[j] = 1<<j;
        long long profiles=0, screened_in=0, four=0, survivors=0;
        do {
            ++profiles;
            unsigned h=0, k=0, dummy=0;
            const int a=play<true>(1,h), b=play<true>(2,k);
            const unsigned eligible = (a==b ? 0u : (h & k));
            // For small sizes independently evaluate also the skipped cuts.
            unsigned todo = s<=8 ? (1u<<(s-1))-1 : eligible;
            while (todo) {
                const int l=__builtin_ctz(todo);
                todo &= todo-1;
                screened_in += (eligible >> l) & 1u;
                std::swap(q[l],q[l+1]);
                const int d=play<false>(1,dummy), c=play<false>(2,dummy);
                std::swap(q[l],q[l+1]);
                if (a==b || b==c || c==d || d==a) continue;
                assert((eligible >> l) & 1u);
                ++four;
                if ((a|c)==(b|d) && (a&c)==(b&d)) continue;
                if (++survivors==1) {
                    std::printf("first survivor: s=%d q(bits)=",s);
                    for (int j=0;j<s;++j) std::printf(" %d",q[j]);
                    std::printf(" Bcut(one-based)=%d masks=%d,%d,%d,%d\n",
                                l+1,a,b,c,d);
                }
            }
        } while (std::next_permutation(q+1,q+s));
        std::printf("s=%d normalized_reports=%lld screened_in=%lld four_changed=%lld unrestricted_strict=%lld\n",
                    s,profiles,screened_in,four,survivors);
        std::fflush(stdout);
    }
}
"""
cc = shutil.which("g++") or shutil.which("clang++")
if cc is None:
    print("No C++ compiler; only the completed seeded sample is available.")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = os.fspath(Path(td) / "squares")
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True, timeout=20)
        try:
            subprocess.run([exe], check=True, timeout=265)
        except subprocess.TimeoutExpired:
            print("Time limit; only the fully printed sizes are exhaustive.")
```
