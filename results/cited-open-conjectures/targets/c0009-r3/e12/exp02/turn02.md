```python
from itertools import combinations
from math import factorial, prod
from collections import Counter
import os, shutil, subprocess, tempfile

# Enumerate a superset of every variable-width shuffle: allow every order
# of the half-word letters, retaining exactly the two numerical filters.
def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for rest in compositions(n - i, k - 1):
                yield (i,) + rest

cases = []
expected = Counter()
for name, alphabet in [('A', (3, 0, 5, 6, 7)), ('B', (1, 4, 7, 6))]:
    for h in range(14):
        c = 27 - 2*h
        for ns in compositions(h, len(alphabet)):
            counts = [0]*8
            for x, k in zip(alphabet, ns):
                counts[x] = k
            m = [counts[x] + counts[(4-x) % 8] + c*(x == 2) for x in range(8)]
            d = [m[(x-1) % 8] + m[(x+1) % 8] + m[(x+4) % 8] for x in range(8)]
            if sum(k*v for k,v in zip(m,d)) < 272 or max(v for k,v in zip(m,d) if k) > 11:
                continue
            ways = factorial(h) // prod(factorial(k) for k in ns)
            cases.append(' '.join(map(str, [name, c, ways, *counts])))
            expected[name,c] += ways

src = r'''
#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <utility>
using namespace std;
using I = long long;
struct Stats {
    I total=0, cut=0, trials=0;
    array<I,13> hist{};
    array<string,13> example{};
};
map<pair<char,int>, Stats> stats;
int w[27], H[27][27], counts[8], c;
Stats *s;
bool red(int x, int y) {
    int d=(x-y+8)%8;
    return d!=1 && d!=4 && d!=7;
}

// The old symmetric word occupies [l+1,r-1]. H[i][j] starts at j
// (high first) in [i,j]. 'lo' starts at l (low first) in [l,j-1].
// Reflection supplies the right-column states from the new left row.
int extend(int l, int x, int best) {
    int r=26-l;
    w[l]=x; w[r]=(12-x)%8;
    int lo=1;
    H[l][l]=1;
    for (int j=l+1; j<r; ++j) {
        int h=H[l+1][j];
        if (red(x,w[j])) {
            H[l][j]=max(h,1+lo);
            lo=max(lo,1+h);
        } else H[l][j]=h;
        best=max(best,max(lo,H[l][j]));
        if (best>=13) return best;
    }
    // H[l+1][r] equals L[l][r-1] by reflection.
    H[l][r]=lo+red(x,w[r]);
    return max(best,H[l][r]);
}
void visit(int remaining, int best, I ways) {
    if (remaining==0) {
        assert(ways==1);
        ++s->hist[best];
        if (s->example[best].empty()) {
            string u;
            for (int i=0; i<(27-c)/2; ++i) u+=char('0'+w[i]);
            s->example[best]=u;
        }
        return;
    }
    int l=remaining-1;
    for (int x=0; x<8; ++x) if (counts[x]) {
        assert((ways*counts[x])%remaining==0);
        I child=ways*counts[x]/remaining;
        ++s->trials;
        int score=extend(l,x,best);
        if (score>=13) s->cut+=child;
        else {
            --counts[x];
            visit(remaining-1,score,child);
            ++counts[x];
        }
    }
}
int main() {
    char name; I ways;
    while (cin>>name>>c>>ways) {
        int h=(27-c)/2, n=0;
        for (auto &v:counts) { cin>>v; n+=v; }
        assert(n==h);
        s=&stats[{name,c}];
        s->total+=ways;
        for (int j=h;j<27-h;++j) {
            w[j]=2;
            H[h][j]=j-h+1;
        }
        if (c>=13) s->cut+=ways;
        else visit(h,c,ways);
    }
    for (auto const &entry:stats) {
        auto [name,cc]=entry.first;
        auto const &v=entry.second;
        I covered=v.cut;
        for (int k=1;k<=12;++k) covered+=v.hist[k];
        assert(covered==v.total);
        cout<<name<<" "<<cc<<" "<<v.total<<" "<<v.cut<<" "<<v.trials;
        for (int k=1;k<=12;++k) if (v.hist[k])
            cout<<" "<<k<<":"<<v.hist[k]<<":"<<v.example[k];
        cout<<"\n";
    }
}
'''
compiler = next((p for x in ('c++', 'g++', 'clang++') if (p := shutil.which(x))), None)
if compiler is None:
    print("No C++ compiler; weight census only:", sorted(expected.items()))
else:
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, 'endpoint')
        subprocess.run([compiler, '-std=c++17', '-O3', '-x', 'c++', '-', '-o', exe],
                       input=src, text=True, check=True)
        output = subprocess.run([exe], input='\n'.join(cases)+'\n', text=True,
                                capture_output=True, check=True, timeout=260).stdout
    print("alphabet c total proved_max>=13 endpoint_extensions [exact_max:count:example_U]")
    print(output, end='')
    seen = set()
    for line in output.splitlines():
        name, c, total, cut, trials, *entries = line.split()
        key = name,int(c)
        assert int(total) == expected[key] and key not in seen
        seen.add(key)
        for entry in entries:
            score, frequency, u = entry.split(':')
            w = tuple(map(int,u)) + (2,)*int(c) + tuple((4-int(x))%8 for x in u[::-1])
            n = len(w)
            assert n == 27
            blue = lambda i,j: (w[i]-w[j])%8 in (1,4,7)
            assert not any(blue(i,j) and blue(j,k) and blue(i,k)
                           for i,j,k in combinations(range(n),3))
            # Independent full-interval DP, without symmetry or early cutoff.
            L = [[1]*n for _ in w]
            H = [[1]*n for _ in w]
            for gap in range(1,n):
                for i in range(n-gap):
                    j = i+gap
                    l,h = L[i][j-1],H[i+1][j]
                    L[i][j] = l if blue(i,j) else max(l,1+h)
                    H[i][j] = h if blue(i,j) else max(h,1+l)
            assert max(row[-1] for row in L) == max(H[0]) == int(score)
    assert seen == set(expected)
```
