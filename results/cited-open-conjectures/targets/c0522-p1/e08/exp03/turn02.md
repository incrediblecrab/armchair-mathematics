```python
from collections import Counter
from itertools import combinations
from math import factorial, prod
from pathlib import Path
from shutil import which
from subprocess import run
from tempfile import TemporaryDirectory

# Independent orbit count: an 18-edge subset fixed by a permutation is
# a union of cycles of its induced action on the 36 root edges.
def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n + 1):
        for tail in partitions(n - i, i):
            yield (i,) + tail

def burnside():
    edges = list(combinations(range(9), 2))
    total = 0
    for parts in partitions(9):
        perm = []
        for length in parts:
            i = len(perm)
            perm.extend([*range(i + 1, i + length), i])
        action = [edges.index(tuple(sorted((perm[i], perm[j])))) for i, j in edges]
        seen = set()
        dp = [1] + [0] * 18
        for e in range(36):
            if e in seen:
                continue
            j, length = e, 0
            while j not in seen:
                seen.add(j)
                length += 1
                j = action[j]
            for t in range(18, length - 1, -1):
                dp[t] += dp[t - length]
        z = prod(a**b * factorial(b) for a, b in Counter(parts).items())
        total += factorial(9) // z * dp[18]
    assert total % factorial(9) == 0
    return total // factorial(9)

expected = burnside()
print("Burnside: K9 18-edge orbits =", expected, flush=True)

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdlib>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U = unsigned long long;
using A = array<int,9>;
int tri(int j) { return j*(j-1)/2; }
int pc(int s) { return __builtin_popcount(s); }
int ix(int s) { return __builtin_ctz(s); }

A adj;
U keybest;
// Assign positions from high to low. The ordered cells start as degree
// classes; each assigned vertex splits every cell into neighbors/nonneighbors.
void label(const A& cells, int nc, int left, U prefix) {
    if (prefix > (keybest >> tri(left))) return;
    if (left <= 1) { keybest = min(keybest,prefix); return; }
    int done = 0;
    for (int cand=cells[0]; cand; cand &= cand-1) {
        int b=cand&-cand, v=ix(b);
        bool twin=false;
        for (int s=done;s;s &= s-1) {
            int w=ix(s);
            if (!((adj[v]^adj[w]) & ~(b | (1<<w)))) { twin=true; break; }
        }
        if (twin) continue;
        done |= b;
        A next;
        int m=0, row=0;
        for (int i=0;i<nc;i++) {
            int rest=cells[i]&~b, a=rest&adj[v], c=rest^a;
            if (a) {
                next[m++]=a;
                int t=pc(a);
                row=(row<<t)|((1<<t)-1);
            }
            if (c) { next[m++]=c; row <<= pc(c); }
        }
        label(next,m,left-1,(prefix<<(left-1))|row);
    }
}
U canonical(int n, U g) {
    adj.fill(0);
    for (int j=1;j<n;j++)
        for (int i=0;i<j;i++)
            if ((g>>(tri(j)+i))&1) { adj[i]|=1<<j; adj[j]|=1<<i; }
    A groups{}, cells;
    for (int i=0;i<n;i++) groups[pc(adj[i])]|=1<<i;
    int m=0;
    for (int c:groups) if (c) cells[m++]=c;
    keybest=ULLONG_MAX;
    label(cells,m,n,0);
    return keybest;
}
vector<U> generate(int expected) {
    vector<U> prev{0};
    const int known[]={0,1,2,4,11,34,156,1044,12346};
    for (int n=2;n<=9;n++) {
        unordered_set<U> next;
        for (U h:prev) {
            int ne=__builtin_popcountll(h);
            A d{};
            for (int j=1;j<n-1;j++)
                for (int i=0;i<j;i++)
                    if ((h>>(tri(j)+i))&1) { d[i]++; d[j]++; }
            for (int s=0;s<(1<<(n-1));s++) {
                int ds=pc(s);
                if (n==9 && ne+ds!=18) continue;
                // Every isomorphism class can be reached by adding a
                // maximum-degree vertex to a smaller representative.
                bool ok=true;
                for (int i=0;i<n-1;i++)
                    if (d[i]+((s>>i)&1)>ds) { ok=false; break; }
                if (ok) next.insert(canonical(n,h|(U(s)<<tri(n-1))));
            }
        }
        prev.assign(next.begin(),next.end());
        assert(int(prev.size())==(n==9 ? expected : known[n]));
    }
    sort(prev.begin(),prev.end());
    return prev;
}

constexpr int FULL=(1<<18)-1;
constexpr U ROOT=(1ULL<<36)-1;
struct State { int s,x,t; };
vector<State> states;
int pm[1<<18], prefixWays[1<<18], ends[36];
void prepare() {
    for (int j=1;j<9;j++)
        for (int i=0;i<j;i++) ends[tri(j)+i]=(1<<i)|(1<<j);
    vector<char> reachable(1<<18);
    reachable[FULL]=1;
    for (int s=FULL;s>0;s--) if (reachable[s]) {
        int t=s&(s-1);
        states.push_back({s,ix(s),t});
        for (int q=t;q;q &= q-1) reachable[t^(q&-q)]=1;
    }
    reverse(states.begin(),states.end());
    pm[0]=1;
}

struct Result { int count, usingPair, a, b; };
Result evaluate(U f, bool pairCounts) {
    int ids[18], nb[18]{}, m=0;
    for (int e=0;e<36;e++) if ((f>>e)&1) ids[m++]=e;
    assert(m==18);
    for (int j=1;j<18;j++) for (int i=0;i<j;i++)
        if (!(ends[ids[i]]&ends[ids[j]])) { nb[i]|=1<<j; nb[j]|=1<<i; }
    for (auto [s,x,t]:states) {
        int v=0;
        for (int q=t&nb[x];q;q &= q-1) v+=pm[t^(q&-q)];
        pm[s]=v;
        prefixWays[s]=0;
    }
    Result r{pm[FULL],0,-1,-1};
    if (!pairCounts || !r.count) return r;
    int uses[18][18]{};
    prefixWays[FULL]=1;
    prefixWays[0]=0;
    // Each transition fixes one pair; prefix count times suffix count
    // counts precisely the perfect matchings using that transition.
    for (auto it=states.rbegin();it!=states.rend();++it) {
        auto [s,x,t]=*it;
        int w=prefixWays[s];
        if (!w) continue;
        for (int q=t&nb[x];q;q &= q-1) {
            int child=t^(q&-q);
            prefixWays[child]+=w;
            uses[x][ix(q)]+=w*pm[child];
        }
    }
    assert(prefixWays[0]==r.count);
    for (int i=0;i<18;i++) {
        int sum=0;
        for (int j=0;j<18;j++) {
            sum+=uses[i][j]+uses[j][i];
            if (uses[i][j]>r.usingPair) {
                r.usingPair=uses[i][j]; r.a=ids[i]; r.b=ids[j];
            }
        }
        assert(sum==r.count);
    }
    return r;
}
int main(int argc,char** argv) {
    auto reps=generate(atoi(argv[1]));
    cout<<"Generated and verified "<<reps.size()<<" orbits"<<endl;
    prepare();
    int zeros=0, failures=0, minP=INT_MAX, best=INT_MAX, ties=0;
    U witness=0;
    Result wr{};
    for (U f:reps) {
        auto r=evaluate(f,true);
        minP=min(minP,r.count);
        if (!r.count) {
            zeros++;
            failures+=(evaluate(ROOT^f,false).count>0);
        } else if (r.count-r.usingPair<=best) {
            if (!evaluate(ROOT^f,false).count) continue;
            if (r.count-r.usingPair<best) {
                best=r.count-r.usingPair; witness=f; wr=r; ties=0;
            }
            ties++;
        }
    }
    cout<<"K9 k=9 delta=21: min_pF="<<minP<<" zero_orbits="<<zeros
        <<" closure_failure_orbits="<<failures<<" min_avoiding="<<best
        <<" attaining_F_orbits="<<ties<<endl;
    if (ties) {
        cout<<"F=0x"<<hex<<witness<<dec<<" a="<<wr.a<<" b="<<wr.b
            <<" pF="<<wr.count<<" pRest="<<wr.usingPair
            <<" pExt="<<evaluate(ROOT^witness,false).count<<endl;
        cout<<"Zero-based root edge {i,j}, i<j, has index j*(j-1)/2+i."<<endl;
    }
}
"""
compiler = which("c++") or which("g++") or which("clang++")
if compiler:
    with TemporaryDirectory() as tmp:
        exe = str(Path(tmp) / "k9")
        run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
            input=src, text=True, check=True)
        run([exe, str(expected)], check=True)
else:
    print("No native compiler; exact orbit count above is independent of the matching sweep.")
```
