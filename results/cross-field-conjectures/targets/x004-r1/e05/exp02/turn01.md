```python
from itertools import permutations, product
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

# Item IDs are agent 1's zero-based true ranks. Column numbers in the
# hypothesis are one-based, so zero-based columns 1,3 come first.
def truths(w):
    columns = [*range(1, w, 2), *range(0, w, 2)]
    orders = [list(permutations((x, 2*w-1-x, 2*w+x))) for x in columns]
    return [sum(blocks, ()) for blocks in product(*orders)]

native = r'''
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <utility>
#include <vector>
using U = uint64_t;
using Key = std::pair<U,U>;
struct Hash {
    size_t operator()(Key s) const {
        U x = s.first ^ (s.second * 0x9e3779b97f4a7c15ULL);
        x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ULL;
        x ^= x >> 27; x *= 0x94d049bb133111ebULL;
        return x ^ (x >> 31);
    }
};
struct Search {
    int m, prefix[2][16]{}, split = -1;
    long long edges = 0, back = 0;
    std::unordered_map<Key,int,Hash> height;
    std::vector<Key> active;
    std::vector<int> moves, witness;
    unsigned rr(Key s) const {
        unsigned used = 0, first = 0;
        for (int t=0; t<m; ++t) {
            U &r = (t&1) ? s.second : s.first;
            unsigned bit;
            do { bit = 1u << (r & 15); r >>= 4; } while (used & bit);
            used |= bit;
            if (!(t&1)) first |= bit;
        }
        return first;
    }
    bool gain(int i, unsigned old, unsigned next) const {
        if (old == next) return false;
        unsigned plus = next & ~old, minus = old & ~next;
        if (i) std::swap(plus, minus); // agent 2 owns the complement
        for (int k=1; k<m; ++k)
            if (__builtin_popcount(plus & prefix[i][k]) >
                __builtin_popcount(minus & prefix[i][k])) return true;
        return false;
    }
    int visit(Key s, unsigned old) {
        auto [it, fresh] = height.emplace(s, -1);
        int &h = it->second; // element references survive unordered_map rehashes
        if (!fresh) {
            if (h >= 0) return h;
            ++back;
            if (split < 0) {
                split = std::find(active.begin(), active.end(), s) - active.begin();
                witness = moves;
            }
            return 0;
        }
        active.push_back(s);
        int longest = 0;
        for (int i=0; i<2; ++i) for (int j=0; j<m-1; ++j) {
            Key z = s;
            U &r = i ? z.second : z.first;
            U d = ((r >> (4*j)) ^ (r >> (4*j+4))) & 15;
            r ^= (d | (d << 4)) << (4*j);
            unsigned next = rr(z);
            if (!gain(i,old,next)) continue;
            ++edges;
            moves.push_back(i ? -(j+1) : j+1);
            longest = std::max(longest, 1 + visit(z,next));
            moves.pop_back();
        }
        active.pop_back();
        return h = longest;
    }
    void run(int n) {
        m = n;
        Key root{0,0};
        for (int k=0; k<m; ++k) {
            int g; std::cin >> g;
            root.first |= U(k) << (4*k);
            root.second |= U(g) << (4*k);
            prefix[0][k+1] = prefix[0][k] | (1 << k);
            prefix[1][k+1] = prefix[1][k] | (1 << g);
        }
        int h = visit(root,rr(root));
        std::cout << height.size() << ' ' << edges << ' ' << (back ? -1 : h)
                  << ' ' << back << ' ' << split;
        for (int x : witness) std::cout << ' ' << x;
        std::cout << '\n';
    }
};
int main() {
    std::ios::sync_with_stdio(false);
    int m;
    while (std::cin >> m) { Search s; s.run(m); }
}
'''

# Independent implementation with tuple reports and literal alternating picks.
def reference(b):
    m = len(b)
    truth = (tuple(range(m)), b)
    full = (1 << m) - 1
    def rr(s):
        free, first = full, 0
        for t in range(m):
            g = next(g for g in s[t % 2] if free & (1 << g))
            free ^= 1 << g
            if t % 2 == 0:
                first |= 1 << g
        return first
    memo, active, moves, witness = {}, [], [], []
    edges = back = 0
    split = -1
    def dfs(s, old):
        nonlocal edges, back, split, witness
        if s in memo:
            if memo[s] is None:
                back += 1
                if split == -1:
                    split, witness = active.index(s), moves[:]
                return 0
            return memo[s]
        memo[s] = None
        active.append(s)
        h = 0
        for i, r in enumerate(s):
            for j in range(m-1):
                q = r[:j] + (r[j+1], r[j]) + r[j+2:]
                z = (s[0], q) if i else (q, s[1])
                new = rr(z)
                if old == new:
                    continue
                delta = 0
                for g in truth[i][:-1]:
                    delta += (1-2*i) * (((new >> g) & 1) - ((old >> g) & 1))
                    if delta > 0:
                        break
                else:
                    continue
                edges += 1
                moves.append((1-2*i)*(j+1))
                h = max(h, 1+dfs(z, new))
                moves.pop()
        active.pop()
        memo[s] = h
        return h
    h = dfs(truth, rr(truth))
    return [len(memo), edges, -1 if back else h, back, split, *witness]

started = time.monotonic()
with tempfile.TemporaryDirectory() as tmp:
    cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    exe = str(Path(tmp) / "grid-search")
    if cc:
        subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=native, text=True, check=True)
    for w in (4, 5):
        cases = truths(w)
        assert len(set(cases)) == 6**w
        rows = []
        chunk = 108 if cc else 1
        for start in range(0, len(cases), chunk):
            block = cases[start:start+chunk]
            if cc:
                inp = "".join(f"{len(b)} " + " ".join(map(str,b)) + "\n" for b in block)
                p = subprocess.run([exe], input=inp, capture_output=True, text=True, check=True)
                out = [list(map(int, line.split())) for line in p.stdout.splitlines()]
                assert len(out) == len(block)
                for k, row in enumerate(out):
                    if start+k in (0, len(cases)//2, len(cases)-1):
                        assert row == reference(block[k]), (w, start+k, row)
            else:
                out = [reference(b) for b in block]
            rows.extend(out)
            if time.monotonic() - started > 270:
                break
        cyclic = [k for k, r in enumerate(rows) if r[3]]
        print(dict(width=w, completed=len(rows), total=len(cases),
                   vertices=sum(r[0] for r in rows), edges=sum(r[1] for r in rows),
                   longest_acyclic=max((r[2] for r in rows if r[2]>=0), default=None),
                   max_vertices_per_truth=max(r[0] for r in rows),
                   isolated_truths=sum(r[0]==1 for r in rows),
                   cyclic_truths=len(cyclic), dfs_back_edges=sum(r[3] for r in rows)),
              flush=True)
        for k in cyclic[:3]:
            _, _, _, _, split, *moves = rows[k]
            print("CANDIDATE: A=identity; B=", cases[k],
                  "prefix=", moves[:split], "loop=", moves[split:],
                  "(signed one-based cuts: positive A, negative B)", flush=True)
        if len(rows) < len(cases):
            break
```
