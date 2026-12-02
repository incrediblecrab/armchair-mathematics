```python
import shutil
import subprocess
import tempfile
from pathlib import Path
from collections import defaultdict

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <deque>
#include <iostream>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;

using V = array<int,4>;
constexpr int N = 20;  // length of the minimal representative; append cd
const V base{1,1,0,0}, bottom{3,3,-1,-1};

V step(V v, int i) {
    auto [a,b,c,d] = v;
    switch(i) {
        case 0: return {-a,b+a,c+a,d+a};
        case 1: return {a+b,-b,c+b,d+b};
        case 2: return {a+c,b+c,-c,d};
        default:return {a+d,b+d,c,-d};
    }
}
struct Hash {
    size_t operator()(const V& v) const {
        uint64_t h=0;
        for(int a:v) h=(h ^ uint32_t(a))*0x9e3779b185ebca87ULL;
        return h^(h>>31);
    }
};
struct Node {
    V cos,full;
    array<unsigned char,N> word{};
    int n=0,sw=-1;
    bool fixedTop=false;
    vector<int> down;
};
deque<Node> nodes;
unordered_map<V,int,Hash> ids;

// cos = p(1,1,0,0) identifies p W_J; full = p cd(rho) identifies its maximum.
int intern(V cos) {
    auto it=ids.find(cos);
    if(it!=ids.end()) return it->second;
    int id=nodes.size();
    ids.emplace(cos,id);
    nodes.emplace_back();
    Node& u=nodes.back();
    u.cos=cos;
    V v=cos;
    for(;;) {
        int i=0;
        while(i<4 && v[i]>=0) ++i;
        if(i==4) break;
        assert(u.n<N);
        u.word[u.n++]=i;
        v=step(v,i);
    }
    assert(v==base);
    v=bottom;
    for(int k=u.n-1;k>=0;--k) v=step(v,u.word[k]);
    u.full=v;
    return id;
}
string word(int id) {
    string s;
    const auto& u=nodes[id];
    for(int i=0;i<u.n;++i) s+="abcd"[u.word[i]];
    return s+"cd";
}
struct Row {
    int stamp=-1,degree=0,above=-1,jump=100,eligible=0;
    bool lost=false;
};
struct Stats {
    int64_t pairs=0,zero=0,need=0,unique=0,lost=0,bad=0;
    array<int64_t,N+1> jumps{};
};
int main() {
    array<vector<int>,N+1> tops;
    tops[0].push_back(intern(base));
    nodes[0].fixedTop=true;
    for(int k=0;k<=N;++k) for(int w:tops[k]) {
        V v=nodes[w].cos;
        assert(v[2]==v[3]);
        for(int i=0;i<3;++i) {
            int cost=(i==2 ? 2 : 1);
            if(k+cost>N || v[i]<=0) continue;
            V h=step(v,i);
            if(i==2) h=step(h,3);
            int y=intern(h);
            assert(nodes[y].n==k+cost);
            if(!nodes[y].fixedTop) {
                nodes[y].fixedTop=true;
                tops[k+cost].push_back(y);
            }
        }
    }
    // Close all tops under projected downward reflections. Deleting either
    // of the final cd stays in the same coset; delete every position of p.
    for(int y=0;y<(int)nodes.size();++y) {
        auto& u=nodes[y];
        array<V,N+1> cos,full;
        cos[u.n]=base;
        full[u.n]=bottom;
        for(int j=u.n-1;j>=0;--j) {
            cos[j]=step(cos[j+1],u.word[j]);
            full[j]=step(full[j+1],u.word[j]);
        }
        assert(cos[0]==u.cos && full[0]==u.full);
        u.down.reserve(u.n);
        for(int j=0;j<u.n;++j) {
            V c=cos[j+1],f=full[j+1];
            for(int i=j-1;i>=0;--i) {
                c=step(c,u.word[i]);
                f=step(f,u.word[i]);
            }
            int x=intern(c);
            assert(nodes[x].n<u.n);
            u.down.push_back(2*x + (f==nodes[x].full));
        }
        sort(u.down.begin(),u.down.end());
        for(int j=1;j<u.n;++j) assert(u.down[j]/2!=u.down[j-1]/2);
    }
    for(auto& u:nodes) {
        V v=u.cos;
        swap(v[2],v[3]);
        u.sw=ids.at(v);
    }

    vector<Row> row(nodes.size());
    Stats stats[2];
    tuple<int,int,int,int> best{-1,-1,-1,-100};
    int sampleW=-1,sampleX=-1,sampleZ=-1;
    int ntops=0,topsWithNeed=0;
    for(int k=0;k<=N;++k) {
        int64_t start=stats[1].need;
        for(int w:tops[k]) {
            ++ntops;
            auto before=stats[1].need;
            array<vector<int>,N+1> rank;
            auto touch=[&](int x) {
                auto& r=row[x];
                if(r.stamp==w) return;
                r=Row{};
                r.stamp=w;
                r.degree=nodes[x].n+2;
                rank[nodes[x].n].push_back(x);
            };
            touch(w);
            for(int j=k;j>=0;--j) for(int y:rank[j]) {
                const auto& v=nodes[y];
                const auto& r=row[y];
                bool pos=r.degree>k+2;
                assert(r.degree>=k+2);
                const auto& twin=row[v.sw];
                assert(twin.stamp==w && twin.degree==r.degree);
                assert((twin.above<0)==(r.above<0));
                assert(twin.jump==r.jump && twin.eligible==r.eligible && twin.lost==r.lost);
                if(!pos && (r.eligible || r.lost)) assert(r.above>=0);

                if(v.cos[2]<=v.cos[3]) {
                    bool nonfixed=v.cos[2]!=v.cos[3];
                    Stats& s=stats[nonfixed];
                    ++s.pairs;
                    if(!pos) {
                        ++s.zero;
                        if(r.above>=0) {
                            ++s.need;
                            s.lost+=r.lost;
                            s.unique+=(r.eligible==1);
                            if(r.eligible) {
                                ++s.jumps[r.jump];
                                auto score=make_tuple(r.jump,int(r.eligible==1),int(r.lost),-k);
                                if(nonfixed && score>best) {
                                    best=score; sampleW=w; sampleX=y; sampleZ=r.above;
                                }
                            } else {
                                ++s.bad;
                                if(nonfixed)
                                    cout<<"BAD "<<word(w)<<" "<<word(y)<<" "<<word(r.above)<<"\n";
                            }
                        }
                    }
                }
                int ancestor=pos ? y : r.above;
                for(int e:v.down) {
                    int x=e/2;
                    touch(x);
                    auto& b=row[x];
                    ++b.degree;
                    int jump=j-nodes[x].n;
                    // Independent positivity test: descend only along covers.
                    // Maximal parabolic representatives form a graded Bruhat poset.
                    if(jump==1 && ancestor>=0) b.above=ancestor;
                    if(pos) {
                        if(e&1) {
                            ++b.eligible;
                            b.jump=min(b.jump,jump);
                        } else b.lost=true;
                    }
                }
            }
            topsWithNeed+=stats[1].need>before;
        }
        if(stats[1].need!=start)
            cout<<"length "<<k+2<<" nonfixed_orbits_needing_witness "<<stats[1].need-start<<"\n";
    }
    cout<<"fixed_tops "<<ntops<<" distinct_maxima_in_union "<<nodes.size()
        <<" tops_with_nonfixed_need "<<topsWithNeed<<"\n";
    for(int i=0;i<2;++i) {
        auto& s=stats[i];
        cout<<(i?"nonfixed_swap_orbits":"fixed_sources")
            <<" pairs "<<s.pairs<<" zero "<<s.zero<<" zero_with_positive_above "<<s.need
            <<" with_unique_eligible_positive "<<s.unique<<" with_ineligible_positive "<<s.lost
            <<" failures "<<s.bad<<"\n";
        cout<<"shortest_eligible_positive_jump";
        for(int j=1;j<=N;++j) if(s.jumps[j]) cout<<" "<<j<<":"<<s.jumps[j];
        cout<<"\n";
    }
    if(sampleW>=0)
        cout<<"SAMPLE "<<word(sampleW)<<" "<<word(sampleX)<<" "<<word(sampleZ)<<"\n";
}
"""

compiler = next((p for name in ("g++", "clang++", "c++") if (p := shutil.which(name))), None)
if compiler is None:
    print("NO_CXX")
else:
    with tempfile.TemporaryDirectory() as td:
        exe = str(Path(td) / "search")
        subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                       input=src, text=True, check=True)
        run = subprocess.run([exe], capture_output=True, text=True)
    print(run.stderr, end="")
    run.check_returncode()

    cases = defaultdict(list)
    for line in run.stdout.splitlines():
        if line.startswith(("BAD ", "SAMPLE ")):
            kind, w, x, z = line.split()
            cases[w].append((kind, x, z))
        else:
            print(line)

    # Direct full-ideal verification, using explicit left reflection labels.
    rho = (1, 1, 1, 1)
    adjacent = ((1, 2, 3), (0, 2, 3), (0, 1), (0, 1))
    unit = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))

    def step(v, i):
        a, b, c, d = v
        if i == 0: return -a, b+a, c+a, d+a
        if i == 1: return a+b, -b, c+b, d+b
        if i == 2: return a+c, b+c, -c, d
        return a+d, b+d, c, -d

    def act(s):
        v = rho
        for i in reversed(s):
            v = step(v, i)
        return v

    def letters(s):
        return tuple("abcd".index(ch) for ch in s)

    def text(s):
        return "".join("abcd"[i] for i in s)

    def reduced(v):
        s = []
        while v != rho:
            i = next(i for i, t in enumerate(v) if t < 0)
            s.append(i)
            v = step(v, i)
        return tuple(s)

    def positions(v, s):
        used = []
        for j, i in enumerate(s, 1):
            if v[i] < 0:
                used.append(j)
                v = step(v, i)
        assert v == rho
        return used

    for ws, group in cases.items():
        w = letters(ws)
        ideal = {rho}
        for i in reversed(w):
            ideal |= {step(v, i) for v in ideal}
        words = {v: reduced(v) for v in ideal}
        assert len(words[act(w)]) == len(w)
        roots = set()
        for s in words.values():
            cols = list(unit)
            for i in s:
                b = cols[i]
                roots.add(b)
                for j in adjacent[i]:
                    cols[j] = tuple(x+y for x, y in zip(cols[j], b))
                cols[i] = tuple(-x for x in b)
        labels = [(b, tuple(2*b[i] - sum(b[j] for j in adjacent[i]) for i in range(4)))
                  for b in sorted(roots)]

        def neighbors(v):
            for b, ab in labels:
                h = sum(x*y for x, y in zip(b, v))
                u = tuple(x-h*y for x, y in zip(v, ab))
                if u in ideal:
                    yield b, u

        def maximal(v):
            s = words[v]
            return all(len(words[act(s+(i,))]) < len(s) for i in (2, 3))

        for kind, xs, zs in group:
            x, z = map(lambda s: act(letters(s)), (xs, zs))
            assert maximal(x) and maximal(z) and maximal(act(w))
            assert act(tuple(i if i<2 else 5-i for i in w)) == act(w)
            assert act(tuple(i if i<2 else 5-i for i in letters(xs))) != x
            dx, dz = (sum(1 for _ in neighbors(v)) for v in (x, z))
            assert dx == len(w) < dz
            endpoints = []
            for root, u in neighbors(x):
                s = words[u]
                if len(s) > len(words[x]) and maximal(u):
                    name = text(words[act(s+(2, 3))]) + "cd"
                    assert act(letters(name)) == u
                    endpoints.append((len(s)-len(words[x]), name,
                                      sum(1 for _ in neighbors(u)), root))
            assert (kind == "BAD") == all(d == len(w) for _, _, d, _ in endpoints)
            print(kind, "w", ws, "x", xs, "z", zs, "length(w)", len(w),
                  "d(x)", dx, "d(z)", dz, "full_ideal_size", len(ideal),
                  "distinct_reflection_labels", len(roots))
            print("positions x in z:", positions(x, letters(zs)),
                  "positions z in w:", positions(z, w))
            print("all eligible endpoints (jump,word,degree,left_root):", sorted(endpoints))
```
