```python
import hashlib
import itertools
import json
import math
import shutil
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from functools import cache
from pathlib import Path

import networkx as nx
import numpy as np

start = time.monotonic()
P = (1 << 61) - 1
N = 751_065_460
work = Path(tempfile.mkdtemp(prefix="tree27-", dir=".")).resolve()
exe = work / "enumerate"
print("Private work directory:", work, flush=True)

src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using W = __uint128_t;
constexpr U P = (U(1)<<61)-1;
U reduce61(W x) {
    U y=(U(x)&P)+(U(x>>61)&P)+U(x>>122);
    y=(y&P)+(y>>61);
    return y>=P ? y-P : y;
}
U power(U a,U b) {
    U v=1;
    while(b) {
        if(b&1) v=reduce61(W(v)*a);
        a=reduce61(W(a)*a); b>>=1;
    }
    return v;
}
U moment[28], seen=0;
struct Root { array<U,14> h{}; string code; };
struct Row { array<U,27> c{}; array<uint16_t,26> ids{}; };
vector<Root> roots;
int firstId[14], pastId[14], lo, hi;
vector<U> wanted;
FILE* out[128]{};
U buf[128][2048];
unsigned used[128]{};

void flushbin(int b) {
    if(!used[b]) return;
    if(!out[b]) out[b]=fopen(("b"+to_string(b)).c_str(),"wb");
    if(!out[b] || fwrite(buf[b],sizeof(U),used[b],out[b])!=used[b]) {
        perror("bucket write"); exit(2);
    }
    used[b]=0;
}
template<class Fn>
void partitions(int rem,int least,int cap,vector<int>& a,Fn& fn) {
    if(!rem) { fn(a); return; }
    for(int s=least;s<=min(rem,cap);++s) {
        a.push_back(s); partitions(rem-s,s,cap,a,fn); a.pop_back();
    }
}
U choices(const vector<int>& a,int l,int r) {
    U v=1;
    for(int i=l;i<r;) {
        int j=i+1,s=a[i];
        while(j<r && a[j]==s) ++j;
        U t=1,n=pastId[s]-firstId[s];
        for(int k=1;k<=j-i;++k) t=U(W(t)*(n+k-1)/k);
        v*=t; i=j;
    }
    return v;
}
vector<Row> forests(const vector<int>& a,int l,int r) {
    vector<Row> ans;
    ans.reserve(choices(a,l,r));
    auto rec=[&](auto&& self,int t,int deg,const Row& in)->void {
        if(t==r) { ans.push_back(in); return; }
        int s=a[t], bottom=(t>l && s==a[t-1]) ? in.ids[t-l-1] : firstId[s];
        Row next=in;
        for(int id=bottom;id<pastId[s];++id) {
            next.ids[t-l]=id;
            for(int k=0;k<=deg+s;++k) {
                W v=0;
                for(int j=max(0,k-deg);j<=min(s,k);++j)
                    v+=W(in.c[k-j])*roots[id].h[j];
                next.c[k]=reduce61(v);
            }
            self(self,t+1,deg+s,next);
        }
    };
    Row one{}; one.c[0]=1; rec(rec,l,0,one);
    assert(ans.size()==choices(a,l,r));
    return ans;
}
string encoding(const Row& a,int na,const Row& b,int nb) {
    vector<string> children;
    for(int i=0;i<na;++i) children.push_back(roots[a.ids[i]].code);
    for(int i=0;i<nb;++i) children.push_back(roots[b.ids[i]].code);
    sort(children.begin(),children.end());
    string s="("; for(const auto& t:children) s+=t; return s+")";
}
void catalogue(int cap) {
    const int expected[]={0,1,1,2,4,9,20,48,115,286,719,1842,4766,12486};
    for(int n=1;n<=cap;++n) {
        firstId[n]=roots.size();
        auto build=[&](const vector<int>& a) {
            for(const Row& r:forests(a,0,a.size())) {
                Root u; W v=0;
                for(int j=0;j<n;++j) {
                    v+=W(r.c[j])*moment[j+1];
                    u.h[j+1]=r.c[j] ? P-r.c[j] : 0;
                }
                u.h[0]=reduce61(v);
                u.code=encoding(r,a.size(),r,0);
                roots.push_back(std::move(u));
            }
        };
        vector<int> a; partitions(n-1,1,n-1,a,build);
        pastId[n]=roots.size();
        assert(pastId[n]-firstId[n]==expected[n]);
    }
    assert(roots.size()<65536);
}
struct Block {
    vector<Row> a,b;
    vector<U> x,y;
    vector<int> skip;
    int na,nb;
};
template<int D> void scan(const Block& v) {
    for(size_t i=0;i<v.a.size();++i) {
        const U* x=&v.x[i*D];
        size_t j=v.skip[i]; seen+=v.b.size()-j;
        const U* y=v.y.data()+j*D;
        for(;j<v.b.size();++j,y+=D) {
            W z=0;
            for(int k=0;k<D;++k) z+=W(x[k])*y[k];
            U h=reduce61(z); int b=h>>54;
            if(b<lo || b>=hi) continue;
            if(wanted.empty()) {
                buf[b][used[b]++]=h;
                if(used[b]==2048) flushbin(b);
            } else if(binary_search(wanted.begin(),wanted.end(),h)) {
                cout<<"HIT "<<h<<" "<<encoding(v.a[i],v.na,v.b[j],v.nb)<<"\n";
            }
        }
    }
}
template<int D=2> void dispatch(int d,const Block& v) {
    if(d==D) scan<D>(v);
    else if constexpr(D<14) dispatch<D+1>(d,v);
    else abort();
}
void profile(const vector<int>& a) {
    int k=a.size(), cut=1;
    U best=UINT64_MAX;
    for(int j=1;j<k;++j) {
        U cost=max(choices(a,0,j),choices(a,j,k));
        if(cost<best) { best=cost; cut=j; }
    }
    Block v;
    v.na=cut; v.nb=k-cut;
    v.a=forests(a,0,cut); v.b=forests(a,cut,k);
    bool boundary=a[cut-1]==a[cut];
    if(boundary) sort(v.b.begin(),v.b.end(),[](const Row& x,const Row& y) {
        return x.ids[0]<y.ids[0];
    });
    for(const Row& r:v.a) {
        auto it=v.b.begin();
        if(boundary) it=lower_bound(v.b.begin(),v.b.end(),r.ids[cut-1],
            [](const Row& x,int id){return x.ids[0]<id;});
        v.skip.push_back(it-v.b.begin());
    }
    int da=0,db=0;
    for(int j=0;j<k;++j) (j<cut ? da : db)+=a[j];
    int d=min(da,db)+1;
    auto pack=[&](const vector<Row>& rows,int deg,bool transform,vector<U>& outv) {
        outv.reserve(rows.size()*d);
        for(const Row& r:rows) for(int j=0;j<d;++j) {
            if(!transform) outv.push_back(r.c[j]);
            else {
                W h=0;
                for(int t=0;t<=deg;++t) h+=W(r.c[t])*moment[1+t+j];
                outv.push_back(reduce61(h));
            }
        }
    };
    pack(v.a,da,da>db,v.x); pack(v.b,db,da<=db,v.y);
    U before=seen; dispatch(d,v);
    assert(seen-before==choices(a,0,k));
}
int main(int argc,char** argv) {
    int n=stoi(argv[1]); lo=stoi(argv[2]); hi=stoi(argv[3]);
    for(int i=4;i<argc;++i) wanted.push_back(stoull(argv[i]));
    sort(wanted.begin(),wanted.end());
    for(int j=1;j<=n;++j) {
        U a=(1+P-power(3,j))%P; assert(a);
        moment[j]=power(a,P-2); assert(reduce61(W(a)*moment[j])==1);
    }
    catalogue(n/2);
    vector<int> a; partitions(n-1,1,n/2,a,profile);
    for(int b=lo;b<hi;++b) {
        flushbin(b); if(out[b] && fclose(out[b])!=0) { perror("bucket close"); return 2; }
    }
    cout<<"SEEN "<<seen<<"\n";
}
"""

cc = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
if not cc:
    raise RuntimeError("No local C++ compiler; use a NumPy arithmetic kernel instead.")
subprocess.run([cc, "-O3", "-std=c++17", "-x", "c++", "-", "-o", str(exe)],
               input=src, text=True, check=True, timeout=60)

def sweep(directory, n, lo, hi, targets=()):
    remaining = 275 - (time.monotonic() - start)
    if remaining <= 1:
        raise TimeoutError("per-run time budget")
    result = subprocess.run([str(exe), str(n), str(lo), str(hi), *map(str, targets)],
                            cwd=directory, text=True, stdout=subprocess.PIPE,
                            check=True, timeout=remaining)
    lines = result.stdout.splitlines()
    assert lines[-1] == f"SEEN {47 if n == 9 else N}", lines[-1:]
    return lines[:-1]

def readbin(directory, b):
    path = directory / f"b{b}"
    if not path.exists():
        return np.empty(0, dtype=np.uint64)
    assert path.stat().st_size % 8 == 0
    a = np.fromfile(path, dtype=np.uint64)
    path.unlink()
    a.sort()
    assert int(a[0]) >> 54 == int(a[-1]) >> 54 == b
    return a

mom = [None] + [pow(1 - 3**j, -1, P) for j in range(1, 28)]

def edge_oracle(g):
    edges = list(g.edges())
    ans = 0
    for mask in range(1 << len(edges)):
        parent = list(range(len(g)))
        def find(i):
            while parent[i] != i:
                i = parent[i]
            return i
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                parent[find(u)] = find(v)
        sizes = Counter(find(i) for i in range(len(g)))
        term = math.prod(mom[s] for s in sizes.values())
        ans += (-1)**mask.bit_count() * term
    return ans % P

with tempfile.TemporaryDirectory(dir=work) as tmp:
    directory = Path(tmp)
    sweep(directory, 9, 0, 128)
    actual = [int(x) for b in range(128) for x in readbin(directory, b)]
    assert actual == sorted(edge_oracle(g) for g in nx.nonisomorphic_trees(9))
print("Independent edge-subset check: all 47 order-9 residues matched.", flush=True)

path_values = [1]
for n in range(1, 28):
    path_values.append(sum((-1)**(j-1)*mom[j]*path_values[n-j]
                           for j in range(1, n+1)) % P)
checks = {
    "path": path_values[27],
    "star": sum((-1)**j * math.comb(26, j) * mom[j+1] * pow(mom[1], 26-j, P)
                for j in range(27)) % P
}
digest = hashlib.sha256()
ties = {}
total = 0
done = 0
pending = {}
progress = work / "progress.json"

def checkpoint():
    progress.write_text(json.dumps({"bins_completed": done, "trees": total,
                                    "q3_ties": ties, "prefix_sha256": digest.hexdigest()}))

try:
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        directory = Path(tmp)
        free = shutil.disk_usage(directory).free
        # A sweep uses at most half the available scratch and about 3 GB at most.
        step = min(64, int((free // 2) / (1.10 * 8 * N / 128)))
        if step < 1:
            raise RuntimeError("Insufficient scratch for a 1/128 residue bucket.")
        print("Residue buckets per sweep:", step, flush=True)
        for lo in range(0, 128, step):
            hi = min(128, lo + step)
            sweep(directory, 27, lo, hi)
            for b in range(lo, hi):
                a = readbin(directory, b)
                for name, value in checks.items():
                    if value >> 54 == b:
                        j = int(np.searchsorted(a, np.uint64(value)))
                        assert j < len(a) and int(a[j]) == value, name
                dup = a[1:][a[1:] == a[:-1]]
                for value, count in zip(*np.unique(dup, return_counts=True)):
                    ties[int(value)] = int(count) + 1
                digest.update(a.astype("<u8", copy=False))
                total += len(a)
                done = b + 1
                if time.monotonic() - start > 274 and done < 128:
                    raise TimeoutError("per-run time budget")
            checkpoint()
            print("Buckets [0,%d): %d trees; repeated residues: %s; %.1fs"
                  % (done, total, ties, time.monotonic()-start), flush=True)
        assert total == N
        print("GLOBAL", {"trees": total, "pairs": math.comb(total, 2),
              "distinct_q3": total - sum(c-1 for c in ties.values()),
              "tied_pairs_q3": sum(math.comb(c, 2) for c in ties.values()),
              "sorted_le64_sha256": digest.hexdigest(), "checks": checks}, flush=True)
        if ties:
            hits = defaultdict(list)
            lines = sweep(directory, 27, min(ties) >> 54, (max(ties) >> 54)+1, ties)
            for line in lines:
                tag, value, code = line.split()
                assert tag == "HIT"
                hits[int(value)].append(code)
            assert {h: len(set(v)) for h, v in hits.items()} == ties
            pending = dict(hits)
except (TimeoutError, subprocess.TimeoutExpired) as e:
    checkpoint()
    print("INCOMPLETE:", type(e).__name__, "completed residue buckets [0,%d)" % done,
          "trees", total, "q3 ties", ties, "engine and progress retained in", work,
          flush=True)
    pending = None

if pending is not None and done == 128:
    def parse(code):
        stack = []
        for c in code:
            if c == "(":
                stack.append([])
            else:
                t = tuple(stack.pop())
                if stack:
                    stack[-1].append(t)
        assert not stack and code.count("(") == code.count(")") == 27
        return t

    @cache
    def modular(t, q):
        v = [1]
        for u in t:
            h = modular(u, q)
            z = [0] * (len(v) + len(h) - 1)
            for i, x in enumerate(v):
                for j, y in enumerate(h):
                    z[i+j] += x*y
            v = [x % P for x in z]
        s = sum(x * pow(1-q**j, -1, P) for j, x in enumerate(v, 1)) % P
        return (s, *(-x % P for x in v))

    def exact_prefix(t):
        # Base 2^256 prevents carries: there are at most 352^27 assignments.
        bits, length = 256, 352
        mask = (1 << (bits*length)) - 1
        def rec(t):
            a = [1] * length
            for u in t:
                s, fixed = rec(u)
                a = [(x * (s-y)) & mask for x, y in zip(a, fixed)]
            a = [(x << (bits*c)) & mask for c, x in enumerate(a)]
            return sum(a) & mask, a
        packed = rec(t)[0]
        digit = (1 << bits) - 1
        return [(packed >> (bits*i)) & digit for i in range(length)]

    for residue, codes in pending.items():
        by_q2 = defaultdict(list)
        for code in codes:
            t = parse(code)
            assert modular(t, 3)[0] == residue
            q2 = modular(t, 2)[0]
            print("RETEST", residue, code, "q2", q2, flush=True)
            by_q2[q2].append((code, t))
        for group in by_q2.values():
            if len(group) < 2:
                continue
            certs = [(code, exact_prefix(t)) for code, t in group]
            for (a, x), (b, y) in itertools.combinations(certs, 2):
                if x != y:
                    k = next(i for i in range(352) if x[i] != y[i])
                    print("EXACT SPLIT", a, b, "weight", k, x[k], y[k], flush=True)
                else:
                    numerator = x.copy()
                    for j in range(1, 28):
                        for i in range(351, j-1, -1):
                            numerator[i] -= numerator[i-j]
                    print("CERTIFIED COUNTEREXAMPLE", a, b,
                          "common D27*S coefficients, ascending:", numerator, flush=True)
    print("COMPLETE", flush=True)
    progress.unlink()
    exe.unlink()
    work.rmdir()
```
