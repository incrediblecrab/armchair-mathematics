```python
import hashlib
import pathlib
import shutil
import subprocess
import tempfile
import time

import numpy as np

source = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint32_t;
using K = uint64_t;
using Table = unordered_map<K,U>;
using Pair = array<U,2>;
static K key(U a,U b) { return (K(a)<<32)|b; }

struct Builder {
    int n,k,m;
    vector<vector<Pair>> dag;
    vector<Table> global,local;
    vector<U> full;
    struct Node { int v; U l,h; };
    vector<Node> nodes;
    Table products,converted;
    int fixed[64];
    Builder(int N): n(N),k(n/2),m(n-k),dag(n+1),global(n+1),local(m),full(m+1) {
        for(auto &row:dag) row.push_back({0,0});
        full[0]=1;
        for(int r=1;r<=m;r++) full[r]=put(r,full[r-1],full[r-1]);
        fill(fixed,fixed+n,-1);
    }
    U put(int r,U l,U h) {
        if(!(l|h)) return 0;
        auto t=global[r].emplace(key(l,h),U(dag[r].size()));
        if(t.second) dag[r].push_back({l,h});
        return t.first->second;
    }
    U mk(int v,U l,U h) {
        if(l==h) return l;
        U sign=l&1; l^=sign; h^=sign;
        auto t=local[v].emplace(key(l,h),U(nodes.size()*2));
        if(t.second) nodes.push_back({v,l,h});
        return t.first->second^sign;
    }
    U both(U a,U b) {
        if(a==0 || b==0 || a==(b^1)) return 0;
        if(a==b || b==1) return a;
        if(a==1) return b;
        if(a>b) swap(a,b);
        K z=key(a,b);
        auto it=products.find(z);
        if(it!=products.end()) return it->second;
        Node A=nodes[a/2], B=nodes[b/2];
        int v=min(A.v,B.v);
        U l=both(A.v==v ? A.l^(a&1) : a, B.v==v ? B.l^(b&1) : b);
        U h=both(A.v==v ? A.h^(a&1) : a, B.v==v ? B.h^(b&1) : b);
        U ans=mk(v,l,h);
        products.emplace(z,ans);
        return ans;
    }
    // Predicate rk(x) >= rk(rot_j(x)), expressed in the unfixed word bits.
    U comparator(int j) {
        int x[64],pos[64],eq[64],mismatch[64],steps=0,p=0;
        copy(fixed,fixed+n,x);
        U ans=1;
        for(int i=0;i<n;i++) {
            int z=(i+j)%n, a=x[i], b=x[z];
            if(a>=0 && b>=0) {
                if(a!=b) { ans=p^a; break; }
                p^=a;
            } else {
                // min(j,n-j)<=k: on the equality branch at least one bit
                // is fixed by the initial prefix or an earlier comparison.
                assert(a>=0 || b>=0);
                int u=a<0 ? i:z, val=a<0 ? b:a;
                pos[steps]=u-k;
                eq[steps]=val;
                mismatch[steps++]=p^(a<0 ? (val^1):a);
                x[u]=val;
                p^=val;
            }
        }
        while(steps) {
            --steps;
            U literal=mk(pos[steps],0,1)^(1^eq[steps]);
            U other=mismatch[steps];
            ans=both(literal,ans^other)^other;
        }
        return ans;
    }
    // Convert the local word-bit BDD to an MSB-first half-rank DAG.
    U convert(U a,int v,int p) {
        if(a<=1) return a ? full[m-v]:0;
        K z=(K(a)<<8)|(v<<1)|p;
        auto it=converted.find(z);
        if(it!=converted.end()) return it->second;
        Node A=nodes[a/2];
        assert(A.v>=v);
        U l=a,h=a;
        if(A.v==v) { l=A.l^(a&1); h=A.h^(a&1); }
        U zero=convert(p?h:l,v+1,0);
        U one=convert(p?l:h,v+1,1);
        U ans=put(m-v,zero,one);
        converted.emplace(z,ans);
        return ans;
    }
    U build() {
        U lim=U(1)<<k;
        vector<U> roots(lim);
        unsigned kept=0;
        for(U P=0;P<lim;P++) {
            bool ok=true;
            for(int j=1;j<k;j++) {
                int len=k-j;
                U mask=(U(1)<<len)-1;
                U q=(P&mask)^(((P>>len)&1) ? mask:0);
                if(q>(P>>j)) { ok=false; break; }
            }
            if(!ok) continue;
            for(auto &t:local) t.clear();
            products.clear(); converted.clear(); nodes.clear();
            nodes.push_back({99,0,0});
            U w=P^(P>>1);
            for(int i=0;i<k;i++) fixed[i]=(w>>(k-1-i))&1;
            U a=1;
            for(int j=n-1;j && a;j--) a=both(a,comparator(j));
            roots[P]=convert(a,0,P&1);
            if(roots[P]) ++kept;
            if(n==41 && (P&65535)==65535)
                cout<<"prefix "<<P+1<<"/"<<lim<<" nonempty "<<kept<<endl;
        }
        for(int t=k;t;t--)
            for(U i=0;i<(U(1)<<(t-1));i++)
                roots[i]=put(n-t+1,roots[2*i],roots[2*i+1]);
        return roots[0];
    }
    void save(const char* path,U root) {
        ofstream f(path,ios::binary);
        auto wr=[&](U x){ f.write(reinterpret_cast<const char*>(&x),4); };
        wr(n); wr(root);
        for(int r=1;r<=n;r++) {
            wr(U(dag[r].size()));
            f.write(reinterpret_cast<const char*>(dag[r].data()),dag[r].size()*sizeof(Pair));
        }
        f.close();
        assert(f);
    }
};
int main(int argc,char** argv) {
    assert(argc==3 && sizeof(Pair)==8);
    Builder b(atoi(argv[1]));
    U root=b.build();
    b.save(argv[2],root);
}
"""

def read_dag(path):
    with open(path, "rb") as f:
        n, root = map(int, np.fromfile(f, np.uint32, 2))
        rows = [None]
        for _ in range(n):
            size = int(np.fromfile(f, np.uint32, 1)[0])
            rows.append(np.fromfile(f, np.uint32, 2*size).reshape(size, 2))
        assert not f.read(1)
    return n, root, rows

def invgray(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rots(x, n):
    return [((x << j) & ((1 << n)-1)) | (x >> (n-j)) for j in range(n)]

def examine(path):
    n, root, rows = read_dag(path)
    if n <= 17:
        t = np.arange(1 << n, dtype=np.int64)
        x = t ^ (t >> 1)
        expected = np.ones(t.shape, dtype=bool)
        q = np.full(t.shape, root, dtype=np.uint32)
        for j in range(n):
            y = ((x << j) & ((1 << n)-1)) | (x >> (n-j))
            shift = 1
            while shift < n:
                y ^= y >> shift
                shift *= 2
            expected &= t >= y
            r = n-j
            q = rows[r][q, (t >> (r-1)) & 1]
        assert np.array_equal(q != 0, expected)

    counts = [np.array([0, 1], dtype=np.int64)]
    lo, hi, failures, gaps, witness_a, witness_b = (
        np.zeros(2, dtype=np.int64) for _ in range(6)
    )
    for r, row in enumerate(rows[1:], 1):
        u, v = row.T
        base = 1 << (r-1)
        a, b = hi[u], base + lo[v]
        split = (u != 0) & (v != 0)
        d = a ^ b
        bad = split & ((d & (d+1)) != 0)
        right_bad = failures[v] != 0
        # Keep the last bad split in increasing order. The exempt pair,
        # if present, is the FIRST pair in increasing half-rank order.
        witness_a = np.where(right_bad, base+witness_a[v], np.where(bad, a, witness_a[u]))
        witness_b = np.where(right_bad, base+witness_b[v], np.where(bad, b, witness_b[u]))
        failures = failures[u] + failures[v] + bad
        gaps = gaps[u] + gaps[v] + (split & (b-a > 1))
        lo, hi = np.where(u != 0, lo[u], np.where(v != 0, b, 0)), np.where(v != 0, base+hi[v], a)
        counts.append(counts[-1][u] + counts[-1][v])

    def le(t):
        if t < 0:
            return 0
        q, total = root, 0
        for r in range(n, 0, -1):
            bit = (t >> (r-1)) & 1
            if bit:
                total += int(counts[r-1][rows[r][q, 0]])
            q = rows[r][q, bit]
        return total + int(q != 0)

    size = int(counts[-1][root])
    assert size == ((1 << n)-2)//n + 2
    assert (int(lo[root]), int(hi[root])) == (0, (1 << n)-1)
    exempt = invgray((1 << n)-1)
    assert le(0) == le(exempt-1) == 1 and le(exempt) == 2
    with open(path, "rb") as f:
        digest = hashlib.file_digest(f, "sha256").hexdigest()
    print("RESULT", dict(half_length=n, stored_nonzero_nodes=sum(len(t)-1 for t in rows[1:]),
          accepted=size, pairs=size-1, nonunit_gaps=int(gaps[root]), bad=int(failures[root]),
          nonexempt_bad=int(failures[root])-1, dag_sha256=digest), flush=True)

    assert int(failures[root]) >= 1
    a, b = int(witness_a[root]), int(witness_b[root])
    assert le(b)-le(b-1) == le(a)-le(a-1) == 1 and le(b-1)-le(a) == 0
    lifted = []
    for s in (b, a):
        w = s ^ (s >> 1)
        assert s == max(map(invgray, rots(w, n)))
        text = "".join("01" if bit == "1" else "11" for bit in f"{w:0{n}b}")
        W = int(text, 2)
        assert invgray(W) == min(map(invgray, rots(W, 2*n)))
        lifted.append(W)
        print("endpoint", dict(half_rank=s, half_word=f"{w:0{n}b}", lift=text,
                               first_rank=invgray(W)), flush=True)
    A, B = lifted
    print("bad split", dict(open_interval_maxima=le(b-1)-le(a), exempt=(b == exempt),
          displayed=(A ^ B).bit_count(),
          rotational=min((A ^ R).bit_count() for R in rots(B, 2*n))), flush=True)

with tempfile.TemporaryDirectory() as tmp:
    directory = pathlib.Path(tmp)
    cpp, exe, dag = (directory / name for name in ("max.cpp", "maxrank", "dag.bin"))
    cpp.write_text(source)
    compiler = shutil.which("g++") or shutil.which("clang++") or shutil.which("c++")
    assert compiler, "C++ compiler unavailable"
    subprocess.run([compiler, "-std=c++17", "-O3", str(cpp), "-o", str(exe)], check=True)
    for n in (11, 17, 31, 41):
        start = time.monotonic()
        subprocess.run([str(exe), str(n), str(dag)], check=True)
        examine(dag)
        print("elapsed", n, round(time.monotonic()-start, 2), flush=True)
```
