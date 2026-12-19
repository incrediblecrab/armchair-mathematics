```python
import ctypes
import itertools
import math
import shutil
import struct
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Regenerate the census and consume it in the same run; nothing is read from /tmp
# belonging to a previous run.
start = time.monotonic()
source = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
using G=std::array<uint16_t,16>;
using C=std::array<int,16>;
using U=uint64_t;
static void canon(int n,const G &g,C c,int k,G &best) {
    for(;;) {
        C s{};
        for(int i=0;i<n;++i) {
            int b[3]={},h=0;
            for(unsigned x=g[i];x;x&=x-1) b[h++]=c[__builtin_ctz(x)];
            std::sort(b,b+3);
            s[i]=((((c[i]*16+b[0])*16+b[1])*16+b[2])*16+i);
        }
        std::sort(s.begin(),s.begin()+n);
        int q=0,last=-1;
        for(int j=0;j<n;++j) {
            int t=s[j]/16;
            if(t!=last) {++q;last=t;}
            c[s[j]%16]=q;
        }
        if(q==k) break;
        k=q;
    }
    if(k==n) {
        G b{};
        for(int i=0;i<n;++i) for(unsigned x=g[i];x;x&=x-1)
            b[c[i]-1]|=1u<<(c[__builtin_ctz(x)]-1);
        if(b<best) best=b;
        return;
    }
    C sizes{};
    for(int i=0;i<n;++i) ++sizes[c[i]];
    int t=0;
    for(int j=1;j<=k;++j)
        if(sizes[j]>1 && (!t || sizes[j]<sizes[t])) t=j;
    for(int i=0;i<n;++i) if(c[i]==t) {
        bool twin=false;
        for(int j=0;j<i;++j) if(c[j]==t &&
            !((g[i]^g[j]) & ~((1u<<i)|(1u<<j)))) {twin=true;break;}
        if(!twin) {C d=c;d[i]=k+1;canon(n,g,d,k+1,best);}
    }
}
extern "C" int children(int n,const char *in,char *out) {
    G g{};std::memcpy(g.data(),in,n*2);
    int h=0;
    for(int i=0;i<n;++i) if(__builtin_popcount(g[i])<3)
        for(int j=0;j<i;++j) if(__builtin_popcount(g[j])<3 &&
            !(g[i]&(1u<<j)) && !(g[i]&g[j])) {
            g[i]^=1u<<j;g[j]^=1u<<i;
            G best;best.fill(65535);C c;c.fill(1);
            canon(n,g,c,1,best);
            std::memcpy(out+h*n*2,best.data(),n*2);++h;
            g[i]^=1u<<j;g[j]^=1u<<i;
        }
    return h;
}
struct Solver {
    int tri[56],next[128][56],n,visits,cap,edge[16],pair[16],answer[16];
    U canonical[128]{},dis[56]{},overlap[56]{};
    Solver() {
        int k=0;
        for(int x=0;x<256;++x) if(__builtin_popcount(x)==3) tri[k++]=x;
        for(int i=0;i<56;++i) {
            for(int j=0;j<56;++j) {
                int c=__builtin_popcount(tri[i]&tri[j]);
                if(!c) dis[i]|=U(1)<<j;
                if(c==1 || c==2) overlap[i]|=U(1)<<j;
            }
            for(int b=0;b<128;++b) {
                int x=tri[i];
                if(!((~x & (x>>1)) & 127 & ~b)) canonical[b]|=U(1)<<i;
                next[b][i]=b|((x^(x>>1))&127);
            }
        }
    }
    bool search(int left,int b,const U *dom) {
        if(!left) return true;
        if(++visits>cap) return false;
        int v=-1,best=100,score=-1;
        for(int r=left;r;r&=r-1) {
            int u=__builtin_ctz(r),k=__builtin_popcountll(dom[u]&canonical[b]);
            if(!k) return false;
            if(k>best) continue;
            int s=32*__builtin_popcount(edge[u]&left)+2*__builtin_popcount(pair[u]&left);
            if(k<best || s>score) {v=u;best=k;score=s;}
        }
        left^=1<<v;
        for(U opts=dom[v]&canonical[b];opts && visits<=cap;opts&=opts-1) {
            int i=__builtin_ctzll(opts);
            U ds[16];std::memcpy(ds,dom,n*sizeof(U));
            for(int r=edge[v]&left;r;r&=r-1) ds[__builtin_ctz(r)]&=dis[i];
            for(int r=pair[v]&left;r;r&=r-1) ds[__builtin_ctz(r)]&=overlap[i];
            answer[v]=tri[i];
            if(search(left,next[b][i],ds)) return true;
        }
        return false;
    }
    int solve(int order,const uint16_t *g,unsigned char *out,int budget) {
        n=order;cap=budget;visits=0;
        int ports=0;
        U dom[16];
        for(int i=0;i<n;++i) {
            edge[i]=g[i];if(__builtin_popcount(edge[i])<3) ports|=1<<i;
            dom[i]=(U(1)<<56)-1;
        }
        for(int i=0;i<n;++i)
            pair[i]=(ports>>i&1)? (ports & ~(edge[i]|(1<<i))) : 0;
        if(search((1<<n)-1,0,dom)) {
            for(int i=0;i<n;++i) out[i]=answer[i];
            return 1;
        }
        return visits>cap ? 0 : -1;
    }
};
extern "C" void batch(int n,int count,const uint16_t *g,unsigned char *out,
                       signed char *status,int budget) {
    static Solver s;
    for(int i=0;i<count;++i) status[i]=s.solve(n,g+i*n,out+i*n,budget);
}
'''

def as_graph(adj):
    g = nx.Graph()
    g.add_nodes_from(range(len(adj)))
    g.add_edges_from((u, v) for u, row in enumerate(adj)
                     for v in range(u) if (row >> v) & 1)
    return g

def census(n, children):
    fmt = struct.Struct("=" + "H"*n)
    curr = {fmt.pack(*(sum(1 << v for v in T[u]) for u in range(n)))
            for T in nx.nonisomorphic_trees(n) if max(d for _, d in T.degree) <= 3}
    buf = ctypes.create_string_buffer(fmt.size * math.comb(n, 2))
    m = n-1
    while curr:
        yield m, np.frombuffer(b"".join(sorted(curr)), dtype=np.uint16).reshape(-1, n)
        cand = set()
        for raw in curr:
            k = children(n, raw, buf)
            chunk = buf.raw[:k*fmt.size]
            cand.update(chunk[i:i+fmt.size] for i in range(0, len(chunk), fmt.size))
        m += 1
        curr = cand if m <= n+2 else {
            raw for raw in cand if nx.check_planarity(as_graph(fmt.unpack(raw)))[0]}

def lp(adj):
    n = len(adj)
    masks = [0]
    for v, nb in enumerate(adj):
        masks += [s | (1 << v) for s in masks if not s & nb]
    M = np.array(masks)
    V = ((M[None, :] >> np.arange(n)[:, None]) & 1).astype(np.int8)
    ports = [u for u in range(n) if adj[u].bit_count() < 3]
    pairs = [(u, v) for u, v in itertools.combinations(ports, 2) if not adj[u] & (1 << v)]
    J = np.array([V[u]*V[v] for u, v in pairs], dtype=np.int8).reshape(len(pairs), -1) if pairs else np.empty((0,len(M)),dtype=np.int8)
    E = np.vstack((np.ones(len(M), dtype=np.int8), V))
    r = linprog(np.zeros(len(M)), A_eq=E, b_eq=[8]+[3]*n,
                A_ub=np.vstack((-J, J)) if pairs else None,
                b_ub=[-1]*len(pairs)+[2]*len(pairs) if pairs else None, method="highs-ds")
    if not r.success:
        return "LP-status-"+str(r.status), None
    ix = np.flatnonzero(r.x > 1e-10)
    for bound in (1000, 1000000, 1000000000):
        masses = [Fraction(float(r.x[i])).limit_denominator(bound) for i in ix]
        D = math.lcm(*(x.denominator for x in masses))
        w = np.array([x.numerator*(D//x.denominator) for x in masses], dtype=object)
        if (all(z > 0 for z in w) and sum(w) == 8*D
                and all(z == 3*D for z in V[:, ix] @ w)
                and all(D <= z <= 2*D for z in J[:, ix] @ w)):
            assert all(not (adj[v] & masks[i]) for i in ix for v in range(n) if masks[i] >> v & 1)
            return "rational", (8*D, [(masks[i],int(z)) for i,z in zip(ix,w)])
    return "reconstruction-needed", None

pop = np.array([i.bit_count() for i in range(1 << 14)], dtype=np.uint8)
pending = []
totals = Counter()
with tempfile.TemporaryDirectory(prefix="endpoint-joint-") as dirname:
    work = Path(dirname)
    cpp, so = work/"check.cpp", work/"check.so"
    cpp.write_text(source)
    subprocess.run([shutil.which("c++"), "-O3", "-std=c++14", "-shared", "-fPIC",
                    str(cpp), "-o", str(so)], check=True)
    lib = ctypes.CDLL(str(so))
    lib.children.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]
    lib.children.restype = ctypes.c_int
    lib.batch.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                          ctypes.c_void_p, ctypes.c_int]
    lib.batch.restype = None
    for n, expected in ((13,21311),(14,75345)):
        count = 0
        example = None
        for m,g in census(n, lib.children):
            count += len(g)
            out = np.zeros(g.shape,dtype=np.uint8)
            status = np.zeros(len(g),dtype=np.int8)
            lib.batch(n,len(g),g.ctypes.data,out.ctypes.data,status.ctypes.data,3500)
            ok = status == 1
            assert np.all(pop[out[ok]] == 3)
            deg = pop[g]
            npairs = np.zeros(len(g), dtype=int)
            for u in range(n):
                for v in range(u):
                    adj = ((g[:,u] >> v) & 1).astype(bool)
                    joint = pop[out[:,u] & out[:,v]]
                    wanted = ~adj & (deg[:,u]<3) & (deg[:,v]<3)
                    assert not np.any(ok & adj & (joint != 0))
                    assert not np.any(ok & wanted & ((joint<1) | (joint>2)))
                    npairs += wanted
            totals[n,"eight"] += int(ok.sum())
            for j in np.flatnonzero(~ok):
                pending.append((int(status[j]),n,m,int(j),tuple(g[j].tolist())))
            choices = np.flatnonzero(ok & (npairs >= 3))
            if len(choices):
                j = int(choices[np.argmax(npairs[choices])])
                example = (m,int(npairs[j]),list(as_graph(g[j].tolist()).edges),out[j].tolist())
            print("n,m,classes,eight-certified,budget-misses,exhaustive-eight-misses:",
                  n,m,len(g),int(ok.sum()),int((status==0).sum()),int((status==-1).sum()),flush=True)
        assert count == expected
        print("Eight-row example (edges count, constrained pairs, edge list,"
              " color mask per vertex):",example,flush=True)

print("Pending LP count:",len(pending),"elapsed",round(time.monotonic()-start,1),flush=True)
by_layer = Counter()
flags = 0
rational_example = {}
for k,(eight_status,n,m,j,adj) in enumerate(sorted(pending)):
    if time.monotonic()-start > 280:
        print("Time stop, unprocessed:",len(pending)-k, "next key:",(eight_status,n,m,j),flush=True)
        break
    status, law = lp(adj)
    totals[n,status] += 1
    by_layer[n,m,status] += 1
    if status != "rational":
        flags += 1
        if flags <= 25:
            print("FOLLOW UP",status,n,m,j,"adjacency masks",adj,flush=True)
    elif n not in rational_example or law[0] < rational_example[n][0]:
        rational_example[n] = (law[0],n,m,j,adj,law[1])
    if (k+1)%2000 == 0:
        print("LP progress",k+1,dict(totals),"elapsed",round(time.monotonic()-start,1),flush=True)
print("Totals:",dict(totals),"LP layer counts:",dict(sorted(by_layer.items())),flush=True)
print("LP examples (denominator,n,m,layer index,adjacency masks,"
      " (independent mask,numerator) list):",rational_example,flush=True)
```
