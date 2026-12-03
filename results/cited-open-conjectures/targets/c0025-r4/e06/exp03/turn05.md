```python
import base64
import time
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, prod
from pathlib import Path
from subprocess import run, TimeoutExpired
from tempfile import TemporaryDirectory
import numpy as np

start = time.monotonic()
n, H, G, D = 1782, 251596800, 448345497600, 218963130880
e = np.arange(n, dtype=np.int32)
M = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]], dtype=np.uint8)
V = np.array(list(product(range(4), repeat=6)), dtype=np.uint8)
w = 4**np.arange(5,-1,-1)
def canon(v):
    return np.minimum.reduce([M[t,v] @ w for t in (1,2,3)])
codes = np.unique(canon(V[1:]))
V = V[codes]
def perm(v):
    return np.searchsorted(codes,canon(v)).astype(np.int32)
P = [perm(V[:,[1,2,0,4,5,3]])]
for t in (1,2):
    v = V.copy()
    v[:,0] ^= M[t,V[:,1]]
    v[:,4] ^= M[t,V[:,3]]
    P.append(perm(v))
P.append(perm(V[:,[3,4,5,0,1,2]]))
v = V.copy()
v[:,0] ^= V[:,3]
v[:,4] ^= V[:,2]
v[:,5] ^= V[:,1]
P.append(perm(v))

packed = "L|Bx}%+MT$ESmU;@RT6J5Z=HV$OaftC`|oig?LpiWiqx+22s`r<{L1Gh?H2uZy`Vc0fkE7Oq%^wR(iCCC{{LRWY8TSuvRogJYN)cqmp#i1yr_9Ff)0mN`O!UOw_7@$S_HOWX>6B5eh*h4!EJpfG|rfH7Em7fC1u#1}d0Is(@2Bh5>>lqCpA}#fy@hgJG}(P62={n|lF(WhetK0pI{ART-!"
seed = np.flatnonzero(np.unpackbits(np.frombuffer(base64.b85decode(packed),dtype=np.uint8))[:1365])
def induced(seed,deg):
    rows = [np.sort(np.array(seed,dtype=np.int32))]
    ids = {rows[0].tobytes():0}
    out = [[] for _ in P]
    for row in rows:
        for g,col in zip(P,out):
            r = np.sort(g[row])
            k = r.tobytes()
            if k not in ids:
                assert len(rows) < deg
                ids[k] = len(rows)
                rows.append(r)
            col.append(ids[k])
    assert len(rows) == deg
    return np.array(out,dtype=np.int32)
A = induced(seed,416)
L = induced(perm(np.array([[a,0,0,0,b,0] for a,b in
                          [(1,t) for t in range(4)]+[(0,1)]],dtype=np.uint8)),1365)
Q = np.column_stack((np.zeros(5,dtype=np.int32),1+A,417+L))
def orbit(gs,base):
    pts = [base]
    seen = {base}
    for x in pts:
        for g in gs:
            y = int(g[x])
            if y not in seen:
                seen.add(y)
                pts.append(y)
    return np.array(pts,dtype=np.int32)
def transversal(gs,base):
    pts = [base]
    ix = {base:0}
    reps = [e]
    for j,x in enumerate(pts):
        for g in gs:
            y = int(g[x])
            if y not in ix:
                ix[y] = len(pts)
                pts.append(y)
                reps.append(g[reps[j]])
    return np.array(pts),np.array(reps),ix
def schreier(gs,pts,reps,ix,rng,samples):
    inv = np.empty_like(reps)
    inv[np.arange(len(reps))[:,None],reps] = e
    out = []
    for _ in range(samples):
        j = int(rng.integers(len(pts)))
        g = gs[int(rng.integers(len(gs)))]
        s = inv[ix[int(g[pts[j]])]][g[reps[j]]]
        if np.any(s != e):
            out.append(s)
    return out
adj = np.zeros((n,n),dtype=bool)
adj[0,1:417] = True
for base in (1,417):
    pts,reps,ix = transversal(Q,base)
    st = schreier(Q,pts,reps,ix,np.random.default_rng(base),32)
    seen = np.zeros(n,dtype=bool)
    oo = []
    for x in range(n):
        if not seen[x]:
            o = orbit(st,x)
            oo.append(o)
            seen[o] = True
    if base == 1:
        J,orbs = st,oo
        neighbors = np.concatenate([o for o in oo if o[0]==0 or len(o)==100
                                    or (o[0]>=417 and len(o)==315)])
    else:
        neighbors = np.concatenate([o for o in oo if
                                    (o[0]<417 and len(o)==96) or
                                    (o[0]>=417 and len(o)==320)])
    assert len(neighbors)==416
    for r in reps:
        adj[r[base],r[neighbors]] = True
assert np.array_equal(adj,adj.T) and not adj.diagonal().any()
for x in (0,1,417):
    assert np.array_equal(adj[:,adj[x]].sum(axis=1),
                          np.where(e==x,416,np.where(adj[x],100,96)))
def equivariant(o,u):
    images = np.zeros((n,len(u)),dtype=np.int32)
    images[o[0]] = u
    seen = {int(o[0])}
    todo = [int(o[0])]
    for x in todo:
        for g in J:
            y = int(g[x])
            if y not in seen:
                seen.add(y)
                todo.append(y)
                images[y] = g[images[x]]
    valid = np.arange(len(u))
    for g in J:
        valid = valid[np.all(images[np.ix_(g[o],valid)] ==
                             g[images[np.ix_(o,valid)]],axis=0)]
    return [images[o,k] for k in valid]
opts = []
for o in orbs:
    targets = [u for u in orbs if len(u)==len(o) and
               ((int(u[0])!=int(o[0]))==(len(o) in (1,315)))]
    assert len(targets)==1
    opts.append(equivariant(o,targets[0]))
edge = None
for choice in product(*opts):
    r = e.copy()
    for o,images in zip(orbs,choice):
        r[o] = images
    if np.array_equal(adj,adj[r[:,None],r]):
        edge = r
        break
assert edge is not None and edge[0]==1
print("Graph verified. Edge swap, orbit roots and images:",
      [(int(o[0]),int(edge[o[0]])) for o in orbs],flush=True)
S = np.concatenate([Q,np.array([edge[g[np.argsort(edge)]] for g in Q])])
pts,R0,ix0 = transversal(S,0)
assert len(pts)==n and all(np.array_equal(adj,adj[g[:,None],g]) for g in S)
# Aut(graph)=Suz:2. The two perfect G2(4)'s lie in Suz; their join
# is transitive and already contains its whole point stabilizer.
R0 = R0.astype(np.uint16)

# Discover words, but never estimate a class size by sampling. The key
# is invariant under graph conjugacy and the exact transporter below
# handles collisions, including possible nonconjugate inverses.
rng = np.random.default_rng(1782)
buckets = {}
for trial in range(3200):
    word = rng.integers(10,size=22)
    a = e
    for i in word:
        a = S[i][a]
    if np.any(a==e):
        continue
    powers = [e,a]
    p = a[a]
    while np.any(p!=e):
        powers.append(p)
        p = a[p]
    d = len(powers)
    assert d < 56
    lengths = np.full(n,d,dtype=np.int32)
    for i in range(d-1,0,-1):
        lengths[powers[i]==e] = i
    near = [adj[e,p].astype(np.uint64) for p in powers]
    word = ''.join(map(str,word.tolist()))
    for k in range(1,d):
        v = d//gcd(k,d)
        if np.any(powers[k]==e):
            continue
        ll = lengths//np.gcd(lengths,k)
        masks = ll.astype(np.uint64)<<np.uint64(d.bit_length()+v)
        for i in range(1,v):
            masks |= near[(i*k)%d]<<np.uint64(i)
        # Use a shift depending only on the power's own order.
        masks = (ll.astype(np.uint64)<<np.uint64(v)) | (masks % np.uint64(1<<v))
        kinds,inverse,freq = np.unique(masks,return_inverse=True,return_counts=True)
        key = (v,tuple(zip(kinds.tolist(),freq.tolist())))
        bucket = buckets.setdefault(key,[])
        if len(bucket)<12:
            x = int(np.argmin(freq[inverse]))
            r = R0[ix0[x]].astype(np.int32)
            g = np.argsort(r)[powers[k][r]].astype(np.int32)
            bucket.append((word,k,g,freq[inverse][r]))
print("Discovered graph-invariant buckets by order:",
      sorted(Counter(v for v,_ in buckets).items()),flush=True)

# Exact class centralizers in Suz (not Suz:2), and conjugacy tests.
# A stabilizer chain is adapted to powers of the base points. Every
# section is a word in the subgroup, and product of indices is checked.
def chain(g,rarity):
    for attempt in range(4):
        rng = np.random.default_rng(781+attempt)
        gs = list(Q)
        pinned = np.zeros(n,dtype=bool)
        x = 0
        while not pinned[x]:
            pinned[x] = True
            x = int(g[x])
        T = [(0,R0)]
        size = n
        while gs and size<G:
            moved = np.flatnonzero(np.any(np.array(gs)!=e,axis=0))
            if not len(moved):
                break
            forced = moved[pinned[moved]]
            base = int(forced[0] if len(forced) else moved[np.argmin(rarity[moved])])
            x = base
            while not pinned[x]:
                pinned[x] = True
                x = int(g[x])
            pts,r,ix = transversal(gs,base)
            size *= len(r)
            assert G%size==0
            T.append((base,r.astype(np.uint16)))
            if size<G:
                gs = schreier(gs,pts,r,ix,rng,40*(1+attempt))
        if size==G:
            return T
    raise AssertionError("incomplete chain")

cpp = r'''
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=1782;
using P=vector<uint16_t>;
ifstream in;
template<class T> void rd(T* ptr,size_t n){in.read((char*)ptr,n*sizeof(T));}
int integer(){int32_t a; rd(&a,1); return a;}
vector<uint8_t> adj(N*N);
vector<int> b,sel,im,prevb,ex;
vector<vector<P>> R;
vector<P> ay,hy;
P a(N),h(N);
vector<unsigned long long> ac,hc;
int depth;
inline int image(int x,int l){
    for(int j=l-1;j>=0;--j) x=R[j][sel[j]][x];
    return x;
}
void setup(const P& g,vector<P>& cycles,vector<unsigned long long>& color){
    cycles.assign(N,{}); color.resize(N);
    for(int x=0;x<N;++x){
        int y=x; unsigned long long m=0;
        do{
            if(adj[x*N+y]) m|=1ULL<<cycles[x].size();
            cycles[x].push_back(y); y=g[y];
        }while(y!=x);
        color[x]=m|(1ULL<<cycles[x].size());
    }
}
bool valid(int l,int v){
    if(ac[b[l]]!=hc[v]) return false;
    if(prevb[l]>=0 && v!=hy[im[prevb[l]]][ex[l]]) return false;
    for(int j=0;j<l;++j){
        auto& f=ay[b[j]]; auto& t=hy[im[j]];
        for(size_t i=0;i<f.size();++i)
            if(adj[b[l]*N+f[i]]!=adj[v*N+t[i]]) return false;
    }
    return true;
}
bool exists(int l){
    if(l==depth){
        for(int x=0;x<N;++x)
            if(image(a[x],l)!=h[image(x,l)]) return false;
        return true;
    }
    for(int k=0;k<(int)R[l].size();++k){
        int v=image(R[l][k][b[l]],l);
        if(!valid(l,v)) continue;
        sel[l]=k; im[l]=v;
        if(exists(l+1)) return true;
    }
    return false;
}
int main(int argc,char**argv){
    in.open(argv[1],ios::binary); in.exceptions(ios::failbit|ios::badbit);
    rd(adj.data(),adj.size()); rd(a.data(),N); depth=integer();
    R.resize(depth); sel.resize(depth); im.resize(depth);
    for(auto& lev:R){
        b.push_back(integer()); int z=integer(); lev.assign(z,P(N));
        for(auto& r:lev) rd(r.data(),N);
    }
    setup(a,ay,ac); prevb.assign(depth,-1); ex.resize(depth);
    for(int l=0;l<depth;++l) for(int j=0;j<l;++j){
        auto it=find(ay[b[j]].begin(),ay[b[j]].end(),b[l]);
        if(it!=ay[b[j]].end()){prevb[l]=j; ex[l]=it-ay[b[j]].begin(); break;}
    }
    h=a; hy=ay; hc=ac;
    uint64_t central=1;
    for(int l=0;l<depth;++l){
        for(int j=0;j<l;++j){sel[j]=0; im[j]=b[j];}
        int z=1; // identity section extends to the identity
        for(int k=1;k<(int)R[l].size();++k){
            int v=R[l][k][b[l]];
            if(!valid(l,v)) continue;
            sel[l]=k; im[l]=v;
            if(exists(l+1)) ++z;
        }
        central*=z;
    }
    cout<<central;
    int m=integer();
    for(int i=0;i<m;++i){
        rd(h.data(),N); setup(h,hy,hc);
        cout<<" "<<(exists(0)?1:0);
    }
    cout<<"\n";
}
'''
with TemporaryDirectory() as td:
    exe = str(Path(td)/"test")
    data = Path(td)/"test.bin"
    run(["g++","-x","c++","-O3","-std=c++17","-o",exe,"-"],
        input=cpp,text=True,check=True)
    total = 0
    rows = []
    for (order,key),bucket in sorted(buckets.items(),reverse=True):
        remaining = list(bucket)
        while remaining and time.monotonic()-start<261:
            word,k,a,rarity = remaining.pop(0)
            T = chain(a,rarity)
            assert prod(len(r) for _,r in T)==G
            with data.open("wb") as out:
                adj.tofile(out)
                a.astype(np.uint16).tofile(out)
                np.array([len(T)],np.int32).tofile(out)
                for base,r in T:
                    np.array([base,len(r)],np.int32).tofile(out)
                    r.tofile(out)
                np.array([len(remaining)],np.int32).tofile(out)
                for _,_,h,_ in remaining:
                    h.astype(np.uint16).tofile(out)
            try:
                result = run([exe,str(data)],check=True,capture_output=True,text=True,
                             timeout=max(1,min(22,270-(time.monotonic()-start))))
            except TimeoutExpired:
                print("Unresolved bucket of order",order,flush=True)
                break
            c,*fused = map(int,result.stdout.split())
            assert c%order==0 and G%c==0 and len(fused)==len(remaining)
            remaining = [z for z,f in zip(remaining,fused) if not f]
            rows.append((order,word,k,c,G//c))
            total += G//c
            print("class: order, word, exponent, |C|, size:",*rows[-1],flush=True)
            assert total<=D
    print("Certified class subtotal",total,"unaccounted derangements",D-total,flush=True)
    print("Per-order certified contributions:",
          [(o,sum(s for p,_,_,_,s in rows if p==o))
           for o in sorted({p for p,_,_,_,_ in rows})])
    print("Independent exact histogram result:",D,Fraction(D,G),325*D-89*G)
```
