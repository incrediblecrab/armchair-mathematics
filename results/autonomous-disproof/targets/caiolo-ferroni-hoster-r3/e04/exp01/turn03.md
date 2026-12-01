```python
import ctypes as ct
import itertools as it
import math
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

import networkx as nx
import numpy as np
import sympy as sp

start = time.monotonic()
catalog = {
10: """IhEIHCPaG IYEIHCPaG IXEIICPaG ILEIHD@aG IxCIGKPaG IMEIHC`aG IIEIHEPi? IX_YICPaG IICMHIPi?""".split(),
12: """KhCKIC`CGOo` KYCKIC`CGOo` KXCKID@CGOo` KLOKIC`CGOo` KLCKIC`OGOo` KxCGICBCGOo` KMGKIC`CGOo` KMCKIC`GGOo` KIKKIC`CK?o` KIELAC`CGOo` KIEKIC`CGOs@ KICKIC`cHOO` KICKIC`CKOs_ KYCGYC`CK?o` KYECIC`CGO`` KYCKIC`CK?`` KYCKIC`CKO?b KQScIC`CGOo` KQKKIC`CI?o` KYCKGC`CIOog KLGKID@CGOo` KHcKID@CH?o` KX_GiD@CGOo` KXE?YD@CGOo` KXCGYD@CK?o` KXCKID@CK?`` KPKKID@CI?o` KXDKGD@CGOoH KXCKGL@CGOw@ KHOKm?`CGOo` KZ_GICBCGOo` KHCKm?`OGOo` KhKGICBCK?o` KUGIIC`CGOo` KMGIKC`CGOo` KMGGMCaCGOo` KMWCGK`CGOo` KEKKIC`GI?o` KQKKIC`CK?g` KICGMCacHOO` KICKIC`c?Ps_ KQKKIC`CM??b KLGKGL@CGOw@""".split()
}

# The quotient identifies precisely the two marked planes. A flat trace
# on either side is encoded by its span U before gluing. meet records
# U intersect plane; bad records t in plane such that U+<t> gains an
# unmarked column. The three nonzero t exhaust the binary plane.
def bits(k):
    while k:
        x = k & -k
        yield x.bit_length()-1
        k ^= x

def rank(cols):
    piv = {}
    for x in cols:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def ed(u,v):
    return (u,v) if u<v else (v,u)

def prepare(g,role):
    es = sorted(ed(u,v) for u,v in g.edges())
    ix = {e:i for i,e in enumerate(es)}
    if role == "G":
        cols = [((1<<u)^(1<<v))>>1 for u,v in es]
        triples = {tuple(sorted(ix[e] for e in it.combinations(s,2)))
                   for s in it.combinations(sorted(g),3)
                   if all(e in ix for e in it.combinations(s,2))}
    else:
        cols = [0]*len(es)
        for k,cy in enumerate(nx.cycle_basis(g)):
            for u,v in zip(cy,cy[1:]+cy[:1]):
                cols[ix[ed(u,v)]] |= 1<<k
        triples = {t for t in it.combinations(range(len(es)),3)
                   if cols[t[0]]^cols[t[1]]^cols[t[2]] == 0}
    assert len(set(cols)) == len(cols) and 0 not in cols
    autos = [tuple(ix[ed(p[u],p[v])] for u,v in es)
             for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
    marks = []
    while triples:
        t = min(triples)
        imgs = {tuple(p[i] for i in t) for p in autos}
        orb = {tuple(sorted(w)) for w in imgs}
        stab = tuple(sorted(tuple(t.index(i) for i in w)
                            for w in imgs if tuple(sorted(w)) == t))
        triples -= orb
        marks.append((t,stab,len(orb)))
    dim = rank(cols)
    assert dim == max(cols).bit_length()
    F = {(1<<len(es))-1}
    for h in range(1,1<<dim):
        z = sum(1<<i for i,c in enumerate(cols) if (h&c).bit_count()%2 == 0)
        F.update([f&z for f in F])
    F = sorted(F,key=lambda f:(f.bit_count(),f))
    R = [rank(cols[e] for e in bits(f)) for f in F]
    above = []
    join = []
    by_e = [sum(1<<i for i,f in enumerate(F) if f>>e&1)
            for e in range(len(es))]
    full = (1<<len(F))-1
    for i,f in enumerate(F):
        z = full
        for e in bits(f):
            z &= by_e[e]
        assert z&-z == 1<<i
        above.append(tuple(bits(z^(1<<i))))
        row = []
        for mask in by_e:
            k = z&mask
            row.append(F[(k&-k).bit_length()-1])
        join.append(row)
    for t,stab,orb in marks:
        m = sum(1<<e for e in t)
        trace = set()
        kept = []
        for i,f in enumerate(F):
            if (f&~m) not in trace:
                trace.add(f&~m)
                kept.append(i)
        assert kept[0]==0 and R[kept[-1]]==dim
        ids = [-1]*len(F)
        keys = {}
        rows = []
        upper = []
        for i in reversed(kept):
            f = F[i]
            meet = sum(1<<k for k,e in enumerate(t) if f>>e&1)
            bad = sum(1<<k for k,e in enumerate(t) if join[i][e]&~f&~m)
            assert meet in (0,1,2,4,7)
            counts = Counter(map(ids.__getitem__,above[i]))
            counts.pop(-1,None)
            pairs = tuple(sorted(counts.items()))
            key = R[i],meet,bad,pairs
            q = keys.get(key)
            if q is None:
                q = keys[key] = len(rows)
                rows.append([R[i],meet,bad,len(upper),len(pairs)])
                upper.extend(pairs)
            ids[i] = q
        assert ids[0] == len(rows)-1 and rows[0][0] == dim
        yield (t,stab,orb,np.array(rows,dtype=np.int32),
               np.array(upper,dtype=np.int32), es)

perms = tuple(it.permutations(range(3)))
@lru_cache(None)
def bijections(sa,sb):
    rem = set(perms)
    ans = []
    while rem:
        p = min(rem)
        rem -= {tuple(b[p[a[i]]] for i in range(3)) for a in sa for b in sb}
        ans.append(p)
    return tuple(ans)

# Write h_s=(-1)^c H*_{s,top}, c=corank(s). From AH*=T and
# palindromicity, for s<top and Q_s=sum_{F>s} h_F (including h_top=1):
# (1-x) h_s = x^c Q_s(1/x)-Q_s(x). A product zeta sum factors
# by the two marked pieces; invalid pairs have h=0. Only non-bottom
# h need storage, so eight coefficients suffice.
source = r"""
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
using P=std::array<int64_t,8>;
static inline void add(P& a,const P& b,int m){
    for(int k=0;k<8;++k) a[k]+=m*b[k];
}
extern "C" int solve(int na,const int*A,const int*EA,
                     int nb,const int*B,const int*EB,const int*p,int64_t*out){
    std::vector<P> H(na*nb),U(nb),W(nb);
    int map[8]={};
    for(int s=0;s<8;s++)for(int k=0;k<3;k++)map[s]|=((s>>p[k])&1)<<k;
    for(int i=0;i<na;i++){
        const int* a=A+5*i;
        std::fill(U.begin(),U.end(),P{});
        for(int e=a[3];e<a[3]+a[4];++e){
            const P* src=&H[EA[2*e]*nb]; int m=EA[2*e+1];
            for(int j=0;j<nb;j++)add(U[j],src[j],m);
        }
        for(int j=0;j<nb;j++){
            const int* b=B+5*j;
            W[j]=U[j];
            if((a[2]&map[b[1]]) || (a[1]&map[b[2]]))continue;
            int k=a[1]&map[b[1]],c=9-a[0]-b[0]+(k==7?2:k!=0);
            if(c<0 || c>9)return 1;
            P& h=H[i*nb+j];
            if(c==0){
                if(i||j)return 2;
                h[0]=1;
            }else{
                P q=U[j];
                for(int e=b[3];e<b[3]+b[4];++e)add(q,W[EB[2*e]],EB[2*e+1]);
                int64_t s=0,coef[9]={};
                for(int t=0;t<=(c-1)/2;t++){
                    s+=(c-t<8?q[c-t]:0)-q[t];
                    coef[t]=coef[c-1-t]=s;
                }
                if(c==9){
                    if(i!=na-1||j!=nb-1)return 3;
                    for(int t=0;t<9;t++)out[t]=-coef[t];
                    return 0;
                }
                for(int t=0;t<c;t++)h[t]=coef[t];
            }
            add(W[j],h,1);
        }
    }
    return 4;
}
"""
tmp = tempfile.TemporaryDirectory()
src = Path(tmp.name)/"solve.cpp"
lib = Path(tmp.name)/"solve.so"
src.write_text(source)
subprocess.run(["c++","-std=c++17","-O3","-shared","-fPIC",str(src),"-o",str(lib)],
               check=True)
solve = ct.CDLL(str(lib)).solve
ptr = np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
solve.argtypes = [ct.c_int,ptr,ptr,ct.c_int,ptr,ptr,ptr,
                  np.ctypeslib.ndpointer(dtype=np.int64,flags="C_CONTIGUOUS")]
solve.restype = ct.c_int
pa = {p:np.array(p,dtype=np.int32) for p in perms}
z = sp.Symbol("z")

def gamma(h):
    a = []
    for k in range(5):
        a.append(h[k]-sum(c*math.comb(8-2*i,k-i) for i,c in enumerate(a)))
    assert all(h[k]==sum(a[i]*math.comb(8-2*i,k-i) for i in range(5)
                         if i<=k<=8-i) for k in range(9))
    return tuple(a)

@lru_cache(None)
def certificate(a):
    f = sp.Poly.from_list(list(a[::-1]),z,domain=sp.QQ).sqf_part()
    st = f.sturm()
    def V(seq):
        s = [int(sp.sign(q)) for q in seq if q]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return f.degree(), V([p.LC()*(-1)**p.degree() for p in st]), V([p.TC() for p in st])

for v,n in ((6,10),(5,12)):
    gs = [g for g in nx.graph_atlas_g() if len(g)==v and
          nx.node_connectivity(g)>=3 and any(nx.triangles(g).values())]
    graphics = [(nx.to_graph6_bytes(g,header=False).decode().strip(),a)
                for g in gs for a in prepare(g,"G")]
    profile = Counter()
    polys = set()
    mix = Counter()
    best = None
    raw = blocks = 0
    for ji,jcode in enumerate(catalog[n]):
        jg = nx.from_graph6_bytes(jcode.encode())
        assert len(jg)==n and set(dict(jg.degree()).values())=={3}
        assert nx.node_connectivity(jg)>=3 and not nx.check_planarity(jg)[0]
        for tj,sb,ob,B,EB,ej in prepare(jg,"J"):
            for gcode,(tg,sa,oa,A,EA,eg) in graphics:
                raw += 6*oa*ob
                blocks += 1
                local = []
                for p in bijections(sa,sb):
                    h = np.zeros(9,dtype=np.int64)
                    assert solve(len(A),A,EA,len(B),B,EB,pa[p],h)==0
                    h = tuple(map(int,h))
                    a = gamma(h)
                    cert = certificate(a)
                    profile[cert] += 1
                    polys.add(a)
                    local.append((p,a))
                    if a[0]<=0 or cert[1]-cert[2]!=cert[0]:
                        print("CANDIDATE",eg,ej,tg,tj,p,h,a,cert,flush=True)
                        raise SystemExit
                nd = len(set(a for _,a in local))
                mix[len(local),nd] += 1
                if best is None or nd>best[0]:
                    best = nd,gcode,jcode,eg,ej,tg,tj,local
        if ji==0 or (ji+1)%5==0:
            print("progress",v,n,ji+1,"orbits",sum(profile.values()),
                  "elapsed",round(time.monotonic()-start,1),flush=True)
    expected = {10:(80556,2715),12:(71568,2066)}[n]
    assert (raw,sum(profile.values()))==expected
    print("CENSUS",v,n,"raw",raw,"marked pairs",blocks,"orbits",profile,
          "distinct polynomials",len(polys),"gluing orbit/distinct histogram",
          sorted(mix.items()),flush=True)
    print("MOST GLUING-SENSITIVE",best,flush=True)
    print("GAMMA COMPONENT RANGES",[(min(a[i] for a in polys),max(a[i] for a in polys))
                                    for i in range(5)],flush=True)
    grid = sorted({-Fraction(m,8)*Fraction(2)**e for e in range(-16,9)
                   for m in range(8,16)})
    runs = []
    for q in grid:
        sgn = set()
        w = [q.numerator**i*q.denominator**(4-i) for i in range(5)]
        for a in polys:
            y = sum(x*t for x,t in zip(a,w))
            sgn.add((y>0)-(y<0))
            if len(sgn)>1:
                break
        sign = next(iter(sgn)) if len(sgn)==1 else None
        if not runs or runs[-1][0]!=sign:
            runs.append([sign,q,q])
        else:
            runs[-1][2]=q
    print("COMMON SIGN GRID RUNS",[(s,str(l),str(r)) for s,l,r in runs],flush=True)
tmp.cleanup()
```
