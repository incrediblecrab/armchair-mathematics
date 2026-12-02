```python
import ctypes as ct
import itertools as it
import math
import subprocess
import tempfile
from pathlib import Path

import networkx as nx
import numpy as np
import sympy as sp

# Independent check: work on the full nine-dimensional representation.
# Do not use marked-piece profiles, AH*=T, or assumed palindromicity.
cases = [
    ("EzNG", "IYEIHCPaG", (0,1,3), (0,1,2), [
        ((0,1,2), (1902,347201,4732190,9372880,1568211)),
        ((0,2,1), (1938,353520,4810092,9513982,1590110)),
        ((1,0,2), (1950,356037,4844630,9582492,1601486)),
        ((1,2,0), (1914,350633,4781560,9473071,1585233)),
        ((2,0,1), (1962,357724,4862859,9611545,1605516)),
        ((2,1,0), (1890,346001,4721887,9361022,1567364)),
    ]),
    ("Dl{", "KYCKIC`CGOo`", (0,2,4), (0,1,2), [
        ((0,1,2), (2526,441771,5891806,11488566,1897944)),
        ((1,0,2), (2406,422323,5658849,11077179,1835822)),
        ((2,0,1), (2490,436403,5829070,11379817,1881820)),
    ]),
]

def edges(g):
    return sorted(tuple(sorted(e)) for e in g.edges())

def dualcols(jg):
    es = edges(jg)
    ix = {e:i for i,e in enumerate(es)}
    tree = nx.Graph()
    tree.add_nodes_from(sorted(jg))
    chords = []
    for u,v in es:
        if nx.has_path(tree,u,v):
            chords.append((u,v))
        else:
            tree.add_edge(u,v)
    cols = [0]*len(es)
    for k,(u,v) in enumerate(chords):
        path = nx.shortest_path(tree,u,v) + [u]
        for a,b in zip(path,path[1:]):
            cols[ix[tuple(sorted((a,b)))]] |= 1<<k
    return cols

def adapt(cols, mark, start):
    u,v,w = (cols[i] for i in mark)
    assert u^v == w and len({0,u,v,w}) == 4
    lookup = {0:0,u:1,v:2,w:3}
    for c in cols:
        if c not in lookup:
            lookup.update({x^c:y^(1<<start) for x,y in lookup.items()})
            start += 1
    return [lookup[c] for i,c in enumerate(cols) if i not in mark], start

def flat_data(cols):
    assert len(set(cols)) == len(cols) and 0 not in cols
    full = (1<<len(cols))-1
    F = {full}
    for h in range(1,512):
        k = sum(1<<i for i,c in enumerate(cols) if (h&c).bit_count()%2==0)
        F.update([f&k for f in F])
    F = sorted(F,key=lambda f:(f.bit_count(),f))
    R = []
    for f in F:
        piv = [0]*9
        while f:
            j = (f&-f).bit_length()-1
            f &= f-1
            x = cols[j]
            while x:
                k = x.bit_length()-1
                if not piv[k]:
                    piv[k] = x
                    break
                x ^= piv[k]
        R.append(sum(bool(y) for y in piv))
    assert R[0]==0 and R[-1]==9
    return np.array(F,np.int32), np.array(R,np.int32)

# For fixed s, bin[t][i] accumulates mu(s,w) over strict w<t with
# rk(w)-rk(s)=i. Its negative sum is mu(s,t). If j=rk(t)-rk(s),
# then [x^k] Kbar_st = (-1)^(j+1) sum_{i<=k} bin[t][i] for k<j,
# by polynomial division of the sign-twisted reverse characteristic
# polynomial by x-1. Accumulate H_{0s} Kbar_st into H_{0t}.
src = r"""
#include <vector>
#include <array>
#include <cstdint>
#include <algorithm>
using P=std::array<int64_t,10>;
extern "C" int64_t direct(int n,const int* F,const int* R,int64_t* out){
    std::vector<std::vector<int>> upper(n);
    int64_t intervals=n;
    for(int s=0;s<n;s++){
        for(int t=s+1;t<n;t++) if((F[s]&F[t])==F[s]) upper[s].push_back(t);
        intervals+=upper[s].size();
    }
    std::vector<P> H(n),bin(n);
    H[0][0]=1;
    for(int s=0;s<n-1;s++){
        for(int t:upper[s]) bin[t][0]=1;
        for(int t:upper[s]){
            int j=R[t]-R[s];
            int64_t partial=0;
            for(int k=0;k<j;k++){
                partial+=bin[t][k];
                int64_t c=(j%2==1)?partial:-partial;
                for(int l=0;l<=std::max(0,R[s]-1);l++) H[t][k+l]+=c*H[s][l];
            }
            if(s==0 && t==n-1) out[9]=-partial;
            for(int z:upper[t]) bin[z][j]-=partial;
            bin[t].fill(0);
        }
    }
    for(int k=0;k<9;k++) out[k]=H[n-1][k];
    return intervals;
}
"""
x = sp.Symbol("x")
def sturm(q):
    f = q.sqf_part()
    chain = f.sturm()
    def variations(v):
        v = [int(sp.sign(t)) for t in v if t]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return (f.degree(),variations([(-1)**p.degree()*p.LC() for p in chain]),
            variations([p.TC() for p in chain]))

with tempfile.TemporaryDirectory() as d:
    code,lib = Path(d)/"direct.cpp",Path(d)/"direct.so"
    code.write_text(src)
    subprocess.run(["c++","-std=c++17","-O2","-ftrapv","-fPIC","-shared",
                    str(code),"-o",str(lib)],check=True)
    direct = ct.CDLL(str(lib)).direct
    ptr = np.ctypeslib.ndpointer(dtype=np.int32,flags="C_CONTIGUOUS")
    direct.argtypes = [ct.c_int,ptr,ptr,np.ctypeslib.ndpointer(dtype=np.int64,
                                                               flags="C_CONTIGUOUS")]
    direct.restype = ct.c_int64
    for gcode,jcode,tg,tj,ps in cases:
        g,jg = [nx.from_graph6_bytes(s.encode()) for s in (gcode,jcode)]
        eg = edges(g)
        gc = [((1<<u)^(1<<v))>>1 for u,v in eg]
        jc = dualcols(jg)
        a,nextbit = adapt(gc,tg,2)
        for p,want in ps:
            b,end = adapt(jc,tuple(tj[k] for k in p),nextbit)
            assert end == 9
            F,R = flat_data(a+b)
            out = np.zeros(10,np.int64)
            intervals = direct(len(F),F,R,out)
            h = tuple(map(int,out[:9]))
            assert h[0] == -int(out[9])
            expected = tuple(sum(want[i]*math.comb(8-2*i,k-i)
                                 for i in range(5) if i<=k<=8-i)
                             for k in range(9))
            assert h == expected, (gcode,p,h,expected)
            cert = sturm(sp.Poly.from_list(h[::-1],x,domain=sp.QQ))
            assert cert == (8,8,0)
            print("graph6",gcode,jcode,"bijection",p,"flats",len(F),
                  "intervals",intervals,"mobius",int(out[9]),
                  "direct H* ascending",h,"sqf degree,V(-inf),V(0)",cert,
                  flush=True)
            if p==(0,1,2):
                print("binary columns",a+b,"flat rank counts",np.bincount(R).tolist(),
                      flush=True)
```
