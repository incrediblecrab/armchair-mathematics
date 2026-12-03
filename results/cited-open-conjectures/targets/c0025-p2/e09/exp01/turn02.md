```python
from fractions import Fraction
from itertools import combinations
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import random
import shutil
import subprocess
import numpy as np

for path in ("/usr/share/gap/pkg", "/usr/local/share/gap/pkg",
             "/opt/homebrew/share/gap/pkg", "/var/cache/apt/archives"):
    p = Path(path)
    if p.is_dir():
        print("local character-table packages:", [s.name for s in p.glob("*ctbl*")])

def co2():
    # Conway's integral coordinates for the Leech lattice, without 1/sqrt(8).
    # Fix v=4(e0-e1); points are the unordered decompositions v=x+(v-x)
    # into minimal vectors.  Fix the point with x=4(e0-e2).
    G = 42305421312000
    H = G // 2300
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count() % 2) << 23
        code += [a ^ c for a in code]
    octads = [a for a in code if a.bit_count() == 8]
    assert len(set(code)) == 4096 and len(octads) == 759
    coords = list(range(24))
    def bits(a):
        return [i for i in coords if a >> i & 1]
    def mask(s):
        return sum(1 << i for i in s)
    v = np.zeros(24, dtype=np.int8)
    v[0], v[1] = 4, -4
    X, ix = [], {}
    def point(a):
        if a.tobytes() not in ix:
            k = len(X)
            X.append(a.copy())
            ix[a.tobytes()] = ix[(v-a).tobytes()] = k
    for j in range(2,24):
        for s in (4,-4):
            a = np.zeros_like(v)
            a[0], a[j] = 4,s
            point(a)
    for o in octads:
        if o & 3 != 3:
            continue
        rest = bits(o & ~3)
        for t in range(64):
            if t.bit_count() % 2 != 1:
                continue
            a = np.zeros_like(v)
            a[0], a[1] = 2,-2
            for j,pos in enumerate(rest):
                a[pos] = -2 if t >> j & 1 else 2
            point(a)
    for c in code:
        if c & 3 == 3:
            a = np.ones(24,dtype=np.int8)
            a[0] = -3
            a[bits(c)] *= -1
            point(a)
    X = np.array(X)
    assert len(X) == 2300 and len(ix) == 4600
    x = np.zeros_like(v)
    x[0],x[2] = 4,-4
    base = ix[x.tobytes()]
    e = np.arange(len(X),dtype=np.uint16)
    gens = []
    def add(rows):
        p = np.fromiter((ix[a.tobytes()] for a in rows),dtype=np.uint16,count=len(e))
        assert p[base] == base and np.array_equal(np.sort(p),e)
        if not np.array_equal(p,e):
            gens.append(p)
    # Sign changes from codewords vanishing on 0,1,2.
    span = {0}
    for c in code:
        if c & 7 or c in span:
            continue
        b = X.copy()
        b[:,bits(c)] *= -1
        add(b)
        span |= {a^c for a in span}
    assert len(span) == 512
    # Lift even permutations of an octad O to M24.  The incidence signatures
    # of the other 15 coordinates relative to one outside coordinate are distinct.
    O = next(o for o in octads if o & 7 == 7)
    outside = bits(((1<<24)-1)^O)
    meets = [q for q in octads if (q&O).bit_count()==4]
    def signatures(r):
        return {s:frozenset(q&O for q in meets if q>>r&1 and q>>s&1)
                for s in outside}
    sig = {r:signatures(r) for r in outside}
    def lift(cycles,r,minus=False):
        p = coords.copy()
        for cyc in cycles:
            for a,b in zip(cyc,cyc[1:]+cyc[:1]):
                p[a] = b
        by = {v:k for k,v in sig[r].items()}
        assert len(by)==16
        for s,ss in sig[outside[0]].items():
            p[s] = by[frozenset(mask(p[i] for i in bits(t)) for t in ss)]
        assert all(mask(p[i] for i in bits(c)) in codeset for c in basis)
        rows = X[:,np.argsort(p)]
        add(-rows if minus else rows)
    codeset = set(code)
    basis = [code[1<<i] for i in range(12)]
    other = bits(O&~7)
    for r in outside[1:]:
        lift([],r)
    for j in range(2,5):
        lift([[other[0],other[1],other[j]]],outside[0])
    lift([[0,1],other[:2]],outside[0],True)
    # Conway's sextet involution: on each tetrad apply I-J/2, then
    # negate one tetrad not meeting {0,1,2}.
    for i in range(3,24):
        T = 7 | (1<<i)
        blocks = [bits(T)] + [bits(q^T) for q in octads if q&T==T]
        assert len(blocks)==6 and sorted(sum(blocks,[]))==coords
        b = X.copy()
        for B in blocks:
            s = X[:,B].sum(axis=1,keepdims=True)
            assert not np.any(s%2)
            b[:,B] = X[:,B] - s//2
        b[:,blocks[1]] *= -1
        add(b)
    rng = random.Random(2300)
    def orbit(gens,b):
        pts = [b]
        tr = {b:e}
        for y in pts:
            for g in gens:
                z = int(g[y])
                if z not in tr:
                    pts.append(z)
                    tr[z] = g[tr[y]]
        return pts,tr
    def stabgens(gens,pts,tr,n):
        out = []
        inv = {}
        for _ in range(4*n):
            y,g = rng.choice(pts),rng.choice(gens)
            z = int(g[y])
            if z not in inv:
                inv[z] = np.argsort(tr[z]).astype(np.uint16)
            a = inv[z][g[tr[y]]]
            if np.any(a!=e):
                out.append(a)
                if len(out)==n:
                    break
        return out
    parts = []
    todo = set(range(len(e))) - {base}
    while todo:
        b = min(todo)
        pts,tr = orbit(gens,b)
        todo.difference_update(pts)
        parts.append((b,len(pts),stabgens(gens,pts,tr,70)))
    print("Co2 candidate point stabilizer: subdegrees",[1]+[n for b,n,k in parts],flush=True)
    assert sorted(n for b,n,k in parts)==[891,1408]

    def chain(gs,order):
        ts = []
        while order>1:
            if not gs:
                return None
            b = int(np.flatnonzero(gs[0]!=e)[0])
            pts,tr = orbit(gs,b)
            if order % len(pts):
                raise ArithmeticError("subgroup order does not divide known stabilizer order")
            order //= len(pts)
            ts.append(np.array(list(tr.values())))
            if order>1:
                gs = stabgens(gs,pts,tr,50)
        return ts
    def compose(ts):
        a = e[None,:]
        for t in ts:
            a = a[:,t].reshape(-1,len(e))
        return np.ascontiguousarray(a)

    with TemporaryDirectory() as tmp:
        cc = shutil.which("cc")
        lib = None
        if cc:
            src = r'''
#include <stdint.h>
void count(const uint16_t *a,int na,const uint16_t *b,int nb,int n,uint64_t *hist){
    for(int j0=0;j0<nb;j0+=48) for(int i=0;i<na;i++){
        const uint16_t *x=a+(int64_t)i*n;
        for(int j=j0;j<nb && j<j0+48;j++){
            const uint16_t *y=b+(int64_t)j*n;
            uint16_t s=0;
            for(int k=0;k<n;k++) s+=(x[k]==y[k]);
            hist[s]++;
        }
    }
}'''
            so = Path(tmp)/"count.so"
            r = subprocess.run([cc,"-x","c","-O3","-march=native","-shared","-fPIC",
                                "-o",str(so),"-"],input=src,text=True,capture_output=True)
            if r.returncode==0:
                lib = ctypes.CDLL(str(so))
                lib.count.argtypes = [ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,
                                      ctypes.c_int,ctypes.c_int,ctypes.c_void_p]
                lib.count.restype = None
        delta = Fraction()
        masses = {}
        for b,index,sg in parts:
            order = H//index
            for attempt in range(8):
                ts = chain(sg,order)
                if ts is not None:
                    break
                pts,tr = orbit(gens,b)
                sg = stabgens(gens,pts,tr,90)
            else:
                raise ArithmeticError("could not certify chain for order "+str(order))
            lens = [len(t) for t in ts]
            assert prod(lens)==order
            k = min(range(len(ts)+1),key=lambda j:max(prod(lens[:j]),prod(lens[j:])))
            print("Co2 two-point stabilizer order",order,"certified chain",lens,flush=True)
            A,B = compose(ts[:k]),compose(ts[k:])
            B = np.ascontiguousarray(np.argsort(B,axis=1).astype(np.uint16))
            hist = np.zeros(len(e)+1,dtype=np.uint64)
            if lib:
                lib.count(A.ctypes.data,len(A),B.ctypes.data,len(B),len(e),hist.ctypes.data)
            else:
                for a in A:
                    hist += np.bincount(np.count_nonzero(B==a,axis=1),
                                        minlength=len(hist)).astype(np.uint64)
            counts = {y:int(c) for y,c in enumerate(hist) if c}
            assert min(counts)>=2 and counts[2300]==1 and sum(counts.values())==order
            print("index",index,"two-point stabilizer fixed-point histogram",counts,flush=True)
            for y,c in counts.items():
                masses[y] = masses.get(y,Fraction()) + Fraction(c,order*y*(y-1))
                delta += Fraction(c,order*y)
        masses[1] = 1-sum(y*p for y,p in masses.items())
        masses[0] = delta
        assert sum(masses.values())==1 and all(p>=0 and (p*G).denominator==1 for p in masses.values())
        assert sum(y*y*p for y,p in masses.items())==3
        D = delta*G
        print("Co2/U6(2).2 |G|",G,"D",D,"delta",delta,"325D-89|G|",325*D-89*G)
co2()
```
