```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
from tempfile import TemporaryDirectory
import ctypes
import random
import shutil
import subprocess
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def co1_co3():
    # The lower bound previously obtained for this action was very close
    # to 89/325. Count ALL fixed norm-6 lines, including for involutions.
    H, n = 495766656000, 8386560
    G = H*n
    rng = random.Random(8386560)
    f = sum(1 << i for i in (0,1,5,6,7,9,11))
    code = [0]
    for i in range(12):
        c = f << i
        c |= (c.bit_count()%2) << 23
        code += [a^c for a in code]
    octads = [a for a in code if a.bit_count()==8]
    def bits(t): return [i for i in range(24) if int(t)>>i & 1]
    def mask(s): return sum(1<<int(i) for i in s)
    O = next(a for a in octads if a>>23)
    inside,outside = bits(O),bits(O^((1<<24)-1))
    meet = [a for a in octads if (a&O).bit_count()==4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a]=b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s]=by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        return np.array(p)
    seven = [i for i in inside if i!=23]
    coords = [np.array([(j+1)%23 for j in range(23)]+[23]),lift(seven[:3]),lift(seven)]
    Id = np.eye(24,dtype=np.int64)
    v = np.ones(24,dtype=np.int64)
    v[23] = -3
    w = v.copy()
    w[23] = 5
    basis = [v,8*Id[23]]+[4*(Id[i]-Id[23]) for i in range(23)]
    basis += [2*np.array([(code[1<<i]>>j)&1 for j in range(24)]) for i in range(12)]
    B0 = hermite_normal_form(Matrix(np.array(basis).T.tolist()))
    assert abs(B0.det())==2**36
    B = np.array(B0.T.tolist(),dtype=np.int64)
    inv = 8*B0.inv().T
    assert all(t.is_Integer for t in inv)
    inv = np.array(inv.tolist(),dtype=np.int64)
    E = 1 << np.arange(24,dtype=np.uint32)
    def encode(Y):
        u = Y@inv
        assert np.all(u%8==0)
        return (u//8%2).astype(np.uint32)@E
    def tab(rows):
        T = np.zeros((3,256),dtype=np.uint32)
        for j in range(8): T[:,1<<j:2<<j]=T[:,:1<<j]^rows[j::8,None]
        return T
    def lin(g,z): return g[0,z&255]^g[1,(z>>8)&255]^g[2,z>>16]
    def pair(Y,Z):
        a,b = tab(encode(Y)),tab(encode(Z))
        assert np.array_equal(lin(a,lin(b,E)),E)
        return a,b
    gg = [pair(B[:,np.argsort(p)],B[:,p]) for p in coords]
    def sext(Y,T):
        t = mask(T)
        blocks = [bits(t)]+[bits(a^t) for a in octads if a&t==t]
        assert len(blocks)==6
        Z = Y.copy()
        for i,b in enumerate(blocks):
            s = Y[:,b].sum(axis=1,keepdims=True)
            assert np.all(s%2==0)
            Z[:,b] = (1 if i==0 else -1)*(Y[:,b]-s//2)
        return Z
    r = seven[0]
    p = lift([r,23,seven[1]])
    frame = encode(8*Id[23])
    for triple in combinations([i for i in range(23) if i!=r],3):
        t,s = [23,*triple],[r,*triple]
        def forward(Y): return sext(sext(Y,t),s)[:,np.argsort(p)]
        def inverse(Y): return sext(sext(Y[:,p],s),t)
        assert np.array_equal(forward(w[None,:])[0],w)
        extra = pair(forward(B),inverse(B))
        if lin(extra[0],frame)!=frame: break
    else: raise ArithmeticError("missing Co3 generator")
    gg.append(extra)

    wkey = int(encode(w))
    vectors=[4*(Id[i]+Id[23]) for i in range(23)]
    vectors += [2*np.array([(o>>j)&1 for j in range(24)]) for o in octads if o>>23]
    X = encode(np.array(vectors))
    shortkeys = np.sort(np.minimum(X,X^wkey))
    assert len(np.unique(shortkeys))==276
    I = np.arange(276,dtype=np.uint16)
    def short(g):
        v = lin(g,shortkeys)
        z = np.minimum(v,v^wkey)
        p = np.searchsorted(shortkeys,z)
        assert np.array_equal(shortkeys[p],z) and np.array_equal(np.sort(p),I)
        return p.astype(np.uint16)
    gs = [short(g) for g,_ in gg]

    # The anisotropic vectors in Lambda/2Lambda for Q(x)=(x,x)/2 mod 2
    # are precisely the norm-6 lines. Restrict Q to ker(g-I) and use
    # binary quadratic Gauss sums; no enumeration of 8 million points/class.
    def Q(z):
        u = np.zeros(24,dtype=np.int64)
        for j in bits(z): u += B[j]
        s = int(u@u)
        assert s%16==0
        return s//16%2
    def fixed(m):
        piv,ker = {},[]
        for j in range(24):
            a,c = int(m[j]^E[j]),1<<j
            while a:
                i = a.bit_length()
                if i not in piv:
                    piv[i]=(a,c)
                    break
                x,y = piv[i]
                a,c = a^x,c^y
            else: ker.append(c)
        dim = len(ker)
        def polar(x,y): return Q(x)^Q(y)^Q(x^y)
        gauss = 1
        while ker:
            x = ker.pop()
            j = next((i for i,y in enumerate(ker) if polar(x,y)),None)
            if j is None:
                if Q(x): gauss=0; break
                gauss*=2
            else:
                y=ker.pop(j)
                gauss*= -2 if Q(x) and Q(y) else 2
                ker=[z^(x if polar(y,z) else 0)^(y if polar(x,z) else 0) for z in ker]
        return ((1<<dim)-gauss)//2
    assert fixed(E)==n and Q(wkey)==1
    def cycles(p):
        seen=set()
        c=np.empty(276,dtype=np.uint16)
        shape=[]
        for i in range(276):
            if i in seen: continue
            v=[]
            while i not in seen:
                v.append(i)
                seen.add(i)
                i=int(p[i])
            shape.append(len(v))
            c[v]=len(v)
        return c,tuple(sorted(shape))
    def ipow(p,d):
        a=I
        while d:
            if d&1: a=p[a]
            d//=2
            if d: p=p[p]
        return a

    # Conjugacy transporter by a certified stabilizer chain. For every
    # coset transversal enforce tp=qt on precisely the pairs whose two
    # entries have become determined. To count a centralizer, multiply
    # orbit lengths in its own stabilizer chain, using existence searches.
    cc=shutil.which("cc")
    if not cc: raise RuntimeError("C compiler needed for exact Co3 transporters")
    src=r'''
#include <stdint.h>
#include <stddef.h>
typedef uint16_t U;
typedef struct {int k; const int *off,*fo,*po; const U *tr,*xs,*vs,*p,*q,*lp,*lq;} Data;
static int go(const Data *a,int i,const U *t,int count){
    if(i==a->k)return 1;
    U u[276]; int ans=0;
    for(int j=a->off[i];j<a->off[i+1];j++){
        const U *s=a->tr+276*(size_t)j;
        for(int k=a->fo[i];k<a->fo[i+1];k++){
            int b=a->xs[k]; if(a->lp[b]!=a->lq[t[s[b]]])goto bad;
        }
        for(int k=a->po[i];k<a->po[i+1];k++){
            int b=a->vs[k]; if(t[s[a->p[b]]]!=a->q[t[s[b]]])goto bad;
        }
        for(int b=0;b<276;b++)u[b]=t[s[b]];
        if(go(a,i+1,u,0)){if(!count)return 1; ans++;}
        bad:;
    }
    return ans;
}
uint64_t solve(int k,const int *off,const int *fo,const int *po,const U *tr,const U *xs,
    const U *vs,const U *p,const U *q,const U *lp,const U *lq,int cent){
    Data a={k,off,fo,po,tr,xs,vs,p,q,lp,lq};
    U e[276];for(int i=0;i<276;i++)e[i]=i;
    if(!cent)return go(&a,0,e,0);
    uint64_t z=1;for(int i=0;i<k;i++)z*=go(&a,i,e,1);return z;
}'''
    with TemporaryDirectory() as tmp:
        so=str(Path(tmp)/"transporter.so")
        subprocess.run([cc,"-x","c","-O3","-shared","-fPIC","-o",so,"-"],
                       input=src,text=True,check=True)
        solve=ctypes.CDLL(so).solve
        solve.argtypes=[ctypes.c_int]+[ctypes.c_void_p]*10+[ctypes.c_int]
        solve.restype=ctypes.c_uint64
        def matcher(p):
            lp=cycles(p)[0]
            prev=np.argsort(p)
            p=p.copy()
            for attempt in range(8):
                size,gens=H,gs
                ts,fs=[],[np.zeros(276,dtype=bool)]
                while size>1 and gens:
                    F=np.all(np.array(gens)==I,axis=0)
                    assert np.array_equal(F,fs[-1]) or np.all(~fs[-1]|F)
                    moved=np.flatnonzero(~F)
                    force=moved[F[p[moved]]|F[prev[moved]]]
                    options=force if len(force) else moved
                    b=int(options[np.argmax(lp[options])])
                    pts,tr=[b],{b:I}
                    for y in pts:
                        for g in gens:
                            z=int(g[y])
                            if z not in tr:
                                pts.append(z)
                                tr[z]=g[tr[y]]
                    assert size%len(pts)==0
                    size//=len(pts)
                    ts.append(np.array(list(tr.values())))
                    if size==1:
                        fs.append(np.ones(276,dtype=bool))
                        break
                    invs={y:np.argsort(t).astype(np.uint16) for y,t in tr.items()}
                    ng=[]
                    for _ in range(350):
                        y,g=rng.choice(pts),rng.choice(gens)
                        a=invs[int(g[y])][g[tr[y]]]
                        if np.any(a!=I): ng.append(a)
                        if len(ng)==25:break
                    gens=ng
                    if gens: fs.append(np.all(np.array(gens)==I,axis=0))
                if size==1: break
            else:raise ArithmeticError("could not certify transporter base")
            assert prod(map(len,ts))==H
            def offs(a): return np.array([0,*np.cumsum(list(map(len,a)))],dtype=np.int32)
            xs=[np.flatnonzero(y&~x) for x,y in zip(fs,fs[1:])]
            vs=[np.flatnonzero((y&y[p])&~(x&x[p])) for x,y in zip(fs,fs[1:])]
            assert sum(map(len,xs))==sum(map(len,vs))==276
            args=[offs(ts),offs(xs),offs(vs),np.concatenate(ts),
                  np.concatenate(xs).astype(np.uint16),np.concatenate(vs).astype(np.uint16),p]
            def match(q,lq,central=False):
                return solve(len(ts),*[x.ctypes.data for x in args+[q,lp,lq]],int(central))
            return match

        hist=Counter({n:1})
        rows={}
        total=1
        m,p=E,I
        for it in range(7000):
            for _ in range(rng.randint(3,14)):
                j=rng.randrange(len(gs))
                m,p=lin(gg[j][0],m),gs[j][p]
            o=lcm(*cycles(p)[1])
            mt=tab(m)
            a,u=I,E
            for j in range(1,o):
                a,u=p[a],lin(mt,u)
                if o%j: continue
                d=o//j
                lens,shape=cycles(a)
                if shape in rows and it<180: continue
                y=fixed(u)
                assert y>=1 and np.array_equal(short(tab(u)),a)
                units=[v for v in range(1,d) if gcd(v,d)==1]
                powers=[ipow(a,v) for v in units]
                if any(z==y and any(fn(b,lens) for b in powers) for z,fn in rows.get(shape,[])):
                    continue
                fn=matcher(a)
                cent=fn(a,lens,True)
                assert cent and H%cent==0
                normal=cent*sum(fn(b,lens) for b in powers)
                assert normal and H%normal==0
                c=H//normal*len(units)
                rows.setdefault(shape,[]).append((y,fn))
                total+=c
                assert total<=H
                hist[y]+=c
                print("Co3 cyclic class: order",d,"normalizer",normal,
                      "fixed norm-6 lines",y,"covered",total,"of",H,flush=True)
                if total==H:break
            if total==H:break
        assert total==H and hist[n]==1
    assert all(n*c%y==0 for y,c in hist.items())
    D=G-sum(n*c//y for y,c in hist.items())
    rank=Fraction(sum(y*c for y,c in hist.items()),H)
    assert rank.denominator==1
    print("Co1/Co3 degree",n,"rank",rank,"stabilizer histogram",sorted(hist.items()),
          "|G|",G,"D",D,"delta",Fraction(D,G),"325D-89|G|",325*D-89*G,flush=True)

    # Certify multiplicity-freeness via paired orbitals. Use one extra
    # Golay sign change moving w: Co3 is maximal in Co1.
    Y=B.copy()
    Y[:,bits(code[1])]*=-1
    sx=pair(Y,Y)
    assert lin(sx[0],wkey)!=wkey
    full=gg+[sx]
    marker=255
    lab=np.full(1<<24,marker,dtype=np.uint8)
    par=np.full(1<<24,marker,dtype=np.uint8)
    buf=np.empty(n,dtype=np.uint32)
    def bfs(base,gs,lab,tag):
        buf[0]=base
        lab[base]=len(gs) if tag is None else tag
        lo,end=0,1
        while lo<end:
            hi=min(end,lo+100000)
            for j,(g,_) in enumerate(gs):
                z=lin(g,buf[lo:hi])
                z=z[lab[z]==marker]
                lab[z]=j if tag is None else tag
                buf[end:end+len(z)]=z
                end+=len(z)
            lo=hi
        return end
    assert bfs(wkey,full,par,None)==n
    representatives=[]
    sizes=[]
    for base in [wkey,*[]]:
        sizes.append(bfs(base,gg,lab,0))
        representatives.append(base)
    start=0
    while sum(sizes)<n:
        chunk=np.flatnonzero((par[start:start+200000]!=marker)&(lab[start:start+200000]==marker))
        if not len(chunk):
            start+=200000
            assert start<len(lab)
            continue
        base=start+int(chunk[0])
        sizes.append(bfs(base,gg,lab,len(representatives)))
        representatives.append(base)
    assert sum(sizes)==n and len(sizes)==rank
    dual=[]
    for base in representatives:
        z=wkey
        while base!=wkey:
            j=par[base]
            base=int(lin(full[j][1],base))
            z=int(lin(full[j][1],z))
        dual.append(int(lab[z]))
    print("Co1/Co3 subdegrees",sizes,"paired orbital involution",dual,
          "all self-paired",dual==list(range(len(sizes))),flush=True)
co1_co3()
```
