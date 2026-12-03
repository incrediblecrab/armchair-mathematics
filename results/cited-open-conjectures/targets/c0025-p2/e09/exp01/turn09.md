```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def conway_suborbits():
    rng = random.Random(11178)
    G = 495766656000
    f = sum(1 << j for j in (0,1,5,6,7,9,11))
    code = [0]
    for j in range(12):
        c = f << j
        c |= (c.bit_count() % 2) << 23
        code += [a ^ c for a in code]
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

    # All 98280 minimal-vector pairs of the Leech lattice. No two pairs
    # are congruent modulo 2 Lambda: their norm-4 representatives are shortest.
    P = [4*(Id[i]+s*Id[j]) for i,j in combinations(range(24),2) for s in (-1,1)]
    signs = np.array([[1]+[(-1)**(t>>i&1) for i in range(7)]
                      for t in range(128) if t.bit_count()%2==0],dtype=np.int64)
    V = np.zeros((64*759,24),dtype=np.int64)
    for k,o in enumerate(octads): V[64*k:64*k+64,bits(o)] = 2*signs
    S = np.array([[1-2*(c>>i&1) for i in range(24)] for c in code if not c>>23],dtype=np.int64)
    X = np.vstack([P,V]+[S*(np.ones(24,dtype=np.int64)-4*Id[j]) for j in range(24)])
    assert np.all(np.sum(X*X,axis=1)==32)
    keys = encode(X)
    assert len(np.unique(keys))==len(keys)==98280
    dots = abs(X@w)
    assert np.all(dots%8==0)
    spaces = [np.sort(keys[dots==8*j]) for j in range(4)]
    print("Co3 minimal-vector pairs by |inner product with norm-6 w|:",
          list(map(len,spaces)),flush=True)
    assert list(map(len,spaces))==[37950,48600,11178,552]
    wkey = encode(w)
    D276 = np.unique(np.minimum(spaces[3],spaces[3]^wkey))
    assert len(D276)==276
    del X,V,S,P
    I = np.arange(276,dtype=np.uint16)
    def short(g):
        v = lin(g,D276)
        z = np.minimum(v,v^wkey)
        p = np.searchsorted(D276,z)
        assert np.array_equal(D276[p],z) and np.array_equal(np.sort(p),I)
        return p.astype(np.uint16)
    def orbit(Q,gen,base):
        mats = []
        for g,gi in gen:
            z = lin(g,Q)
            q = np.searchsorted(Q,z)
            assert np.array_equal(Q[q],z)
            mats.append(q)
        parent = np.full(len(Q),-1,dtype=np.int32)
        tag = np.full(len(Q),-1,dtype=np.int8)
        parent[base]=base
        layer = np.array([base])
        while len(layer):
            ns = []
            for j,g in enumerate(mats):
                z = g[layer]
                good = parent[z]<0
                z = z[good]
                parent[z]=layer[good]
                tag[z]=j
                ns.append(z)
            layer = np.concatenate(ns)
        return parent,tag,mats
    def make_K(Q):
        parent,tag,ps = orbit(Q,gg,0)
        assert np.all(parent>=0)
        def path(y):
            w = []
            while y:
                w.append(int(tag[y]))
                y = int(parent[y])
            return w
        mats = []
        for _ in range(160):
            y = rng.randrange(len(Q))
            j = rng.randrange(len(gg))
            z = int(ps[j][y])
            m = E
            for i in reversed(path(y)): m = lin(gg[i][0],m)
            m = lin(gg[j][0],m)
            for i in path(z): m = lin(gg[i][1],m)
            if np.array_equal(m,E): continue
            g = tab(m)
            assert lin(g,Q[0])==Q[0]
            mats.append(g)
            if len(mats)==18: break
        return mats,parent,tag
    def chain(gs,order):
        for attempt in range(6):
            size,gen,ts = order,gs,[]
            while size>1 and gen:
                # Favor a small nontrivial orbit for the first base point.
                b = int(np.flatnonzero(gen[0]!=I)[0])
                pts,tr = [b],{b:I}
                for y in pts:
                    for g in gen:
                        z = int(g[y])
                        if z not in tr:
                            pts.append(z)
                            tr[z]=g[tr[y]]
                assert size%len(pts)==0
                size //= len(pts)
                ts.append(np.array(list(tr.values())))
                if size==1: break
                invs = {y:np.argsort(a).astype(np.uint16) for y,a in tr.items()}
                ng = []
                for _ in range(280):
                    y,g = rng.choice(pts),rng.choice(gen)
                    s = invs[int(g[y])][g[tr[y]]]
                    if np.any(s!=I): ng.append(s)
                    if len(ng)==26: break
                gen = ng
            if size==1: return ts
        raise ArithmeticError("short stabilizer chain incomplete")
    def compose(ts):
        a = I[None,:]
        for t in ts: a = a[:,t].reshape(-1,len(I))
        return np.ascontiguousarray(a)
    def cyc(p):
        seen = set()
        lens = []
        for j in range(len(p)):
            if j in seen: continue
            k=0
            while j not in seen:
                seen.add(j)
                j=int(p[j])
                k+=1
            lens.append(k)
        return tuple(sorted(lens))
    def calculate(name,Q):
        n = len(Q)
        H = G//n
        kg,parent,tag = make_K(Q)
        gs = list(map(short,kg))
        ts = chain(gs,H)
        lengths = list(map(len,ts))
        assert prod(lengths)==H
        k = min(range(len(ts)+1),key=lambda j:max(prod(lengths[:j]),prod(lengths[j:])))
        A,B = compose(ts[:k]),compose(ts[k:])
        # With A B = H, also B A is a transversal enumeration up to
        # inversion if A,B are both inverted.
        Ai,Bi = (np.argsort(t,axis=1).astype(np.uint16) for t in (A,B))
        if len(B)>len(A): A,Ai,B,Bi = Bi,B,Ai,A
        print(name,"degree",n,"stabilizer order",H,"chain",lengths,
              "conjugator halves",len(A),len(B),flush=True)
        def left(p):
            return Counter(row.tobytes() for row in np.take_along_axis(B,p[Bi],axis=1))
        def count(leftset,q):
            return sum(leftset.get(row.tobytes(),0) for row in np.take_along_axis(Ai,q[A],axis=1))
        def fixed(g): return int(np.count_nonzero(lin(g,Q)==Q))
        def ipow(p,d):
            r=I
            while d:
                if d&1: r=p[r]
                d//=2
                if d:p=p[p]
            return r
        total=1
        hist=Counter({n:1})
        rows={}
        m,p = E,I
        for it in range(7000):
            for _ in range(7):
                j = rng.randrange(len(kg))
                m,p = lin(kg[j],m),gs[j][p]
            o = lcm(*cyc(p))
            a,u = I,E
            mt = tab(m)
            for j in range(1,o+1):
                a,u = p[a],lin(mt,u)
                if o%j or j==o: continue
                d = o//j
                shape = cyc(a)
                fx = fixed(tab(u))
                key = shape,fx
                if key in rows and it<350: continue
                units = [v for v in range(1,d) if gcd(v,d)==1]
                if key in rows:
                    # Only necessary if two rational classes have the exact
                    # same permutation signature. Test them without guessing.
                    if any(any(count(L,ipow(a,v)) for v in units) for L in rows[key]): continue
                L = left(a)
                normalizer = sum(count(L,ipow(a,v)) for v in units)
                assert normalizer and H%normalizer==0
                mass=H//normalizer*len(units)
                rows.setdefault(key,[]).append(L)
                hist[fx]+=mass
                total+=mass
                assert total<=H
                if total==H: break
            if total==H: break
            if it in (30,175,350):
                print(name,"covered",total,"of",H,flush=True)
        assert total==H
        rank=sum(Fraction(y*c,H) for y,c in hist.items())
        delta=1-sum(Fraction(c,H*y) for y,c in hist.items())
        assert (n*H*delta).denominator==1 and all(n*c%y==0 for y,c in hist.items())
        print(name,"stabilizer rational classes",1+sum(map(len,rows.values())),"rank",rank,
              "H histogram",sorted(hist.items()),"D",G*delta,"delta",delta,
              "325D-89|G|",G*(325*delta-89),flush=True)
        # Exact Gelfand-pair test: first try the orbital-transpose
        # criterion, then check orbital structure constants if needed.
        ps=[np.searchsorted(Q,lin(g,Q)) for g in kg]
        label=np.full(n,-1,dtype=np.int32)
        orbreps=[]
        for i in range(n):
            if label[i]!=-1:continue
            k=len(orbreps)
            orbreps.append(i)
            layer=np.array([i])
            label[i]=k
            while len(layer):
                z=np.unique(np.concatenate([g[layer] for g in ps]))
                layer=z[label[z]==-1]
                label[layer]=k
        assert len(orbreps)==rank
        dual=[]
        for i in orbreps:
            z=Q[0]
            while i:
                j=tag[i]
                z=lin(gg[j][1],z)
                i=parent[i]
            dual.append(int(label[np.searchsorted(Q,z)]))
        if dual==list(range(len(dual))):
            print(name,"multiplicity-free: all",rank,"orbitals self-paired",flush=True)
            return
        irows=np.empty((n,24),dtype=np.uint32)
        irows[0]=E
        layers=np.array([0])
        while len(layers):
            ns=[]
            for j,(g,gi) in enumerate(gg):
                v0=np.searchsorted(Q,lin(g,Q[layers]))
                good=(tag[v0]==j)&(parent[v0]==layers)
                z=v0[good]
                par=irows[layers[good]]
                for k,coeff in enumerate(lin(gi,E)):
                    irows[z,k]=np.bitwise_xor.reduce(par[:,bits(coeff)],axis=1)
                ns.append(z)
            layers=np.concatenate(ns)
        r=len(dual)
        comm=True
        for j in orbreps:
            z=np.bitwise_xor.reduce(irows[:,bits(Q[j])],axis=1)
            lab2=label[np.searchsorted(Q,z)]
            C=np.bincount(r*label+lab2,minlength=r*r).reshape(r,r)
            if not np.array_equal(C,C.T):
                comm=False
                break
        print(name,"orbital transpose",dual,"multiplicity-free",comm,flush=True)
    calculate("Co3/HS",spaces[2])
    calculate("Co3/(U4(3).2^2)",spaces[0])

conway_suborbits()
```
