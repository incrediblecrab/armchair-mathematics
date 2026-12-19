```python
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
import random
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

def scan_frames():
    rng = random.Random(48600)
    H = 10200960
    f = sum(1 << j for j in (0,1,5,6,7,9,11))
    code = [0]
    for j in range(12):
        c = f << j
        c |= (c.bit_count() % 2) << 23
        code += [a ^ c for a in code]
    octads = [a for a in code if a.bit_count() == 8]
    octset = set(octads)
    def bits(t): return [i for i in range(24) if t >> i & 1]
    def mask(s): return sum(1 << int(i) for i in s)
    O = next(a for a in octads if a >> 23)
    inside, outside = bits(O), bits(O ^ ((1<<24)-1))
    meet = [a for a in octads if (a & O).bit_count() == 4]
    def sig(r,s): return frozenset(a&O for a in meet if a>>r&1 and a>>s&1)
    def lift(cycle):
        p = list(range(24))
        for a,b in zip(cycle,cycle[1:]+cycle[:1]): p[a] = b
        by = {sig(outside[0],s):s for s in outside}
        for s in outside:
            p[s] = by[frozenset(mask(p[i] for i in bits(t)) for t in sig(outside[0],s))]
        assert all(mask(p[i] for i in bits(a)) in octset for a in octads)
        return np.array(p,dtype=np.uint8)
    seven = [i for i in inside if i!=23]
    gs = [np.array([(j+1)%23 for j in range(23)]+[23],dtype=np.uint8),
          lift(seven[:3]),lift(seven)]
    e = np.arange(24,dtype=np.uint8)
    def chain(base):
        for attempt in range(6):
            order, gg, ch = H, gs, []
            for b in base:
                if order==1: break
                pts = [b]
                tr = {b:e}
                for y in pts:
                    for g in gg:
                        z = int(g[y])
                        if z not in tr:
                            pts.append(z)
                            tr[z] = g[tr[y]]
                if len(pts)==1: continue
                assert order % len(pts)==0
                order //= len(pts)
                ch.append((b,list(tr.values())))
                if order>1:
                    inv = {y:np.argsort(t).astype(np.uint8) for y,t in tr.items()}
                    ng = []
                    for _ in range(180):
                        y,g = rng.choice(pts),rng.choice(gg)
                        s = inv[int(g[y])][g[tr[y]]]
                        if np.any(s!=e): ng.append(s)
                        if len(ng)==26: break
                    gg = ng
            if order==1: return ch
        raise ArithmeticError("M23 chain incomplete")
    def cycles(p):
        seen,cs = set(),[]
        for j in range(23):
            if j in seen: continue
            c = []
            while j not in seen:
                c.append(j)
                seen.add(j)
                j = int(p[j])
            cs.append(c)
        return sorted(cs,key=len,reverse=True)
    # Certify one rational conjugacy class per occurring order.  A cyclic
    # subgroup contributes [H:N_H(C)] phi(|C|) generators.  Do not assume
    # that an ordinary class and its inverse are different or the same.
    reps = {1:(e.copy(),1)}
    p = e
    for it in range(500):
        for _ in range(12): p = rng.choice(gs)[p]
        o = lcm(*(len(c) for c in cycles(p)))
        a = e
        for k in range(1,o+1):
            a = p[a]
            d = o//gcd(o,k)
            if d in reps: continue
            base = sum(cycles(a),[])
            ch = chain(base)
            pw = [e]
            for j in range(d): pw.append(a[pw[-1]])
            assert np.array_equal(pw[-1],e)
            pos = {b:i for i,b in enumerate(base)}
            prev = np.argsort(a)
            def count(q):
                def go(i,t):
                    if i==len(ch): return int(np.array_equal(t[a],q[t]))
                    b,ts = ch[i]
                    u = int(prev[b])
                    z = int(q[t[u]]) if pos[u]<pos[b] else -1
                    return sum(go(i+1,t[s]) for s in ts if z==-1 or t[s[b]]==z)
                return go(0,e)
            units = [j for j in range(1,d) if gcd(j,d)==1]
            norm = sum(count(pw[j]) for j in units)
            assert norm and H%norm==0
            reps[d] = (a.copy(),H//norm*len(units))
        total = sum(v[1] for v in reps.values())
        assert total<=H
        if total==H: break
    assert total==H
    print("M23 rational class inventory (order, size):",
          sorted((d,c) for d,(p,c) in reps.items()),flush=True)

    # Model coordinate frames as type-4 vectors of Lambda/2Lambda.
    # A norm-8 vector in a frame is congruent to all 47 other signed
    # frame vectors.  Use exact integral coordinates in sqrt(8)*Lambda.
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
    weights = 1 << np.arange(24,dtype=np.uint32)
    def encode(Y):
        u = Y@inv
        assert np.all(u%8==0)
        return ((u//8%2).astype(np.uint32)@weights)
    base = int(encode(8*Id[23]))
    assert all(int(encode(8*b))==base for b in Id)
    def tab(rows):
        T = np.zeros((3,256),dtype=np.uint32)
        for j in range(8):
            T[:,1<<j:2<<j] = T[:,:1<<j]^rows[j::8,None]
        return T
    def lin(c,x):
        return c[0,x&255]^c[1,(x>>8)&255]^c[2,x>>16]
    def two(Y,rev):
        A,D = tab(encode(Y)),tab(encode(rev))
        assert np.array_equal(lin(D,lin(A,weights)),weights)
        return A,D
    def coord(p):
        return two(B[:,np.argsort(p)],B[:,p])
    hg = [coord(p) for p in gs]
    ht = [(d,coord(p)[0],c) for d,(p,c) in sorted(reps.items())]
    assert all(lin(a,base)==base for a,b in hg)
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
    def single(Y): return sext(Y,[23,0,1,2])
    assert np.array_equal(single(v[None,:])[0],v)
    co2 = two(single(B),single(B))
    r = seven[0]
    p = lift([r,23,seven[1]])
    for triple in combinations([i for i in range(23) if i!=r],3):
        t,s = [23,*triple],[r,*triple]
        def forward(Y): return sext(sext(Y,t),s)[:,np.argsort(p)]
        def inverse(Y): return sext(sext(Y[:,p],s),t)
        assert np.array_equal(forward(w[None,:])[0],w)
        co3 = two(forward(B),inverse(B))
        if lin(co3[0],base)!=base: break
    else: raise ArithmeticError("missing frame mover")

    def check(name,n,extra):
        gens = hg+[extra]
        unseen = 255
        parent = np.full(1<<24,unseen,dtype=np.uint8)
        Q = np.empty(n,dtype=np.uint32)
        def orbit(b,mark,gens,buf,val):
            buf[0] = b
            mark[b] = val if val is not None else len(gens)
            lo,end = 0,1
            while lo<end:
                hi = end
                for j,(g,_) in enumerate(gens):
                    z = lin(g,buf[lo:hi])
                    z = z[mark[z]==unseen]
                    mark[z] = val if val is not None else j
                    buf[end:end+len(z)] = z
                    end += len(z)
                lo = hi
            return end
        assert orbit(base,parent,gens,Q,None)==n
        fix = [(d,int(np.count_nonzero(lin(g,Q)==Q)),c) for d,g,c in ht]
        assert fix[0][1]==n and all(y>0 for d,y,c in fix)
        delta = 1-sum(Fraction(c,H*y) for d,y,c in fix)
        rank = sum(Fraction(y*c,H) for d,y,c in fix)
        assert rank.denominator==1 and (delta*n*H).denominator==1
        print(name,"degree",n,"(rational M23 class order, fixed frames)",[(d,y) for d,y,c in fix],
              "rank",rank,"D",n*H*delta,"|G|",n*H,"delta",delta,
              "325D-89|G|",n*H*(325*delta-89),flush=True)
        lab = np.full(1<<24,unseen,dtype=np.uint8)
        buf = np.empty(n,dtype=np.uint32)
        seen = 0
        reps0,subdegs = [],[]
        off = 0
        while seen<n:
            while lab[Q[off]]!=unseen: off+=1
            b = int(Q[off])
            s = orbit(b,lab,hg,buf,len(reps0))
            subdegs.append(s)
            reps0.append(b)
            seen += s
        assert seen==n and len(reps0)==rank
        transpose = []
        for b in reps0:
            z = base
            while b!=base:
                j = int(parent[b])
                b = int(lin(gens[j][1],b))
                z = int(lin(gens[j][1],z))
            transpose.append(int(lab[z]))
        assert all(transpose[t]==i and subdegs[i]==subdegs[t] for i,t in enumerate(transpose))
        print(name,"subdegrees",subdegs,"non-self-paired orbital pairs",
              [(i,t) for i,t in enumerate(transpose) if i<t],
              "all orbital matrices symmetric:",all(i==t for i,t in enumerate(transpose)),flush=True)
    check("Co3/M23",48600,co3)
    check("Co2/M23",4147200,co2)

scan_frames()
```
