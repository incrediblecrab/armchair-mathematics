```python
from fractions import Fraction
from itertools import product
from math import gcd
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

def components(edges):
    n, k = len(edges[0]), len(edges)
    targets = np.column_stack(edges).astype(np.int32, copy=False).ravel()
    graph = csr_matrix((np.ones(n*k, dtype=np.int8), targets,
                        np.arange(0, n*k+1, k, dtype=np.int32)), shape=(n,n))
    return connected_components(graph, directed=False)[1]

def scan(name, permgens, expected):
    start = monotonic()
    deg = len(permgens[0])
    identity = bytes(range(deg))
    gens0 = [bytes(g) for g in permgens]
    assert all(sorted(g) == list(identity) for g in gens0)
    translations = [g + bytes(range(deg,256)) for g in gens0]
    elements, seen = [identity], {identity}
    for g in elements:
        for s in translations:
            t = g.translate(s)
            if t not in seen:
                seen.add(t)
                elements.append(t)
                assert len(elements) <= expected, (name, "generator order exceeds expected")
    n = len(elements)
    assert n == expected, (name,n,expected)
    P = np.frombuffer(b''.join(elements), dtype=np.uint8).reshape(n,deg)
    del elements, seen
    allids = np.arange(n, dtype=np.int32)
    B, stab = [], allids
    while len(stab) > 1:
        j = int((P[stab] == np.arange(deg)).sum(axis=0).argmin())
        B.append(j)
        stab = stab[P[stab,j] == j]
    coeff = deg ** np.arange(len(B), dtype=np.int64)
    assert deg**len(B) < 2**63
    B = np.array(B)
    keys = P[:,B] @ coeff
    if deg**len(B) < 20_000_000:
        lookup = np.full(deg**len(B), -1, dtype=np.int32)
        lookup[keys] = allids
        def ids(a):
            return lookup[a @ coeff]
    else:
        o = keys.argsort().astype(np.int32)
        sk = keys[o]
        def ids(a):
            return o[np.searchsorted(sk, a @ coeff)]
    I = np.argsort(P,axis=1).astype(np.uint8)[:,B].copy()
    inv = ids(I)
    def right(a,s):
        return ids(P[np.ix_(a,P[s,B])])
    def conj(a,s):
        return ids(P[a[:,None],P[s,I[a]]])
    genids = tuple(int(ids(np.frombuffer(g,dtype=np.uint8)[B])) for g in gens0)
    cg = [right(ids(P[s,P[:,B]]),inv[s]) for s in genids]
    element_class = components(cg)
    sizes = np.bincount(element_class)
    elt_reps = np.unique(element_class,return_index=True)[1]

    classes, known = [], set()
    kt = np.uint16 if n <= 65536 else np.uint32
    def key(H):
        return np.sort(H.astype(kt,copy=False)).tobytes()
    def register(H, gens):
        hk = key(H)
        if hk in known:
            return
        known.add(hk)
        orbit = [(H,np.array(gens,dtype=np.int32))]
        for K,gg in orbit:
            for c in cg:
                L = c[K]
                lk = key(L)
                if lk not in known:
                    known.add(lk)
                    orbit.append((L,c[gg]))
        classes.append((H,tuple(gens),np.array([gg for _,gg in orbit],dtype=np.int32)))

    register(allids[:1],())
    register(allids,genids)
    orders = np.empty(len(elt_reps),dtype=np.int32)
    for k,s in enumerate(elt_reps):
        pw = [0]
        u = s
        while u:
            pw.append(int(u))
            u = ids(P[u,P[s,B]])
        orders[k] = len(pw)
        register(np.array(pw,dtype=np.int32),(s,))
    def prime_power(k):
        if k == 1:
            return False
        p = next(p for p in range(2,k+1) if k%p==0)
        while k%p==0:
            k //= p
        return k == 1
    pp = np.flatnonzero(np.array([prime_power(int(k)) for k in orders])[element_class])

    # H-double cosets, their inverses, and N_G(H)-conjugates give
    # conjugate extensions <H,t>. Every subgroup has prime-power generators.
    for H,gens,og in classes:
        if len(H) in (1,n):
            continue
        inside = np.zeros(n,dtype=bool)
        inside[H] = True
        cc = components([ids(P[s,P[:,B]]) for s in gens])
        reps = np.unique(cc,return_index=True)[1]
        assert len(reps)*len(H) == n
        dc = components([cc[right(reps,s)] for s in gens])
        dc_of = dc[cc]
        normal = np.ones(n,dtype=bool)
        for s in gens:
            normal &= inside[conj(allids,s)]
        assert int(normal.sum())*len(og) == n
        nr = reps[normal[reps]]
        done = np.zeros(dc.max()+1,dtype=bool)
        done[dc_of[0]] = True
        for t in pp[np.unique(dc_of[pp],return_index=True)[1]]:
            if done[dc_of[t]]:
                continue
            ct = conj(nr,t)
            done[dc_of[ct]] = True
            done[dc_of[inv[ct]]] = True
            step = dc[cc[right(reps,t)]]
            reached = np.zeros(len(done),dtype=bool)
            reached[dc_of[0]] = True
            while not reached.all():
                new = step[reached[dc]]
                if reached[new].all():
                    L = np.flatnonzero(reached[dc_of])
                    assert len(L)>len(H) and n%len(L)==0
                    register(L,gens+(int(t),))
                    break
                reached[new] = True

    classes.sort(key=lambda c:len(c[0]))
    rows, weights = [], []
    for i,(H,gens,og) in enumerate(classes):
        inside = np.zeros(n,dtype=bool)
        inside[H] = True
        row = []
        for K,_,kg in classes[:i+1]:
            count = 0 if len(H)%len(K) else int(inside[kg].all(axis=1).sum())
            m,r = divmod((n//len(H))*count,len(kg))
            assert r == 0
            row.append(m)
        w,r = divmod(n-sum(m*x for m,x in zip(row,weights)),row[-1])
        assert r == 0 and w >= 0
        assert w == len(og)*np.count_nonzero(orders[element_class[H]]==len(H))
        rows.append(row)
        weights.append(w)
    assert sum(weights)==n
    results = []
    for i,(H,gens,og) in enumerate(classes[:-1]):
        if any(row[i] for row in rows[i+1:-1]):
            continue
        omitted = [(j+1,len(K),weights[j]) for j,(K,_,_) in enumerate(classes)
                   if weights[j] and (j>i or rows[i][j]==0)]
        D = sum(w for _,_,w in omitted)
        met = np.zeros(len(sizes),dtype=bool)
        met[element_class[H]] = True
        assert D == int(sizes[~met].sum())
        results.append((n//len(H),D))
        if 325*D < 89*n:
            print("HIT", name, "G generators (zero-based images)",permgens,
                  "H generators",[P[s].tolist() for s in gens],"index",n//len(H),
                  "omitted (class,order,count)",omitted,"margin",89*n-325*D,flush=True)
    print(name,"order",n,"subgroup classes",len(classes),"subgroups",len(known),
          "maximal (index,D)",sorted(results),"minimum",Fraction(min(d for _,d in results),n),
          "seconds",round(monotonic()-start,1),flush=True)

def binary_field(mod):
    q = 1 << (mod.bit_length()-1)
    def mul(a,b):
        r = 0
        while b:
            if b&1:
                r ^= a
            b >>= 1
            a <<= 1
            if a&q:
                a ^= mod
        return r
    def power(a,e):
        r = 1
        for _ in range(e%(q-1) if a else e):
            r = mul(r,a)
        return r
    return q,mul,power

def on_points(points, maps):
    index = {x:i for i,x in enumerate(points)}
    return [[index[f(*v)] for v in points] for f in maps]

def linear3_4():
    q,m,pw = binary_field(0b111)
    def norm(v):
        a = pw(next(x for x in v if x),-1)
        return tuple(m(a,x) for x in v)
    pts = sorted({norm(v) for v in product(range(q),repeat=3) if any(v)})
    return on_points(pts,[lambda x,y,z:norm(v) for v in ()]) if False else on_points(
        pts,[lambda x,y,z:norm((y,z,x)),lambda x,y,z:norm((x^y,y,z)),
             lambda x,y,z:norm((m(2,x),m(pw(2,-1),y),z))])

def suzuki8():
    q,m,pw = binary_field(0b1011)
    def N(x,y):
        return pw(x,6)^m(x,y)^pw(y,4)
    pts = [(1,x,y,N(x,y)) for x,y in product(range(q),repeat=2)]+[(0,0,0,1)]
    def rev(u,x,y,z):
        v = (z,y,x,u)
        k = pw(next(a for a in v if a),-1)
        return tuple(m(a,k) for a in v)
    return on_points(pts,[lambda u,x,y,z:(u,x^u,y^x,z^u^x^y),
                          lambda u,x,y,z:(u,m(2,x),m(pw(2,5),y),m(pw(2,6),z)),rev])

def symplectic4_3():
    def norm(v):
        t = next(a for a in v if a)
        return tuple((a*t)%3 for a in v)
    pts = sorted({norm(v) for v in product(range(3),repeat=4) if any(v)})
    def trans(v):
        def f(a,b,c,d):
            k = a*v[1]-b*v[0]+c*v[3]-d*v[2]
            return norm(tuple((x+k*y)%3 for x,y in zip((a,b,c,d),v)))
        return f
    return on_points(pts,[trans(v) for v in ((1,0,0,0),(0,1,0,0),(0,0,1,0),
                                              (0,0,0,1),(1,0,1,0))])

def unitary3_4():
    Q,m,pw = binary_field(0b10011)
    def norm(v):
        t = pw(next(a for a in v if a),-1)
        return tuple(m(t,a) for a in v)
    pts = sorted({norm((x,y,z)) for x,y,z in product(range(Q),repeat=3)
                  if (x or y or z) and (m(x,pw(z,4))^m(z,pw(x,4))^pw(y,5))==0})
    assert len(pts)==65
    b = next(b for b in range(Q) if b^pw(b,4)==1)
    return on_points(pts,[lambda x,y,z:norm((z,y,x)),lambda x,y,z:norm((x^y^m(b,z),y^z,z)),
                          lambda x,y,z:norm((m(2,x),m(pw(2,3),y),m(pw(2,-4),z)))])

def cycles(n,*cs):
    perm = list(range(n))
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            perm[i-1] = j-1
    return perm

scan("PSL3(4)",linear3_4(),20160)
scan("Sz(8)",suzuki8(),29120)
scan("PSp4(3) = PSU4(2)",symplectic4_3(),25920)
scan("PSU3(4)",unitary3_4(),62400)
scan("M12",[cycles(12,list(range(1,12))),cycles(12,[3,7,11,8],[4,10,5,6]),
            cycles(12,[1,12],[2,11],[3,6],[4,8],[5,9],[7,10])],95040)
```
