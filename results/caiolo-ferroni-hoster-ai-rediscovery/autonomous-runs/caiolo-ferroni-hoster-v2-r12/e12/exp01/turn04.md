```python
from collections import Counter
from functools import lru_cache
from itertools import product, combinations
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

# Self-contained final pair: no files or checkpoints from earlier runs.
start = monotonic()
p, s, K = 4, 2, 9
mul = np.array(((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2)), dtype=np.uint8)
even = sum(1 << (2*i) for i in range(K))
size = 4**K
def double(v):
    a, b = v & even, (v >> 1) & even
    return b | ((a ^ b) << 1)
D = [double(v) for v in range(size)]
scale = (None, range(size), D, [v ^ D[v] for v in range(size)])
inv = (0,1,3,2)
norm = [0] + [scale[inv[v >> ((v.bit_length()-1) & ~1)]][v] for v in range(1,size)]

def coordinates(X):
    piv, Y = {}, []
    for v in X:
        z = 0
        while v:
            i = (v.bit_length()-1) & ~1
            a = v >> i
            if i not in piv:
                e = 1 << (2*len(piv))
                A = scale[inv[a]]
                piv[i] = A[v], A[z ^ e]
                z = e
                break
            u,t = piv[i]
            v ^= scale[a][u]
            z ^= scale[a][t]
        assert z
        Y.append(norm[z])
    return len(piv), tuple(sorted(Y))

def pack(x):
    return sum(v << (2*i) for i,v in enumerate(x))

pts = [(1,*A,b,a,*B) for A in product((2,3), repeat=p)
       for b in (1,2,3) if b not in A for a in (2,3)
       for B in product(tuple(x for x in (1,2,3) if x != a), repeat=s)]
X = tuple(map(pack,pts))
pointset = {norm[v] for v in X}
assert len(pointset) == len(X) == 144 and coordinates(X)[0] == 9
for u,v in combinations(X,2):
    assert all(norm[u ^ scale[a][v]] not in pointset for a in (1,2,3))

def sections(k,Y):
    Y = np.array(Y, dtype=np.uint32)
    rows = np.zeros((1,len(Y)), dtype=np.uint8)
    counts = Counter()
    for i in range(k):
        a = ((Y >> (2*i)) & 3).astype(np.uint8)
        h = rows ^ a
        z = np.packbits(h == 0, axis=1, bitorder="little")
        keys, freq = np.unique(z.view("V"+str(z.shape[1])).ravel(), return_counts=True)
        for key,w in zip(keys,freq):
            counts[int.from_bytes(key.tobytes(),"little")] += int(w)
        if i+1 < k:
            rows = np.concatenate((rows,h,rows ^ mul[2,a],rows ^ mul[3,a]))
    assert sum(counts.values()) == (4**k-1)//3
    return counts

def top_orbits():
    ix = {x:i for i,x in enumerate(pts)}
    A, B = list(range(1,p+1)), list(range(p+3,p+s+3))
    ops = [('swap',i,j) for I in (A,B) for i,j in zip(I,I[1:])]
    ops += [('add',i,p+2) for i in B]
    ops += [('trans',B[0],B[1]),('three',*A[:3]),('frob',0,0)]
    tables = []
    for op,i,j,*rest in ops:
        perm = []
        for x in pts:
            y = list(x)
            if op == 'swap':
                y[i],y[j] = y[j],y[i]
            elif op == 'add':
                y[i] ^= y[j]
            elif op == 'trans':
                y[i] ^= y[j] ^ y[0]
            elif op == 'three':
                y[i] ^= y[j] ^ y[rest[0]]
            else:
                y = [(0,1,3,2)[v] for v in x]
            perm.append(ix[tuple(y)])
        assert sorted(perm) == list(range(len(X)))
        table = []
        for startbit in range(0,len(X),8):
            row = [0]*256
            for n in range(1,256):
                t = n & -n
                j0 = startbit+t.bit_length()-1
                row[n] = row[n ^ t] | (1 << perm[j0])
            table.append(row)
        tables.append(table)
    todo, out = dict(sections(K,X)), []
    while todo:
        m,w = todo.popitem()
        stack = [m]
        while stack:
            a = stack.pop()
            digits = a.to_bytes(len(tables[0]),"little")
            for table in tables:
                b = sum(row[d] for row,d in zip(table,digits))
                if b in todo:
                    stack.append(b)
                    w += todo.pop(b)
        out.append((m,w))
    assert sum(w for _,w in out) == (4**K-1)//3
    return sorted(out, key=lambda a:(a[0].bit_count(),a[0]))

@lru_cache(None)
def uniform(k,n):
    out = []
    for mask in range(1 << max(0,k-1)):
        j,w = n,1
        while mask:
            i = mask.bit_length()
            w *= comb(j,i)
            mask ^= 1 << (i-1)
            j = i
        out.append(w)
    return tuple(out)

@lru_cache(8192)
def coloop(k,F):
    out = []
    for t in range(1 << k):
        a = [i+1 for i in range(k) if t >> i & 1]
        z = 0
        for cut in range(len(a)+1):
            b = 0
            for j,h in enumerate(a):
                q = h-(j >= cut)
                if 0 < q < k:
                    b |= 1 << (q-1)
            z += F[b]
        out.append(z)
    return tuple(out)

@lru_cache(None)
def tables(k):
    V = np.arange(4**k, dtype=np.uint32)
    H = np.array([v for v in range(1,4**k) if norm[v] == v],dtype=np.uint32)
    A = np.zeros((len(V),len(H)),dtype=np.uint8)
    for i in range(k):
        a,b = (V >> (2*i)) & 3,(H >> (2*i)) & 3
        A ^= mul[a[:,None],b]
    A = np.ascontiguousarray(A == 0,dtype=np.uint8)
    base = [1 << (2*i) for i in range(k)]
    ha = A[base].sum(axis=0,dtype=np.uint8)
    if k == 4:
        return A,ha
    H = list(map(int,H))
    ind = {v:i for i,v in enumerate(H)}
    lines = []
    for i,u in enumerate(H):
        seen = set()
        for j in range(i+1,len(H)):
            if j in seen:
                continue
            v = H[j]
            other = [ind[norm[u ^ scale[a][v]]] for a in range(1,4)]
            seen.update(other)
            if min(other) > j:
                lines.append([i,j,*other])
    assert len(lines) == 5797
    L = np.array(lines,dtype=np.int32)
    P = np.ascontiguousarray(A[:,L[:,0]] & A[:,L[:,1]])
    pa = P[base].sum(axis=0,dtype=np.uint8)
    return A,ha,P,pa,L

def lower2(n):
    return (1,n,comb(n,2),n*(n-1))

def planes(triples,hist):
    out = [triples*z for z in (1,3,3,6)]
    for m in np.flatnonzero(hist):
        m = int(m)
        w,c = int(hist[m]),comb(m,3)
        for i,(a,b) in enumerate(zip(lower2(m),(1,3,3,6))):
            out[i] += w*(a-c*b)
    return tuple(out)

def small(k,Y):
    n = len(Y)
    extra = [v for v in Y if v & (v-1)]
    assert len(extra) == n-k
    tab = tables(k)
    def sizes(A,b):
        return b+A[extra].sum(axis=0,dtype=np.uint8)
    H = sizes(*tab[:2])
    if k == 4:
        return lower2(n)+planes(comb(n,3),np.bincount(H[H >= 4]))
    P = sizes(*tab[2:4])
    rich = P >= 4
    L,m = tab[4][rich],P[rich]
    good = H >= 4
    good[L[H[L] == m[:,None]]] = False
    h = H[good].astype(np.int64)
    hm = np.zeros(n+1,dtype=np.int64)
    np.add.at(hm,m,good[L].sum(axis=1,dtype=np.int64))
    pairs = int((h*(h-1)).sum())//2
    triples = int((h*(h-1)*(h-2)).sum())//6
    return (lower2(n)+planes(comb(n,3),np.bincount(m))
            +(len(h),int(h.sum()),pairs,2*pairs)+planes(triples,hm))

def selected(Y,m):
    out = []
    while m:
        b = m & -m
        out.append(Y[b.bit_length()-1])
        m ^= b
    return tuple(out)

def accumulate(acc,Y,items):
    types = Counter()
    for m,w in items:
        n = m.bit_count()
        if n >= 3:
            key = (3,uniform(3,3)) if n == 3 else solve(selected(Y,m))
            types[key] += w
    for (j,F),w in types.items():
        ff = F+F
        for t in range(4,len(ff)):
            acc[t] += w*ff[t]

def finish(k,n,acc):
    f = list(lower2(n))+list(acc[4:])
    for t in range(4,len(f)):
        f[t], rem = divmod(f[t],(4**(k-t.bit_length())-1)//3)
        assert not rem
    return tuple(f)

@lru_cache(60000)
def core(k,Y):
    if k <= 5:
        return small(k,Y)
    acc = [0]*(1 << (k-1))
    accumulate(acc,Y,sections(k,Y).items())
    return finish(k,len(Y),acc)

@lru_cache(70000)
def solve(Y):
    n = len(Y)
    if n <= 3:
        return n,uniform(n,n)
    k,Y = coordinates(Y)
    if n == k or k <= 3:
        return k,uniform(k,n)
    used = 0
    for v in Y:
        if v & (v-1):
            used |= (v | (v >> 1)) & even
    keep = [i for i in range(k) if used >> (2*i) & 1]
    l = len(keep)
    if l < k:
        Z = tuple(sorted(sum(((v >> (2*i)) & 3) << (2*j) for j,i in enumerate(keep))
                         for v in Y if v & (used | (used << 1))))
        kk,F = solve(Z)
        assert kk == l
        for j in range(l,k):
            F = coloop(j,F)
        return k,F
    if n == k+1:
        return k,uniform(k,n)
    return k,core(k,Y)

O = top_orbits()
print("Final pair", (p,s), "rank", K, "points",len(X),"hyperplane-trace orbits",len(O),flush=True)
acc = [0]*(1 << (K-1))
for i in range(0,len(O),16):
    accumulate(acc,X,O[i:i+16])
    if i % 64 == 0:
        print("traces processed",min(i+16,len(O)),"elapsed",round(monotonic()-start,1),flush=True)
F = finish(K,len(X),acc)
print("Flat counts:", [1]+[F[1 << i] for i in range(K-1)]+[1],flush=True)

coeff = {
    (2,2,7): (1109052,28496355,61707643,8971895),
    (2,3,7): (175809774,5328899642,13595731076,2331666354),
    (2,3,8): (382394292,14554006649,51295790004,21665550543),
    (3,2,7): (56690019,1796924208,4857266461,898665216),
    (3,2,8): (111864654,4659946087,17997136416,8227449263),
    (2,4,7): (16834974975,566091702525,1620865964306,320915993657),
    (2,4,8): (134668000530,6356930641972,27319038582884,13612584822440),
    (2,4,9): (327182810220,17788386953691,93714424988025,77609667898694,6347861903353),
    (3,3,7): (6000573012,211293489116,628237854328,128845609372),
    (3,3,8): (43498816893,2228070884723,10231266729030,5439683571763),
    (3,3,9): (101167851330,6102911345415,34727434381365,30494681160004,2541401349983),
}
for r in range(7,K+1):
    H = [0]*r
    for t in range(1 << (r-1)):
        rr = [0]+[i+1 for i in range(r-1) if t >> i & 1]+[r]
        a = [1]
        for lo,hi in zip(rr,rr[1:]):
            width = hi-lo+(hi != r)
            b = [0]*(len(a)+width-1)
            for i,z in enumerate(a):
                for j in range(width):
                    b[i+j] += z
            a = b
        v = (-1)**(t.bit_count()+r+1)*F[t]
        for i,z in enumerate(a):
            H[i] += v*z
    assert H == H[::-1]
    d = (r-1)//2
    g = []
    for i in range(d+1):
        g.append(H[i]-sum(g[j]*comb(r-1-2*j,i-j) for j in range(i)))
    h = list(F[:1 << (r-1)])
    for i in range(r-1):
        for t in range(len(h)):
            if t >> i & 1:
                h[t] -= h[t ^ (1 << i)]
    g2 = [0]*(d+1)
    for t in range(1 << (r-2)):
        if not (t & (t << 1)):
            g2[t.bit_count()] += h[(len(h)-1) ^ t]
    assert g == g2
    coeff[p,s,r] = tuple(g)
    print("New case", (p,s,r), "Q descending",g,"H ascending",H,flush=True)

y = sp.Symbol("y")
cuts = {7:(-5,-1),8:(-9,-2),9:(-20,-3,-sp.Rational(1,2))}
summary, intervals = Counter(), {}
for key,g in sorted(coeff.items()):
    r = key[2]
    Q = sp.Poly.from_list(g,y,domain=sp.QQ)
    sq = Q.sqf_part()
    zero = int(sq.eval(0) == 0)
    seq = (sq.exquo(sp.Poly(y,y,domain=sp.QQ)) if zero else sq).sturm()
    def variations(at):
        v = [sp.sign(z.LC())*(-1)**z.degree() if at == -sp.oo
             else sp.sign(z.LC()) if at == sp.oo else sp.sign(z.eval(at)) for z in seq]
        v = [z for z in v if z]
        return sum(a != b for a,b in zip(v,v[1:]))
    a,b,c = map(variations,(-sp.oo,0,sp.oo))
    signs = ((-1)**Q.degree()*int(sp.sign(Q.LC())),
             *(int(sp.sign(Q.eval(t))) for t in (*cuts[r],0)))
    summary[r,sq.degree(),(a,b,c),(a-b,zero,b-c),signs] += 1
    if a-b == sq.degree() == Q.degree():
        intervals[key] = [ab for ab,m in Q.intervals(eps=sp.Rational(1,10**7))]
    else:
        print("Exceptional root count",key,g,(a-b,zero,b-c),flush=True)
print("Summary (rank, squarefree degree, Sturm, distinct (-,0,+), cut signs):",dict(summary))
motion = Counter()
for (p,s,r),U in sorted(intervals.items()):
    for (pp,ss,rr),V in sorted(intervals.items()):
        if r == rr and p+s == pp+ss and p < pp:
            order = tuple("left" if v[1] < u[0] else "right" if u[1] < v[0] else "overlap"
                          for u,v in zip(U,V))
            print("Fixed total, ordered roots:",(p,s,r),"to",(pp,ss,rr),order)
            motion.update(order)
print("Fixed-total comparisons:",dict(motion))
for key,U in sorted(intervals.items()):
    if key[2] == 9:
        print("Rank-nine outer root enclosures",key,U[0],U[-1])
```
