```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
import numpy as np
from sympy import Matrix

data = """
0102040810204080 47377612800
0102040811204080 185794560
0102048010204088 4354560
0102080410208040 8847360
0102408010200408 2949120
0102408010200488 69120
0102084010208004 92160
010240c810204c08 92160
0102080c1020c040 12960
0102084010208044 4320
010208401020c04c 3600
0104028010402008 147456
0104028010402088 13824
0120408010020488 4608
0120084010028004 3072
0120080c1002c040 864
0120084010028044 288
012008401002c04c 240
0104080e1060a020 12288
0120048c10066c84 36864
0104208010400288 576
0120648010260488 576
010408201040a00a 384
010420a810602e08 384
0104068010602088 3888
0120084010228044 432
012008401022c04c 90
0104082010608026 72
0104080610608020 42
0104082010408022 54
0201080420108040 737280
1004028001402008 49152
0201408020100488 1152
0201084020108004 6144
1020084001028004 1024
020140c820104c08 6144
0201080c2010c040 864
1020080c0102c040 288
0201084020108044 288
1020084001028044 96
020108402010c04c 240
102008400102c04c 80
1004080e0160a020 3072
1004208001400288 96
100408200140a00a 128
100420a801602e08 128
1004068001602088 1296
1020084001228044 144
102008400122c04c 30
1004082001608026 24
1004080601608020 14
1004082001408022 18
0204078030501088 384
1002468003364288 1152
0204080120408010 768
0210084020018004 512
1032084013028004 512
0210080c2001c040 144
1032080c1302c040 144
0210084020018044 48
1032084013028044 48
021008402001c04c 40
103208401302c04c 40
0204108020500588 48
0210548030170488 48
0204081020408001 32
0204109830401b08 32
0203080c3010c040 77760
0203084030108044 1728
020308403010c04c 90
1004082011608026 144
1004080611608020 21
1004082011408022 27
0204080520508010 288
021008402011c04c 30
0204081020408011 24
0204080330408010 15
0204080f30509010 300
0204081020508015 20
0204081020409019 17
0204081030508017 17
"""
entries = [(tuple(bytes.fromhex(t)), int(c)) for t,c in
           (line.split() for line in data.strip().splitlines())]
H, G = 47377612800, 3311126603366400
assert sum(Q(1,c) for A,c in entries) == 1

unit = np.eye(4,dtype=int)
br = {tuple(2*s*unit[i]) for i in range(4) for s in (-1,1)}
br |= {tuple(2*(s*unit[i]+t*unit[j])) for i,j in combinations(range(4),2)
       for s,t in product((-1,1),repeat=2)}
roots = sorted(br | set(product((-1,1),repeat=4)))
ri = {r:i for i,r in enumerate(roots)}
neg = lambda r: tuple(-v for v in r)
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
def coroot(r):
    return Matrix([8*x//sum(v*v for v in r) for x in r])
CB = Matrix.hstack(*(coroot(r) for r in simple))
CBi = CB.inv()
def dual(a):
    x = Matrix.hstack(*(Matrix(r) for r in simple[::-1])) * CBi * coroot(a)
    return tuple(map(int,x))
assert all(dual(a) in ri and dual(dual(a))==a for a in roots)
def shift(b,a,k):
    return tuple(x+k*y for x,y in zip(b,a))
def root_matrix(a):
    ah = CBi*coroot(a)
    ha = sum((int(v)%2) << (48+j) for j,v in enumerate(ah))
    out = []
    for i,b in enumerate(roots):
        v = 1 << i
        if b == neg(a):
            v ^= ha ^ (1 << ri[a])
        elif b != a:
            p = 0
            while shift(b,a,-p-1) in ri:
                p += 1
            k = 1
            while shift(b,a,k) in ri:
                if comb(p+k,k) % 2:
                    v ^= 1 << ri[shift(b,a,k)]
                k += 1
        out.append(v)
    for j in range(4):
        pairing = Matrix(a).dot(CB[:,j])/4
        out.append((1 << (48+j)) ^ ((int(pairing)%2) << ri[a]))
    return out
def apply(cols, x):
    y = 0
    while x:
        bit = x & -x
        y ^= cols[bit.bit_length()-1]
        x ^= bit
    return y
def lookup(cols):
    tabs = []
    for j in range(0,len(cols),8):
        tab = [0]*256
        for i in range(1,256):
            k = (i & -i).bit_length()-1
            tab[i] = tab[i & (i-1)] ^ (cols[j+k] if j+k < len(cols) else 0)
        tabs.append(np.array(tab, dtype=np.uint64))
    return tabs
def act(tabs, xs):
    y = np.zeros_like(xs)
    for j,t in enumerate(tabs):
        y ^= t[(xs >> (8*j)).astype(np.uint8)]
    return y
bs = [(2,-2,0,0), *simple[:3]]
hg = [a for s in bs for a in (s,neg(s))]
fg = [a for s in simple for a in (s,neg(s))]
dg = [dual(a) for a in hg]
mat = {a:root_matrix(a) for a in set(fg+hg+dg)}
tabs = {a:lookup(c) for a,c in mat.items()}
v0, = [v << 48 for v in range(1,16)
       if all(apply(mat[a], v << 48) == v << 48 for a in hg)]
pts = np.array([v0], dtype=np.uint64)
front = pts
while len(front):
    new = np.unique(np.concatenate([act(tabs[a],front) for a in fg]))
    front = np.setdiff1d(new,pts, assume_unique=True)
    pts = np.union1d(pts,front)
assert len(pts) == G//H == 69888
idx = np.arange(len(pts),dtype=np.int32)
def symroot(a):
    M = [1 << i for i in range(8)]
    p = [i+(4 if x<0 else 0) for i,x in enumerate(a) if x]
    if len(p)==1:
        i, = p
        M[i^4] ^= 1 << i
    else:
        i,j = p
        M[i^4] ^= 1 << j
        M[j^4] ^= 1 << i
    return M
nat = [symroot(a) for a in hg]
def transvections(gens):
    per = []
    for a in gens:
        image = act(tabs[a],pts)
        p = np.searchsorted(pts,image).astype(np.int32)
        assert np.array_equal(pts[p],image)
        per.append(p)
    T = {8: per[hg.index((0,0,0,2))]}
    q = deque(T)
    while q:
        v = q.popleft()
        for M,p in zip(nat,per):
            w = apply(M,v)
            if w not in T:
                T[w] = p[T[v][p]]
                q.append(w)
    assert len(T)==255
    return T
def B(x,y):
    return ((x & (((y & 15)<<4) | (y>>4))).bit_count() & 1)
def fixed(cols,T):
    cols = list(cols)
    p = idx
    for i in range(8):
        x,y = cols[i], 1<<i
        if x==y:
            continue
        if B(x,y):
            vs = [x^y]
        else:
            z = next(z for z in range(1,256) if B(x,z) and B(y,z) and
                     all(B(z^y,1<<j)==0 for j in range(i)))
            vs = [x^z,z^y]
        for v in vs:
            cols = [b^v if B(b,v) else b for b in cols]
            p = T[v][p]
    assert cols == [1<<i for i in range(8)]
    return int(np.count_nonzero(p==idx))
def fixed_column(gens):
    T = transvections(gens)
    return [fixed(A,T) for A,c in entries]
F = fixed_column(hg)
Fd = fixed_column(dg)
covered = sum(Q(1,c*f) for (a,c),f in zip(entries,F))
delta = 1-covered
assert (delta*G).denominator == 1
print("fixed-point histogram on uniform H (value, multiplicity in H):",
      sorted((f,sum(H//c for (_,c),j in zip(entries,F) if j==f)) for f in set(F)))
print("All 81 fixed counts in the order of turn 3:",F)
print("G covered mass, delta, derangements, margin:",
      covered,delta,delta*G,delta-Q(89,325))

# Label H-semisimple parts by their rational characteristic polynomial.
ident = tuple(1<<i for i in range(8))
def order(A):
    V = ident
    for k in range(1,1024):
        V = tuple(apply(A,i) for i in V)
        if V==ident:
            return k
    raise ArithmeticError("unexpected order")
def oddpart(A,k):
    m = k//(k&-k)
    exp = (k&-k)*pow(k&-k,-1,m) if m>1 else 0
    S = ident
    while exp:
        if exp&1:
            S = tuple(apply(A,i) for i in S)
        A = tuple(apply(A,i) for i in A)
        exp >>= 1
    return S
def poly(S):
    M = Matrix(8,8,lambda i,j:(S[j]>>i)&1)
    return tuple(int(v)%2 for v in M.charpoly().all_coeffs())
by = defaultdict(list)
for j,(A,c) in enumerate(entries):
    k = order(A)
    by[poly(oddpart(A,k))].append((j+1,k,c,F[j],Fd[j]))
for rows in by.values():
    m = min(k for j,k,c,f,d in rows)
    sr, = [r for r in rows if r[1]==m]
    print("semisimple H rep #,order,cH,fix,dualfix:",sr,
          "; covered G mass via these H classes:",sum(Q(1,c*f) for j,k,c,f,d in rows))
    if m>1:
        print("  (H rep #,order,cH,fix,dualfix):",rows)
```
