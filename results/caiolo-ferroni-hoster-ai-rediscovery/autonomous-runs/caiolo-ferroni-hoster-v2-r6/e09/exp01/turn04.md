```python
# Determine whether the global rank-5 bound R > 2 is sharp in this
# family. Compute a native rank-5 branch symbolically, then cross-check
# two small restrictions by literal Mobius/kernel inversion on their flats.
import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.domains import QQ
from itertools import product
from math import comb
from collections import Counter

P, q = ring("q", QQ)
zero, one = P.zero, P.one
U = [[(-1)**i * comb(d-i, i) for i in range(d//2+1)] for d in range(6)]
line = [sum((q**i for i in range(d)), zero) for d in range(6)]
types = [(d,k,e) for d in range(5) for k in range(d+1)
         for e in ((1,-1) if k else (1,))] + [(5,5,1)]

def symbolic(M):
    lower, L = {}, {}
    for t in types:
        d,k,e = t
        h = d-k
        z = a = b = zero
        if k:
            v = q**(k-1)
            w = e*M**(k//2)*q**((k-1)//2)
            if k%2:
                z = (v-1).exquo(q-1)
                a,b = (v+w)*QQ(1,2),(v-w)*QQ(1,2)
            else:
                z = (v-1+(q-1)*w).exquo(q-1)
                a = b = (v-w)*QQ(1,2)
        hp = {}
        if h: hp[d-1,k,e] = q**k*line[h]
        if z: hp[d-1,k-2,e*M] = z
        if a: hp[d-1,k-1,e] = a
        if b: hp[d-1,k-1,-e] = b
        assert sum(hp.values(),zero) == line[d]
        rows = [{} for j in range(d)]+[{t:one}]
        for j in range(d-1,-1,-1):
            v = {}
            for s,c in hp.items():
                for w,b in lower[s][j].items():
                    v[w] = v.get(w,zero)+c*b
            rows[j] = {w:c.exquo(line[d-j]) for w,c in v.items()}
        lower[t] = rows
        # For zero OR square, exactly the rank-one nonsquare quotients
        # fail: their retained points are precisely their radicals.
        # Anisotropic binary quotients have (q+1)/2 >= 2 square lines;
        # split binary and all higher nonsingular quotients span by zeros.
        if (k,e) == (1,-1):
            continue
        top = int(d==5)
        v = [zero]*((d-top)//2+1)
        if not d:
            v[0] = one
        for j in range(d):
            gap = d-j
            for w,c in rows[j].items():
                if w not in L: continue
                for i,b in enumerate(L[w]):
                    for l,u in enumerate(U[gap-top]):
                        v[i+l] += (-1)**(gap+1)*c*b*u
        L[t] = tuple(v)
    return tuple(p.as_expr() for p in L[5,5,1])

g = symbolic(1)
gm = symbolic(-1)
print("Same polynomial on q=1,3 mod 4:", g==gm)
for label,vals in ([("both",g)] if g==gm else [("1 mod 4",g),("3 mod 4",gm)]):
    A,B,C = vals
    t, = A.free_symbols
    rat = sp.cancel(B**2/(4*A*C))
    print(label, "A,B,C:", tuple(sp.factor(v) for v in vals))
    print("R-2:", sp.factor(rat-2), "limit R:", sp.limit(rat,t,sp.oo),
          "limit q(R-2):", sp.limit(t*(rat-2),t,sp.oo))

def literal(mask):
    # Q = sum x_i^2 over F_3. One vector for every projective point.
    ambient = [v for v in product(range(3),repeat=5) if next((a for a in v if a),0)==1]
    pts = [v for v in ambient if mask & (1 << (sum(a*a for a in v)%3))]
    E = (1<<len(pts))-1
    flats = {E}
    for v in ambient:
        h = sum(1<<j for j,w in enumerate(pts) if sum(a*b for a,b in zip(v,w))%3==0)
        flats.update([f&h for f in flats])
    F = sorted(flats,key=lambda f:(f.bit_count(),f))
    def rank(f):
        bas = {}
        while f:
            bit = f & -f
            f -= bit
            v = list(pts[bit.bit_length()-1])
            for i in range(5):
                if not v[i]: continue
                if i not in bas:
                    bas[i] = [a*v[i]%3 for a in v]
                    break
                v = [(a-v[i]*b)%3 for a,b in zip(v,bas[i])]
        return len(bas)
    rk = list(map(rank,F))
    upper = [[j for j in range(i+1,len(F)) if f & F[j] == f] for i,f in enumerate(F)]
    H = {len(F)-1:(1,)}
    for s in reversed(range(len(F)-1)):
        us = upper[s]
        mu = {s:1}
        rev = {z:[0]*(rk[z]-rk[s]+1) for z in us}
        for y in [s]+us:
            c = mu[y]
            dy = rk[y]-rk[s]
            if y!=s:
                rev[y][dy] += c
            for z in upper[y]:
                mu[z] = mu.get(z,0)-c
                rev[z][dy] += c
        out = [0]*(5-rk[s])
        for z,coeff in rev.items():
            assert sum(coeff)==0
            d = len(coeff)-1
            v = 0
            for j in range(d):
                v -= coeff[j]  # coefficient j after division by x-1
                for k,b in enumerate(H[z]):
                    out[j+k] += (-1)**d*v*b
        H[s] = tuple(out)
    x = sp.Symbol("x")
    f = sp.Poly.from_list(list(reversed(H[0])),x)
    chain = f.sturm()
    def variations(vals):
        s = [int(sp.sign(a)) for a in vals if a!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    st = (variations(p.LC()*(-1)**p.degree() for p in chain),
          variations(p.eval(0) for p in chain))
    print("literal q=3,n=r=5,det square,mask",mask,"flat counts",
          tuple(Counter(rk)[j] for j in range(6)), "H* ascending",H[0],
          "Sturm V(-inf),V(0)",st)
    assert st[0]-st[1]==4
    return H[0]

literal(1)
a,b,c = (int(f.subs(next(iter(f.free_symbols)),3)) for f in gm)
assert literal(3) == (a,4*a+b,6*a+2*b+c,4*a+b,a)
```
