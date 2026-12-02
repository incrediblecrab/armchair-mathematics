```python
from functools import cache
from sympy import ZZ, Matrix, eye, symbols, interpolate, Poly
from sympy.polys.rings import ring

R, y = ring("y", ZZ)
q = y + 2
one, zero = R.one, R.zero

@cache
def G(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return G(n-1, k-1) + q**k * G(n-1, k)

@cache
def weights(T):
    w = [0, 0, 0]
    for S in range(16):
        if not (S & (S << 1)) and not (S & T):
            w[S.bit_count()] += (-1)**(5-S.bit_count()-T.bit_count())
    return w

def flag_rows(D):
    rows = {}
    def visit(r, d, k, T, seen, ways):
        row = rows.setdefault((d,k,seen), [zero]*3)
        for j,w in enumerate(weights(T)):
            row[j] += ways*w
        for s in range(r+1, 6):
            for e in range(max(1,d), min(D,s)+1):
                h = s-e
                if k <= h <= 6-D:
                    visit(s,e,h,T | (1<<(s-1)),seen | (1<<e),
                          ways*G(h,k)*q**(d*(h-k)))
    visit(0,0,0,0,0,one)
    return rows

def endpoint_polys(rows,D,m,n):
    K = 6-D+n
    g = [zero]*3
    for (d,k,seen),ws in rows.items():
        a = (m if seen & 2 else one) if D==2 else (
            one, q+m, q*m+2, 2*q*m+q+m)[(seen>>1)&3]
        f = a*G(K,k)*q**(d*(K-k))
        for j in range(3):
            g[j] += f*ws[j]
    return (g[0], -4*g[0]+2*(q-1)*g[1]-(q-1)**2*g[2], g[2])

for D in (2,3):
    rows = flag_rows(D)
    for endpoint,m in (("low",2*one),("high",q+int(D==2))):
        C = []
        for n in range(6 if D==2 else 1):
            v = endpoint_polys(rows,D,m,n)
            C.append(tuple(v[i]-sum((G(n,j)*c[i] for j,c in enumerate(C)),zero)
                           for i in range(3)))
        for i,label in enumerate(("g0","-4 Gamma(-(q-1)/2)","g2")):
            polys = [c[i] for c in C]
            coeffs = [f.get((s,),0) for f in polys for s in range(f.degree()+1) if f]
            print(D,endpoint,label,"degrees",[f.degree() for f in polys],
                  "min coefficient",min(coeffs),"constant of j=0",polys[0].get((0,),0),
                  "negative coefficients",sum(a<0 for a in coeffs))
            assert polys[0].get((0,),0)>0

# Independent binary check: generate actual flats by spanning the retained columns,
# then invert the paper's reduced kernel. Compress zeta by (rank,image dimension);
# check the lower-flat counts for EVERY representative before using this compression.
def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def direct_binary(m):
    cols = [i for i in range(1,64) if 1 <= (i&3) <= m]
    levels = [{1}]
    for r in range(6):
        nxt = set()
        for u in levels[-1]:
            vecs = list(bits(u))
            for v in cols:
                if not ((u>>v)&1):
                    nxt.add(u | sum(1<<(a^v) for a in vecs))
        levels.append(nxt)
    assert levels[-1] == {(1<<64)-1}
    cells = {}
    for r,level in enumerate(levels):
        for u in level:
            d = len({v&3 for v in bits(u)}).bit_length()-1
            cells.setdefault((r,d),[]).append(u)
    types = sorted(cells)
    n = len(types)
    Z = eye(n)
    for j,(s,d) in enumerate(types):
        for i,(r,e) in enumerate(types):
            if r >= s:
                continue
            counts = {sum((u&v)==u for u in cells[r,e]) for v in cells[s,d]}
            assert len(counts)==1
            Z[i,j] = counts.pop()
    mu = Z.inv()
    def twist(A,b):
        return Matrix(n,n,lambda i,j: A[i,j]*b**(types[j][0]-types[i][0])
                      if i<=j else 0)
    vals = []
    for x in (0,2,3,4,5,6):
        kernel = twist(twist(mu,x)*Z,-1)
        minus_reduced = (x*eye(n)-kernel)/(x-1)
        vals.append((x,minus_reduced.inv()[0,-1]))
    x = symbols("x")
    h = Poly(interpolate(vals,x),x)
    g0 = h.nth(0)
    g1 = h.nth(1)-5*g0
    g2 = h.nth(2)-10*g0-3*g1
    assert h.as_expr().expand() == (g0*(1+x)**5+g1*x*(1+x)**3+g2*x**2*(1+x)).expand()
    print("binary pencil m =",m,"rank sizes",list(map(len,levels)),
          "H ascending",list(reversed(h.all_coeffs())),
          "Gamma",(g0,g1,g2),"Delta",g1**2-4*g0*g2)

direct_binary(2)
direct_binary(3)
```
