```python
from itertools import product
from math import comb, factorial, prod
from fractions import Fraction

T = sorted((t for t in product(range(6), repeat=3) if sum(t)<=5), key=sum)
samples = [(1,3,3), (1,1,12), (1,5,12)]
sample_rows = {t: [] for t in samples}
corners = [(d,a,e) for d,a,e in product(range(1,5),range(1,4),range(4))
           if d+2*a+e>=6]

def compute(q):
    den = [prod(q**n-q**s for s in range(n)) for n in range(6)]
    G = [[prod(q**n-q**s for s in range(i))//den[i] if n>=i else 0
          for i in range(6)] for n in range(13)]
    def number(y,t):
        d,a,b = y
        k,i,j = t
        return (G[d][k]*G[a][i]*G[b][j]*q**((d-k)*(i+j))
                if d>=k and a>=i and b>=j else 0)
    fac = [[1]]
    for n in range(5):
        old = fac[-1]
        fac.append([a-q**n*b for a,b in zip([0]+old,old+[0])])

    # U=(zeta^rev)^sgn, V=zeta^sgn, K=(V-xU)/(1-x).
    # The definitions give H*=K^(-1) U. Compute the bottom row F
    # of K^(-1) through x^2; K_st=(-1)^s (1+...+x^s), s=rho_st.
    F, W, gam = {}, {}, [{},{},{}]
    for t in T:
        k,i,j = t
        r = sum(t)
        f = [int(r==0),0,0]
        for u,fu in F.items():
            n = number(t,u)
            if not n:
                continue
            s = r-sum(u)
            for m in range(3):
                f[m] -= (-1)**s*n*sum(fu[m-h] for h in range(min(m,s)+1))
        F[t] = f
        s = 6-r
        h0,h1,h2 = [(-1)**(s+1)*sum(f[m-h] for h in range(min(m,s-1)+1))
                    for m in range(3)]
        W[t] = (h0,h1-5*h0,h2-3*h1+5*h0)
        scale,rem = divmod(den[5],den[k]*den[i]*den[j]*q**(k*(i+j)))
        assert rem==0
        for p,cp in enumerate(fac[k]):
            for l,cl in enumerate(fac[i]):
                for z,cz in enumerate(fac[j]):
                    mon = (p+i+j,l+z,z)
                    n = cp*cl*cz*scale
                    for P,w in zip(gam,W[t]):
                        P[mon] = P.get(mon,0)+n*w
    for y in samples:
        g = tuple(sum(number(y,t)*w[m] for t,w in W.items()) for m in range(3))
        sample_rows[y].append(g)
        if q==2 and y==(1,3,3):
            assert g==(7168,104752,121384)

    # Try the stronger discriminant margin 4*Delta-gamma_1^2.
    D = {}
    for h,l,mul in [(1,1,3),(0,2,-16)]:
        for (i,j,k),v in gam[h].items():
            for (p,s,t),w in gam[l].items():
                mon = (i+p,j+s,k+t)
                D[mon] = D.get(mon,0)+mul*v*w

    bins = {(b,tail,n): [(j,comb(n,j)*q**(b*(n-j)))
                          for j in range(n+1 if tail else 1)]
            for b in range(5) for tail in (False,True) for n in range(11)}
    out = {}
    def visit(axis,P,cell):
        if axis==3:
            if cell in corners:
                out.update({(cell,m):v for m,v in P.items() if v})
            return
        lo,hi = ((1,4),(1,3),(0,3))[axis]
        for b in range(lo,hi+1):
            R = {}
            for m,c in P.items():
                if c:
                    for j,n in bins[b,b==hi,m[axis]]:
                        t = m[:axis]+(j,)+m[axis+1:]
                        R[t] = R.get(t,0)+n*c
            visit(axis+1,R,cell+(b,))
    visit(0,D,())
    return out

def newton(vals):
    co = []
    while vals:
        co.append(vals[0])
        vals = [v-u for u,v in zip(vals,vals[1:])]
    while co and not co[-1]:
        co.pop()
    return co

rows = [compute(q) for q in range(2,174)]
keys = sorted(set().union(*(row.keys() for row in rows)))
bad = []
deg = npos = 0
for key in keys:
    co = newton([row.get(key,0) for row in rows])
    assert len(co)<=171
    if min(co)<0:
        bad.append((key,next(i for i,v in enumerate(co) if v<0)))
    deg = max(deg,len(co)-1)
    npos += sum(v>0 for v in co)
print("strong bound: boxes, coefficient polynomials, max degree, positive differences, failed:",
      len(corners),len(keys),deg,npos,len(bad))
print("first failures:",bad[:3])
print("all corner constants positive at q=2:",
      all(rows[0].get((c,(0,0,0)),0)>0 for c in corners))
for y,seq in sample_rows.items():
    dl = []
    for m in range(3):
        co = newton([g[m] for g in seq])
        d = len(co)-1
        assert d<=5*sum(y)+10
        dl.append((d,Fraction(co[-1],factorial(d))))
    (d0,c0),(d1,c1),(d2,c2) = dl
    assert 2*d1>=d0+d2
    limit = 1-4*c0*c2/c1**2 if 2*d1==d0+d2 else 1
    print("dimensions",y,"gamma (q-degree, leading coefficient):",dl,
          "limit Delta/gamma1^2:",limit)
```
