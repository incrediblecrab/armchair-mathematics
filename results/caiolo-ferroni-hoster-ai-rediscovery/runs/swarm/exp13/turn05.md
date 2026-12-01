```python
from fractions import Fraction
from math import lcm, prod
from time import monotonic

start = monotonic()

def limits():
    if monotonic()-start > 268:
        raise TimeoutError

def value(a,b,x):
    # Evaluate the finite-difference Q^k formula at odd negative x.
    # With s=2k-j the second b-th power separates into factors in j and s.
    r = a+2*b+1
    t, h = 1-x, (1-x)//2
    ell = [3*(j*h)**2+(1-2*x)*j*h for j in range(r+3)]
    rr = [3*(s*h)**2+3*x*s*h+x*x for s in range(2*r+5)]
    u = [(s*t+x)**a for s in range(2*r+5)]
    v = [(j*t)**(a+b) for j in range(r+3)]
    w = [(3*s*h+(1+x)//2)**b for s in range(2*r+5)]
    f = []
    for k in range(1,r+3):
        q = 0
        for j in range(k):
            s = 2*k-j
            q += u[s]*(ell[j]+rr[s])**b - v[j]*w[s]
        f.append(t*q-v[k]*w[k])
    delta = []
    while f:
        delta.append(f[0])
        f = [y-x0 for x0,y in zip(f,f[1:])]
    assert delta.pop() == 0
    v0, den = delta[-1], 1
    for c in delta[-2::-1]:
        den *= t
        v0 = v0*x+c*den
    y,rem = divmod(v0,den)
    assert not rem
    return y

def gamma(a,b):
    # Interpolate F(z)=z^d Gamma(1/z). At x=-i its argument is
    # z=-(i-1)^2/i, and H(x)=x^d(1+x)^(n mod 2) F(z).
    n = a+2*b
    d = n//2
    nodes = list(range(3,2*d+4,2))
    P = [1]
    weights = []
    for i in nodes:
        limits()
        y = value(a,b,-i)
        if n%2:
            y,rem = divmod(y,1-i)
            assert not rem
        den = prod((j-i)*(i*j-1) for j in nodes if j!=i)
        weights.append(Fraction((-1)**d*y,den))
        s = (i-1)**2
        P = [i*P[0],*(s*u+i*v for u,v in zip(P,P[1:])),s*P[-1]]
    den = lcm(*(w.denominator for w in weights))
    g = [0]*(d+1)
    for i,w in zip(nodes,weights):
        scale = (den//w.denominator)*w.numerator
        q,s = 0,(i-1)**2
        for k,c in enumerate(P[:-1]):
            q,rem = divmod(c-s*q,i)
            assert not rem
            g[k] += scale*q
        assert s*q == P[-1]
    assert all(v%den==0 for v in g)
    g = [v//den for v in g]
    assert g[0]==2**a*3**b-2**b and min(g)>0
    return tuple(g)

def sign(g,m,e):
    y = g[-1]
    if e>=0:
        u = m<<e
        for c in g[-2::-1]:
            y = y*u+c
    else:
        for i,c in enumerate(g[-2::-1],1):
            y = m*y+(c<<(-e*i))
    return (y>0)-(y<0)

def propose(g,n):
    d = len(g)-1
    for density in (1,2,4,8,16):
        runs = []
        for e in range(2*n.bit_length()+4,-n-18,-1):
            k = max(0,(density*n//(1+abs(e))**2).bit_length())
            w = 1<<k
            for m in range(2*w-1,w-1,-1):
                pt = (-m,e-k)
                s = sign(g,*pt)
                if s:
                    if not runs or runs[-1][0]!=s:
                        runs.append((s,[]))
                    runs[-1][1].append(pt)
        if len(runs)==d+1:
            return [runs[0][1][0],*(v[len(v)//2] for s,v in runs[1:-1]),(0,0)]
    return None

def cert(g,pts):
    return pts is not None and all(sign(g,*pt)==(-1)**(len(g)-1-i)
                                    for i,pt in enumerate(pts))

def compare(g,h,left,right,k):
    # +1 iff root k of h is strictly to the right of root k of g.
    e = min(left[1],right[1])
    l,r = left[0]<<(left[1]-e),right[0]<<(right[1]-e)
    sleft = (-1)**(len(g)-1-k)
    for _ in range(450):
        m,e = l+r,e-1
        sg,sh = sign(g,m,e)*sleft,sign(h,m,e)*sleft
        if sg!=sh:
            return 1 if sg<sh else -1
        if not sg:
            return 0
        l,r = (m,2*r) if sg>0 else (2*l,m)
    return 0

saved = {}
for a,b in [(3,3),(6,2),(100,100),(46,127),(298,1),(2,149),
            (120,120),(50,155),(358,1),(2,179),(140,140)]:
    try:
        g = gamma(a,b)
    except TimeoutError:
        print("stopped before completing",(a,b),flush=True)
        break
    n,d = a+2*b,len(g)-1
    if (a,b)==(3,3):
        assert g==(208,118339,3513702,15770148,10064628)
    if (a,b)==(6,2):
        assert g==(572,623607,30143792,231358909,325696588,43198739)
    if n not in saved:
        saved[n] = (propose(g,n),{})
    pts,others = saved[n]
    common = cert(g,pts)
    if not common:
        local = propose(g,n)
        if not cert(g,local):
            import sympy as sp
            f = sp.Poly.from_list(list(reversed(g)),sp.Symbol("z"))
            facts = f.sqf_list()[1]
            count = sum(m*h.count_roots(-sp.oo,0) for h,m in facts)
            print("classical Sturm", (a,b), count, "of",d,flush=True)
            if count!=d:
                print("COUNTEREXAMPLE",(a,b),"degree H",n,"gamma ascending",g,flush=True)
                break
    print("verified",(a,b),"degree H",n,"negative gamma roots",d,
          "common grid",common,"time",round(monotonic()-start,1),flush=True)
    if common:
        for b0,h in others.items():
            first,second = (g,h) if b<b0 else (h,g)
            v = [compare(first,second,pts[k],pts[k+1],k) for k in range(d)]
            print("fixed degree",n,"b increasing",sorted((b,b0)),
                  "matched roots right/left/unresolved",tuple(v.count(j) for j in (1,-1,0)),flush=True)
        others[b] = g
```
