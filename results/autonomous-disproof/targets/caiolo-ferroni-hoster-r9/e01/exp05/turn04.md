```python
from functools import cache
from math import prod

@cache
def flag_types(r):
    d = r-1
    stable = [s for s in range(1 << (d-1)) if not (s & (s << 1))]
    out = []
    for T in range(1 << d):
        ranks = [j for j in range(1,r) if (T >> (j-1)) & 1]
        gaps = [b-a for a,b in zip([0]+ranks,ranks)]
        w = [0]*(1+d//2)
        for s in stable:
            if not (s & T):
                w[s.bit_count()] += (-1)**(d-s.bit_count()-T.bit_count())
        out.append((ranks[0] if T else 0,sum(gaps),gaps,w))
    return out

def pencil_endpoints(r,q):
    d = r-1
    p = [q**i for i in range(d+1)]
    f = [prod(t-1 for t in p[1:i+1]) for i in range(d+1)]
    scale = q**(d*(d-1)//2)*f[d]
    table = {}
    for j,k,gaps,w in flag_types(r):
        den = q**(k*(k-1)//2)*prod(f[e] for e in gaps)
        z,rem = divmod(scale,den)
        assert not rem
        col = table.setdefault((j,k),[0]*len(w))
        for i,v in enumerate(w):
            col[i] += z*v
    def prefix(V):
        a = [1]
        for j in range(d):
            a.append(a[-1]*(V-p[j]))
        return a
    def at(u):
        U = q**r + q*q*u
        A,B,C = (prefix(U//h) for h in (1,q,q*q))
        left = table[0,0].copy()
        right = left.copy()
        for j in range(1,r):
            l = A[j]-B[j]
            h = A[j]-(q-1)*B[j]+(q-2)*C[j]
            for k in range(j,r):
                for i,w in enumerate(table[j,k]):
                    left[i] += w*l
                    right[i] += w*h
                l *= U-p[k]
                h *= U-p[k]
        return left,right
    return scale,at

def disc(g):
    a,b,c,d = g
    return (b*c)**2-4*a*c**3-4*d*b**3-27*(a*d)**2+18*a*b*c*d

def polar(a,b):
    # Ordinary coefficients of disc(a+z*b), not values at five pencil sizes.
    def ev(z):
        return disc([x+z*y for x,y in zip(a,b)])
    c0,c4 = disc(a),disc(b)
    plus,minus = ev(1),ev(-1)
    c2 = (plus+minus)//2-c0-c4
    odd = (plus-minus)//2
    c3,rem = divmod(ev(2)-c0-2*odd-4*c2-16*c4,6)
    assert not rem
    return (c0,odd-c3,c2,c3,c4)

def diff(a):
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

for r in (7,8):
    d = r-1
    bu = 4*d
    bq = 4*(d*d+r*d-d*(d-1)//2-d)
    rows = []
    for q in range(2,bq+4):
        scale,at = pencil_endpoints(r,q)
        if q==2:
            a,b = at(0)
            assert a==b
            g = [v//scale for v in a]
            assert a==[scale*v for v in g]
            H = [0]*r
            from math import comb
            for i,v in enumerate(g):
                for j in range(r-2*i):
                    H[i+j] += v*comb(d-2*i,j)
            print("base q=2,n=r,m=1:",r,"gamma",g,"H*",H,"Delta",disc(g),flush=True)
        values = [polar(*at(u)) for u in range(bu+2)]
        cols = []
        for v in zip(*values):
            c = diff(list(v))
            assert c.pop()==0
            cols.extend(c)
        rows.append(cols)
    stats = [[0,0,0] for _ in range(5)]
    firstneg = None
    for i,col in enumerate(zip(*rows)):
        c = diff(list(col))
        assert c.pop()==0
        block,j = divmod(i,bu+1)
        st = stats[block]
        st[0] += len(c)
        st[1] += c.count(0)
        st[2] += sum(x<0 for x in c)
        if min(c)<0 and firstneg is None:
            k = next(k for k,x in enumerate(c) if x<0)
            firstneg = (block,j,k)
    print("r",r,"bounds (q,u)",(bq,bu),
          "Newton (total,zero,negative) by polarization order",stats,
          "first negative index",firstneg,
          "all five base constants positive",all(rows[0][i*(bu+1)]>0 for i in range(5)),
          flush=True)
```
