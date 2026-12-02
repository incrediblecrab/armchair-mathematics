```python
from functools import cache
from math import prod

@cache
def flags(r):
    d = r-1
    stable = [s for s in range(1 << (d-1)) if not (s & (s << 1))]
    out = []
    for mask in range(1 << d):
        ranks = [j for j in range(1,r) if mask & (1 << (j-1))]
        w = [0]*(1+d//2)
        for s in stable:
            if not (s & mask):
                h = s.bit_count()
                w[h] += (-1)**(d-h-mask.bit_count())
        gaps = [b-a for a,b in zip([0]+ranks,ranks)]
        out.append((ranks[0] if ranks else 0, sum(gaps), gaps, w))
    return out

def evaluator(r,q):
    d = r-1
    p = [q**i for i in range(d+1)]
    f = [prod(t-1 for t in p[1:i+1]) for i in range(d+1)]
    scale = p[d]**0 * q**(d*(d-1)//2)*f[d]
    table = {}
    for j,k,gaps,w in flags(r):
        den = q**(k*(k-1)//2)*prod(f[e] for e in gaps)
        factor,rem = divmod(scale,den)
        assert not rem
        col = table.setdefault((j,k),[0]*len(w))
        for i,b in enumerate(w):
            col[i] += factor*b
    const = table.pop((0,0))
    def prefix(V):
        a = [1]
        for i in range(d):
            a.append(a[-1]*(V-p[i]))
        return a
    def at(U,V,m=None):
        a,b = prefix(U),prefix(V)
        if m is None:
            N = [h-i for h,i in zip(a,b)]
        else:
            assert V*q == U and V % q == 0
            c = prefix(V//q)
            N = [h-m*i+(m-1)*j for h,i,j in zip(a,b,c)]
        g = const.copy()
        for j in range(1,d+1):
            t = N[j]
            for k in range(j,d+1):
                for i,w in enumerate(table[j,k]):
                    g[i] += t*w
                t *= U-p[k]
        return tuple(g)
    return scale,at

def cubic(g):
    a,b,c,d = g
    return (b*c)**2-4*a*c**3-4*d*b**3-27*(a*d)**2+18*a*b*c*d

def quad(g):
    a,b,c = g
    return b*b-4*a*c

def mixed(g,h):
    return 2*g[1]*h[1]-4*(g[0]*h[2]+g[2]*h[0])

def diff(a):
    b = []
    while a:
        b.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return b

def pencil(q):
    scale,E = evaluator(6,q)
    rows = [[],[],[]]
    for u in range(11):
        U = q**6+q*q*u
        a,b = E(U,U//q,1),E(U,U//q,q-1)
        if q==2 and u==0:
            assert a==tuple(scale*v for v in (9765,81252,78335))
        for row,x in zip(rows,(quad(a),mixed(a,b),quad(b))):
            row.append(x)
    return [v for row in rows for v in diff(row)]

def single(q):
    scale,E = evaluator(7,q)
    base = q**6
    out = []
    for s in range(6):
        out.extend(diff([cubic(E(q*base+u,q**s)) for u in range(25)]))
    rows = []
    for v in range(25):
        V = base+v
        rows.append(diff([cubic(E(q*V+u,V)) for u in range(25-v)]))
    out.extend(c for i in range(25) for c in diff([row[i] for row in rows[:25-i]]))
    if q==2:
        assert E(128,64)==tuple(scale*v for v in (615195,6600833,11353866,1747565))
    return out

def check(name,F,bound):
    sample = [F(q) for q in range(2,2+bound+2)]
    total = zero = neg = 0
    witness = None
    for col,a in enumerate(zip(*sample)):
        coef = diff(list(a))
        assert coef.pop()==0, (name,"degree check",col)
        total += len(coef)
        zero += coef.count(0)
        neg += sum(c<0 for c in coef)
        if witness is None and min(coef)<0:
            k = next(k for k,c in enumerate(coef) if c<0)
            witness = col,k,coef[k]
    print(name,"(total,zero,negative) Newton coefficients:",(total,zero,neg),
          "first negative:",witness,flush=True)
    offsets = (0,11,22) if name=="pencil" else (0,25,50,75,100,125,150)
    print(name,"all block constants strictly positive:",all(sample[0][i]>0 for i in offsets),
          flush=True)

# Scaled flag ending at k: degree in q <= d^2 + r*k - k*(k-1)/2 - k.
# Each gap denominator divides the cleared common denominator as a polynomial.
# Each flag has total degree <= d in the slack variables u,v.
check("pencil",pencil,2*(25+6*5-10-5))
check("single",single,4*(36+7*6-15-6))
```
