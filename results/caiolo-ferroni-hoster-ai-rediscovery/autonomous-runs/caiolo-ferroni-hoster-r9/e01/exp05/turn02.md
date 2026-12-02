```python
from math import prod
from functools import cache
from time import monotonic

# Clear all Gaussian denominators with D=q^(d choose 2)*prod_{i=1}^d(q^i-1),
# d=r-1. Group flags by first rank j and last rank k.
@cache
def flag_types(r):
    d = r-1
    full = (1 << d)-1
    out = []
    for T in range(full+1):
        ranks = [j for j in range(1,r) if T >> (j-1) & 1]
        wt = [0]*(d//2+1)
        for S in range(1 << (d-1)):
            if (S & (S << 1)) or (T & S):
                continue
            wt[S.bit_count()] += (-1)**(d-S.bit_count()-T.bit_count())
        gaps = tuple(b-a for a,b in zip([0]+ranks,ranks))
        out.append((ranks[0] if T else 0,ranks[-1] if T else 0,gaps,wt))
    return out

def evaluator(r,q):
    d = r-1
    p = [q**i for i in range(d+1)]
    f = [prod(p[i]-1 for i in range(1,j+1)) for j in range(d+1)]
    D = q**(d*(d-1)//2)*f[d]
    grouped = {}
    for j,k,gaps,wt in flag_types(r):
        den = q**(k*(k-1)//2)*prod(f[e] for e in gaps)
        z,rem = divmod(D,den)
        assert not rem
        w = grouped.setdefault((j,k),[0]*len(wt))
        for a,b in enumerate(wt):
            w[a] += z*b
    const = grouped.pop((0,0))
    terms = [(j,k,w) for (j,k),w in grouped.items()]

    def prefix(V):
        t = [1]
        for i in range(d):
            t.append(t[-1]*(V-p[i]))
        return t

    def evaluate(U,kind,V):
        P = prefix(U)
        if kind == 's':
            A = prefix(V)
            N = [a-b for a,b in zip(P,A)]
        else:
            assert U % (q*q) == 0
            A,B = prefix(U//q),prefix(U//(q*q))
            N = [a-V*b+(V-1)*c for a,b,c in zip(P,A,B)]
        tails = [[1]*(d+1) for _ in range(d+1)]
        for j in range(1,d):
            t = tails[j]
            for k in range(j+1,d+1):
                t[k] = t[k-1]*(U-p[k-1])
        g = const.copy()
        for j,k,w in terms:
            z = N[j]*tails[j][k]
            for i,b in enumerate(w):
                g[i] += b*z
        return g
    return D,evaluate

def disc3(g):
    a,b,c,d = g
    return (b*c)**2-4*a*c**3-4*d*b**3-27*(a*d)**2+18*a*b*c*d

def disc2(g):
    a,b,c = g
    return b*b-4*a*c

def mixed(g,h):
    return 2*g[1]*h[1]-4*(g[0]*h[2]+g[2]*h[0])

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

def simplex(fun,deg):
    # Return coefficients in binom(u,i)*binom(v,j), i+j <= deg.
    rows = [differences([fun(u,v) for u in range(deg-v+1)])
            for v in range(deg+1)]
    return [c for i in range(deg+1)
            for c in differences([row[i] for row in rows[:deg-i+1]])]

def single_row(q):
    D,E = evaluator(7,q)
    base = q**6
    row = []
    for s in range(6):
        row += differences([disc3(E(q*base+u,'s',q**s)) for u in range(25)])
    row += simplex(lambda u,v:disc3(E(q*(base+v)+u,'s',base+v)),24)
    if q==2:
        assert row[6*25] == D**4*1423748604360343063386558209
    return row

def pencil_row(q):
    D,E = evaluator(6,q)
    rows = [[],[],[]]
    for u in range(11):
        U = q**6+q*q*u
        a,b = E(U,'p',1),E(U,'p',q-1)
        for row,x in zip(rows,(disc2(a),mixed(a,b),disc2(b))):
            row.append(x)
    if q==2:
        assert rows[0][0] == D**2*3542122404
    return sum((differences(row) for row in rows),[])

def certify(label,fun,deg_q):
    tic = monotonic()
    rows = [fun(q) for q in range(2,deg_q+4)]
    print(label, "grid",len(rows),"by",len(rows[0]),flush=True)
    total = zero = neg = 0
    first = None
    for i,col in enumerate(zip(*rows)):
        c = differences(list(col))
        assert c.pop() == 0,(label,"degree bound failed",i)
        total += len(c)
        zero += c.count(0)
        neg += sum(x<0 for x in c)
        if first is None and min(c)<0:
            j = next(j for j,x in enumerate(c) if x<0)
            first = (i,j,c[j])
    print(label,"Newton coefficients (total,zero,negative)",(total,zero,neg),
          "negative witness (column,q-order,coefficient)",first,
          "seconds",round(monotonic()-tic,1),flush=True)

# The polynomial degree in q of a scaled flag ending at k is at most
# d^2 + r*k - binom(k,2) - k. In the pencil endpoint q-1, its extra
# factor q multiplies a term using U/q or U/q^2 in at least one factor.
# Taking the quadratic/cubic discriminant multiplies this bound by 2/4.
certify("rank 6 pencil, all dimensions: endpoints and doubled mixed term",
        pencil_row,2*(25+6*5-10-5))
certify("rank 7 single, all dimensions: s=0..5 and joint s>=6",
        single_row,4*(36+7*6-15-6))
```
