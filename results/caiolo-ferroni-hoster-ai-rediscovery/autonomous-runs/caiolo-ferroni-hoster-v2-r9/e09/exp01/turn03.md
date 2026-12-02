```python
from functools import cache
from fractions import Fraction as Q
from math import comb, gcd

# All unmarked blocks have size 2, hence each is two Boolean atoms.
# A marked block is evaluated at sizes 2 and 3 to extract its linear term.
@cache
def flattypes(q, l, cap):
    out = []
    for f in range(min(l, cap//2)+1):
        for u in range(min(l-f, cap-2*f)+1):
            w = comb(l,f)*comb(l-f,u)*3**u
            for j in range(min(q, cap-2*f-u)+1):
                out.append((j+u, f, w*comb(q,j)))
    return tuple(out)

@cache
def JW(q,l,k):
    p = J(q,l)
    return tuple((-1)**k*sum(p[max(0,i-k):i+1]) for i in range(len(p)+k))

@cache
def J(q,l):
    n = q+2*l
    if n == 0:
        return (1,)
    out = [0]*(n+1)
    for a,f,w in flattypes(q,l,n-1):
        for i,v in enumerate(JW(a,f,n-a-2*f)):
            out[i] -= w*v
    return tuple(out)

@cache
def G(r,b,k):
    assert 0 <= k <= b and 2*b >= r
    h = [0]*r
    for a,f,w in flattypes(2*(b-k),k,r-1):
        for i,v in enumerate(JW(a,f,r-1-a-2*f)):
            h[i] += w*v
    g = []
    for i in range((r-1)//2+1):
        c = h[i]
        g.append(c)
        for j in range(r-2*i):
            h[i+j] -= c*comb(r-1-2*i,j)
    assert not any(h)
    return tuple(g)

@cache
def coeff(r,b,s):
    # Coefficient of prod_{i in S}(m_i-2) in the baseline, |S|=s.
    return tuple(sum((-1)**(s-j)*comb(s,j)*a for j,a in enumerate(col))
                 for col in zip(*(G(r,b,j) for j in range(s+1))))

def primitive(p):
    z = gcd(*p)
    return tuple(v//z for v in p) if z else p

def rows(r):
    d = r//2
    result = {}
    total = zero = 0
    for s in range(r):
        b0 = max(d+1,s)
        K = r-1-s
        for endpoint in range(2 if s <= d else 1):
            vals = []
            for e in range(K+3):
                b = b0+e
                v = coeff(r,b,s)
                if endpoint:
                    c = coeff(r,d,s)
                    v = tuple(a-comb(b-s,d-s)*h for a,h in zip(v,c))
                vals.append(v)
            for k in range(K+1):
                p = primitive(vals[0])
                total += 1
                if any(p):
                    result.setdefault(p,(s,endpoint,k))
                else:
                    zero += 1
                vals = [tuple(y-x for x,y in zip(A,B)) for A,B in zip(vals,vals[1:])]
            assert all(not any(v) for v in vals)
    return result,total,zero

def ev(g,z):
    p,q = z.numerator,z.denominator
    a,qn = g[-1],1
    for c in reversed(g[:-1]):
        qn *= q
        a = -p*a+c*qn
    return a

grid = sorted({Q(j,16)*Q(2)**e for e in range(-40,11) for j in range(16,32)})
for r in (6,8,10):
    polys,total,zero = rows(r)
    h = (r-1)//2
    print("rank",r,"Newton endpoint rows",total,"zero",zero,
          "distinct nonzero primitive rows",len(polys))
    print("minimum constant and leading coefficients",
          min(p[0] for p in polys),min(p[-1] for p in polys))
    runs = []
    prev = None
    for z in grid:
        v = [ev(p,z) for p in polys]
        sg = 1 if min(v)>0 else (-1 if max(v)<0 else 0)
        if sg and sg != prev:
            runs.append([sg,z,z,z])
        elif sg:
            runs[-1][2] = z
            key = lambda a: (a.numerator+a.denominator,a.denominator)
            if key(z)<key(runs[-1][3]):
                runs[-1][3] = z
        prev = sg
    print("common sign runs at t=-z (sign,first,last,simplest):",runs)
    nodes = [Q(0)]
    for j in range(1,h):
        choices = [z for sg,a,b,z in runs if sg==(-1)**j and a>nodes[-1]]
        if not choices:
            break
        nodes.append(choices[0])
    if len(nodes)==h:
        margins = [min((-1)**i*ev(p,z) for p in polys) for i,z in enumerate(nodes)]
        lead = min(p[-1] for p in polys)
        print("all-block-sizes/all-b certificate: z nodes",nodes,
              "integer signed margins",margins,"at infinity",lead,
              "PASS",min(margins+[lead])>0)
    else:
        print("No universal strict separator certificate on grid.")
```

