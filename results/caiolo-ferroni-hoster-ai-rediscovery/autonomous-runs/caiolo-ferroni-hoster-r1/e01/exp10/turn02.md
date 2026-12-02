```python
from functools import cache
from math import comb, gcd

# Certify whole parameter ranges, rather than just larger samples:
# expand gamma in binom(n-4,i)*binom(q-2,j) by exact forward differences.
# Search for rational separators at which ALL basis coefficients have the
# required weak sign, with the (0,0) coefficient strictly of that sign.

def mul(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i,u in enumerate(p):
        for j,v in enumerate(q):
            out[i+j] += u*v
    return tuple(out)

@cache
def tp(kind, s, k, e):
    if e > 1:
        return mul(tp(kind,s,k,e//2), tp(kind,s,k,e-e//2))
    if kind == "U":
        P,L,v = s,comb(s,2),s-1
    else:
        P,L,v = s*s+s+1,s*s+s+1,s+1
    F = P*v
    # (0,3) entries of N, N^2, N^3, N=Z(-1)^(-1) Z(-x)-I.
    N1 = (1-P+F-L, L-F, P, -1)
    N2 = mul((1,-1), (2*F-P-L,-2*F,P+L))
    N3 = (F,-3*F,3*F,-F)
    return tuple(k*u+comb(k,2)*v+comb(k,3)*w for u,v,w in zip(N1,N2,N3))

def gamma(a,b,n,q):
    r = 3*(a+b)-1
    d = r//2
    h = [0]*(d+1)
    for k in range(1,d+2):
        u,v = tp("U",n,k,a),tp("P",q,k,b)
        for i in range(min(len(u),d+2-k)):
            for j in range(min(len(v),d+2-k-i)):
                h[k-1+i+j] += u[i]*v[j]
    g = []
    for i in range(d+1):
        g.append(h[i]-(h[i-1] if i else 0)
                 -sum(c*comb(r-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def diffs(rows):
    out = []
    while rows:
        out.append(rows[0])
        rows = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(rows,rows[1:])]
    return out

def basis(a,b):
    # The single-block T's have degrees <=2 in n and <=3 in q.
    cols = [diffs([gamma(a,b,4+i,2+j) for j in range(3*b+1)])
            for i in range(2*a+1)]
    return [p for col in zip(*cols) for p in diffs(list(col))]

def cert(a,b):
    C = basis(a,b)
    d = len(C[0])-1
    assert C[0][0] > 0 and C[0][-1] > 0
    assert all(p[0]>=0 and p[-1]>=0 for p in C)
    nodes = []
    for e in range(-6*(a+b)-4,18):
        for l in range(16,32):
            u,v = l << max(e,0), 16 << max(-e,0)
            z = gcd(u,v)
            u,v = u//z,v//z
            w = [(-u)**i*v**(d-i) for i in range(d+1)]
            sign = (-1)**(1+len(nodes))
            if sign*sum(c*t for c,t in zip(C[0],w)) <= 0:
                continue
            if all(sign*sum(c*t for c,t in zip(p,w)) >= 0 for p in C[1:]):
                nodes.append((-u,v))
                if len(nodes) == d-1:
                    return True,nodes
    return False,nodes

assert gamma(1,2,4,2) == (192,35936,522971,1099811,193878)
for m in range(2,12):
    passed,missed = [],[]
    for a in sorted(range(1,m), key=lambda a:-abs(2*a-m)):
        b = m-a
        ok,nodes = cert(a,b)
        if ok:
            passed.append(a)
        else:
            missed.append((a,len(nodes)))
        if (a,b) in ((1,1),(1,2),(2,1),(1,7),(7,1)):
            print("a,b",a,b,"all n,q certificate?",ok,
                  "separators (numerator,denominator)",nodes,flush=True)
    print("rank",3*m,"all n>=4 and prime-power q>=2 certified for a =",sorted(passed),
          "inconclusive (a, #separators) =",missed,flush=True)
```
