```python
from itertools import product
from math import isqrt, comb
from functools import lru_cache

S = 10**12
# Parameter order: (k1,k2,a1,a2,r1,r2). All interval endpoints are integers / S.
def quotient(p):
    k, h, a, b, r, t = p
    # In this order every pair of consecutive cells is joined completely.
    cells = [(k-r, True), (r, True), (a, False),
             (b, False), (t, True), (h-t, True)]
    cells = [(s,c) for s,c in cells if s]
    sizes = [s for s,c in cells]
    diag = [s-1 if c else 0 for s,c in cells]
    links = [x*y for x,y in zip(sizes,sizes[1:])]
    deg = [d + (sizes[i-1] if i else 0)
             + (sizes[i+1] if i+1 < len(sizes) else 0)
           for i,d in enumerate(diag)]
    edges = [(comb(s,2), D*D) for (s,c),D in zip(cells,deg) if c and s>1]
    edges += [(m,x*y) for m,x,y in zip(links,deg,deg[1:])]
    assert sum(m for m,D in edges) == comb(k,2)+comb(h,2)+a*r+b*t+a*b
    return diag, links, deg, edges

def minors(x, diag, links):
    # S^j det((x/S)I-Q_j) for the leading principal subquotients.
    v = [1, x-S*diag[0]]
    for d,w in zip(diag[1:],links):
        v.append((x-S*d)*v[-1] - S*S*w*v[-2])
    return v

def variations(v):
    signs = [z>0 for z in v if z]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

@lru_cache(None)
def evaluate(p):
    diag, links, deg, edges = quotient(p)
    rl = ru = 0
    for m,D in edges:
        N = (m*S)**2
        f = isqrt(N//D)
        rl += f
        ru += f + (D*f*f != N)
    # This irreducible tridiagonal quotient is similar to a symmetric
    # Jacobi matrix. Sign variations count roots strictly above x/S.
    # The two clique indicators give lambda_2 >= min(k1,k2)-1 > 0;
    # all eigenvalues outside the quotient are -1 or 0.
    lo, hi = 0, (max(deg)+1)*S
    while hi-lo > 1:
        x = (lo+hi)//2
        if variations(minors(x,diag,links)) >= 2:
            lo = x
        else:
            hi = x
    return (rl-S-hi, ru-S-lo, p, rl, ru, lo, hi)

def control(k):
    return evaluate((k,k,1,1,k,k))

rows = []
for k,delta,a,b in product((16,64,256,1024),(-2,0,2),(1,2,4),(1,2,4)):
    h = k+delta
    for r,t in product((1,k//2,k-1,k),(1,h//2,h-1,h)):
        rows.append(evaluate((k,h,a,b,r,t)))

pos = sum(z[0]>0 for z in rows)
neg = sum(z[1]<0 for z in rows)
print("scale", S, "tested", len(rows), "positive", pos, "negative", neg,
      "unresolved", len(rows)-pos-neg)
print("Rows below: (gap_lower,gap_upper,parameters); endpoints divided by scale.")
for k in (16,64,256,1024):
    group = [z for z in rows if z[2][0]==k]
    noncontrol = [z for z in group if z[2]!=control(k)[2]]
    print("k1",k,"control",control(k)[:3],"best noncontrol",min(noncontrol)[:3])
    print("minima by k2-k1", [min(z for z in group if z[2][1]==k+d)[:3]
                                for d in (-2,0,2)])

comparisons = []
for z in rows:
    k,h,a,b,r,t = z[2]
    n = k+h+a+b
    if n%2==0:
        c = control(n//2-1)
        if z[2]!=c[2]:
            comparisons.append((z[0]-c[1], z[1]-c[0], z[2]))
print("even-order noncontrols vs identical-order symmetric dumbbell:",
      len(comparisons), "strictly worse", sum(d[0]>0 for d in comparisons),
      "strictly better", sum(d[1]<0 for d in comparisons),
      "smallest difference", min(comparisons))

best = min(rows)
print("overall minimum row (gap bounds,params,R bounds,lambda2 bounds)",best)
print("best quotient: diagonal, offdiag products, degrees, (edge counts,degree products)",
      quotient(best[2]))
if neg:
    z = min(z for z in rows if z[1]<0)
    diag,links,deg,edges = quotient(z[2])
    qnum = (z[4]-S + z[5])//2
    assert z[4]-S < qnum < z[5]
    v = minors(qnum,diag,links)
    print("HIT: parameters",z[2],"R enclosure",z[3:5],"q",qnum,"/",S,
          "Sturm signs",[(x>0)-(x<0) for x in v],"count above",variations(v))
```
