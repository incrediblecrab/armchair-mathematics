```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from fractions import Fraction
from math import comb

T = ((0,2),(2,4),(0,4),(4,6),(6,8),(4,8),(0,8),(8,10))
A, B = (2,8), (4,7)
E = tuple(256**i for i in range(8))
D = E[0] - E[1] + E[5] - E[6]
H = E[3] - E[5]
da, ha = (1,-1,0,0,0,1,-1,0), (0,0,0,1,0,-1,0,0)
baseA, baseB = E[6] + E[1] - E[2], E[5] - E[4]

def cross(a,b):
    i,j = a
    k,l = b
    return i < k < j < l or k < i < l < j

def mul(f,g):
    out = defaultdict(int)
    for x,c in f.items():
        for y,b in g.items():
            out[x+y] += c*b
    return dict(out)

def plus(f,g):
    out = Counter(f)
    out.update(g)
    return dict(out)

def arc(i,j):
    return P(*sorted((i,j)))

@cache
def P(i,j):
    if j == i+1 or (i,j) == (0,10):
        return {0:1}
    if (i,j) in T:
        return {E[T.index((i,j))]:1}
    k,l = next(t for t in T if cross((i,j),t))
    f = plus(mul(arc(i,k),arc(j,l)), mul(arc(i,l),arc(j,k)))
    shift = E[T.index((k,l))]
    return {x-shift:c for x,c in f.items()}

assert P(*A) == {baseA:1,baseA+D:1}
assert P(*B) == {baseB:1,baseB+H:1}
for i,j,k,l in combinations(range(11),4):
    assert mul(P(i,k),P(j,l)) == plus(mul(P(i,j),P(k,l)),mul(P(i,l),P(j,k)))

diags = [z for z in combinations(range(11),2) if z[1]-z[0] not in (1,10)
         and not cross(z,A) and not cross(z,B)]
full = [N for n in range(5) for N in combinations(diags,n)
        if all(not cross(x,y) for x,y in combinations(N,2))]
# Seed factors translate the table. Anchor factors translate it and multiply
# every H_q by the same (1+t) or (1+v); finitely they just increment r or s.
reduced = sorted({tuple(z for z in N if z not in T and z not in (A,B))
                  for N in full}, key=lambda N:(len(N),N))
print("N by degree 0..4, full and reduced:",
      [sum(len(N)==i for N in full) for i in range(5)],
      [sum(len(N)==i for N in reduced) for i in range(5)], flush=True)

@cache
def poly(N):
    return mul(poly(N[:-1]),P(*N[-1])) if N else {0:1}

@cache
def unpack(x):
    a = []
    for _ in E:
        x,b = divmod(x+128,256)
        a.append(b-128)
    assert x == 0
    return tuple(a)

@cache
def project(x,j):
    a = unpack(x)
    u = a[0] if j != 0 else -a[1]
    w = a[3] if j != 3 else u-a[5]
    q = a[j]-u*da[j]-w*ha[j]
    return x-q*E[j]-u*D-w*H,q,u,w

def tables(N,j):
    out = defaultdict(lambda:defaultdict(dict))
    for x,c in poly(N).items():
        beta,q,u,w = project(x,j)
        out[beta][q][u,w] = c
    return out

@cache
def choose(n,i):
    return comb(n,i) if 0 <= i <= n else 0

def finite(rows,r,s,m,k):
    return {q:sum(c*choose(r,m-u)*choose(s,k-w) for (u,w),c in row.items())
            for q,row in rows.items()}

def certificate(reason,N,j,beta,rows,r,s,m,k):
    vals = finite(rows,r,s,m,k)
    shift = r*baseA+s*baseB+m*D+k*H
    first,last = min(rows),max(rows)
    row = [vals.get(q,0) for q in range(first,last+1)]
    # Independently extract from the original Laurent N, without the coset table.
    for q,a in zip(range(first,last+1),row):
        target = beta+q*E[j]+shift
        check = 0
        for x,c in poly(N).items():
            diff = target-x-r*baseA-s*baseB
            z = unpack(diff)
            if diff == z[0]*D+z[3]*H:
                check += c*choose(r,z[0])*choose(s,z[3])
        assert a == check
    mode = row.index(max(row))
    unimodal = (all(a<=b for a,b in zip(row[:mode],row[1:mode+1])) and
                all(a>=b for a,b in zip(row[mode:],row[mode+1:])))
    bad = [i for i in range(1,len(row)-1) if row[i]**2 < row[i-1]*row[i+1]]
    print(reason, "N",N,"r,s",r,s,"vary",T[j],
          "first exponent vector",unpack(beta+first*E[j]+shift),
          "consecutive coefficients",row,"unimodal",unimodal,
          "bad LC centers (actual exponents)",
          [unpack(beta+(first+i)*E[j]+shift)[j] for i in bad], flush=True)
    return bool(bad) or not unimodal

def pairtable(f,g):
    out = defaultdict(Counter)
    for (u,w),a in f.items():
        for (z,y),b in g.items():
            out[u+z,w+y][abs(u-z),abs(w-y)] += a*b
    return out

grid = tuple(map(Fraction,("1/16","1/4","1","4","16")))
overall = None
for j in (5,0,1,2,3,4,6,7):
    ncos = centers = boxpairs = negcoef = badprefix = prefixes = 0
    best = firstbad = None
    for N in reduced:
        for beta,rows in tables(N,j).items():
            ncos += 1
            qs = sorted(rows)
            if qs[-1]-qs[0] < 2:
                continue
            # Every possible finite binomial support window is a rectangle.
            # Test the smallest rectangle containing any two separated terms.
            for lo,hi in combinations(qs,2):
                if hi-lo < 2:
                    continue
                for (u,w),(z,y) in product(rows[lo],rows[hi]):
                    ul,ur = sorted((u,z))
                    wl,wr = sorted((w,y))
                    boxpairs += 1
                    if any(not any(ul<=a<=ur and wl<=b<=wr
                                   for a,b in rows.get(q,{}))
                           for q in range(lo+1,hi)):
                        assert certificate("FINITE GAP",N,j,beta,rows,
                                           ur-ul,wr-wl,ur,wr)
                        raise SystemExit
            mids = [q for q in range(qs[0]+1,qs[-1])
                    if q-1 in rows and q+1 in rows]
            centers += len(mids)
            if not mids:
                continue
            us = {u for f in rows.values() for u,w in f}
            ws = {w for f in rows.values() for u,w in f}
            for t,v in product(grid,repeat=2):
                U = {u:t.numerator**(u-min(us))*t.denominator**(max(us)-u) for u in us}
                W = {w:v.numerator**(w-min(ws))*v.denominator**(max(ws)-w) for w in ws}
                a = {q:sum(c*U[u]*W[w] for (u,w),c in f.items()) for q,f in rows.items()}
                for q in mids:
                    left,right = a.get(q,0)**2,a[q-1]*a[q+1]
                    if best is None or left*best[0].denominator < right*best[0].numerator:
                        best = (Fraction(left,right),N,j,beta,q,t,v,
                                (a[q-1],a.get(q,0),a[q+1]))
                    if left < right:
                        scale = 1
                        while True:
                            m,k = scale*t.numerator,scale*v.numerator
                            r,s = m+scale*t.denominator,k+scale*v.denominator
                            b = finite(rows,r,s,m,k)
                            if b.get(q,0)**2 < b[q-1]*b[q+1]:
                                assert certificate("FINITE LC FAILURE",N,j,beta,rows,r,s,m,k)
                                raise SystemExit
                            scale *= 2
            for q in mids:
                R = pairtable(rows.get(q,{}),rows.get(q,{}))
                L = pairtable(rows[q-1],rows[q+1])
                for total,minus in L.items():
                    pos = R.get(total,{})
                    negcoef += sum(pos.values()) < sum(minus.values())
                    # At fixed pair totals, each product of two binomial weights
                    # decreases with separation. Nonnegative rectangular prefix
                    # differences suffice for *all* r,s,m,k by summation by parts.
                    for a,b in product({x for x,y in minus},{y for x,y in minus}):
                        p = sum(c for (x,y),c in pos.items() if x<=a and y<=b)
                        n = sum(c for (x,y),c in minus.items() if x<=a and y<=b)
                        if not n:
                            continue
                        prefixes += 1
                        if p < n:
                            badprefix += 1
                            if firstbad is None:
                                firstbad = (N,unpack(beta),q,total,(a,b),p,n)
    print("direction",T[j],"cosets,centers,boxpairs,negative tilt coefficients,"
          "prefixes,negative prefixes:",(ncos,centers,boxpairs,negcoef,prefixes,badprefix),
          "min grid ratio",None if best is None else str(best[0]),
          "first inconclusive prefix",firstbad,flush=True)
    if best and (overall is None or best[0]<overall[0]):
        overall = best

if overall:
    ratio,N,j,beta,q,t,v,triple = overall
    print("grid minimizer",str(ratio),"N",N,"direction",T[j],"beta",unpack(beta),
          "q,t,v",q,str(t),str(v),"common-scaled tilted triple",triple)
    rows = tables(N,j)[beta]
    scale = 1+max(abs(i) for f in rows.values() for uv in f for i in uv)
    certificate("Finite row at that tilt (not a limit certificate)",N,j,beta,rows,
                scale*(t.numerator+t.denominator),scale*(v.numerator+v.denominator),
                scale*t.numerator,scale*v.numerator)
```
