```python
from math import comb, factorial
from time import monotonic
from collections import Counter
from itertools import product

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def star_data(d,a,b,g):
    # For each retained core-count triple there is one tail rank.
    rows = []
    coef = [-C(sum(g),d-q) for q in range(d+1)]
    for x in range(min(g[0],d+2)+1):
        for v in range(min(g[1],d+2-x)+1):
            for y in range(min(g[2],d+2-x-v)+1):
                X,Y = x+v,y+v
                h = (2 if X>=a else 1 if X<=a-2 and Y>=b
                     else 0 if X<=a-3 and Y<=b-2 else -1)
                q = d+h-x-v-y
                if h<0 or q<0:
                    continue
                assert q<=d
                w = C(g[0],x)*C(g[1],v)*C(g[2],y)
                rows.append(((x,v,y),q,w))
                coef[q] += w
    return rows,coef

def first_positive(coef,lo):
    # f(m)=sum_q coef[q]*C(m,q). Its t-th forward difference at m
    # is sum_q coef[q]*C(m,q-t). Nonpositive differences of every
    # order certify f(m+u)<=0 for every integer u>=0.
    z = [sum(v*C(lo,q-t) for q,v in enumerate(coef))
         for t in range(len(coef))]
    for m in range(lo,lo+80):
        if z[0]>0:
            return m
        if max(z)<=0:
            return None
        for t in range(len(z)-1):
            z[t] += z[t+1]
    # Isolate all real roots exactly if the forward-difference test
    # did not resolve the infinite tail. A first positive integer is
    # either the starting integer or the first integer after a root.
    from sympy import Poly, Rational, symbols
    x = symbols("x")
    D = len(coef)-1
    pol,fall = Poly(0,x),Poly(1,x)
    for q,v in enumerate(coef):
        pol += fall*(v*(factorial(D)//factorial(q)))
        fall *= Poly(x-q,x)
    start = lo+80
    candidates = {start}
    for (l,r),mult in pol.intervals(eps=Rational(1,4)):
        candidates.update((int(l//1)+1,int(r//1)+1))
    return next((m for m in sorted(candidates) if m>=start and pol.eval(m)>0),None)

def witness(rows,g,m,s,a):
    # Bits index retained core-count triples, not individual members.
    # A prescribed trace can be realized precisely when a compatible
    # triple has a rank in [j,j+m-k].
    ranks = [0]*(1+max(q for B,q,w in rows))
    eq = [[0]*(z+1) for z in g]
    for i,(B,q,w) in enumerate(rows):
        if q<=m:
            ranks[q] |= 1<<i
            for z in range(3):
                eq[z][B[z]] |= 1<<i
    windows = {}
    for k in range(min(m,s)+1):
        cuts = sorted({sum(ranks[j:min(len(ranks),j+m-k+1)])
                       for j in range(k+1)},key=int.bit_count)
        keep = []
        for u in cuts:
            if not any(w&u==w for w in keep):
                keep.append(u)
        windows[k] = keep
    boxes = []
    for z,cap in enumerate(g):
        boxes.append([sorted((sum(eq[z][p:p+cap-i+1]) for p in range(i+1)),
                             key=int.bit_count) for i in range(min(cap,s)+1)])
    tests = []
    for x,v,y in product(*(range(min(cap,s)+1) for cap in g)):
        k = s-x-v-y
        if 0<=k<=m and windows[k][0]:
            tests.append((x,v,y,k))
    tests.sort(key=lambda t:(abs(t[0]+t[1]-(a-1)),t[2],-t[3]))
    for x,v,y,k in tests:
        cuts = windows[k]
        if all((e&f&h)&w for e in boxes[0][x] for f in boxes[1][v]
               for h in boxes[2][y] for w in cuts):
            return (x,v,y,k)
    return None

# Independent, literal 64-trace check of the strongest seed witness.
X,Y = 15,112
S = 7 | 16 | (3<<7)  # {1,2,3,5,8,9}
F = [A for A in range(1<<16) if
     (A.bit_count()==6 and (A&X).bit_count()>=3) or
     (A.bit_count()==5 and (A&X).bit_count()<=1 and (A&Y).bit_count()>=2) or
     (A.bit_count()==4 and not A&(X|Y))]
counts = Counter(A&S for A in F)
print("seed |F|, distinct traces on {1,2,3,5,8,9}, histogram "
      "{number of extensions:number of traces}:",len(F),len(counts),
      dict(sorted(Counter(counts.values()).items())),flush=True)
assert len(counts)==64 and max(A.bit_count() for A in F)==6

# Exhaust *all* star parameters, including arbitrary tail size, for
# each finished d. If a>=d+3 then X is irrelevant on the three layers;
# if b>=d+2 then Y is irrelevant. Replacing such a block by the empty
# block is valid even when it originally overlapped the other block.
# a=1 produces only the empty family; |Y|>=0 requires b>=1.
#
# For fixed retained triples the families embed as m increases (leave
# new tail points unused). Thus it suffices to find a shattered
# (d+1)-set at the FIRST tail size whose mass beats the bound.
end = monotonic()+250
for d in range(4,17):
    shapes = pos = untested = 0
    hit = []
    largest_first = None
    for a in range(2,d+4):
        for b in range(1,d+3):
            nx = 2*a-2 if a<d+3 else 0
            ny = 2*b-1 if b<d+2 else 0
            for o in range(min(nx,ny)+1):
                if monotonic()>end:
                    untested += 1
                    continue
                g = (nx-o,o,ny-o)
                rows,coef = star_data(d,a,b,g)
                shapes += 1
                lo = max(0,2*d+2-sum(g))  # smaller n settled by Sperner
                m = first_positive(coef,lo)
                if m is None:
                    continue
                pos += 1
                n = m+sum(g)
                M = sum(w*C(m,q) for B,q,w in rows)
                assert M-comb(n,d)==sum(v*C(m,q) for q,v in enumerate(coef))>0
                W = witness(rows,g,m,d+1,a)
                if W is None:
                    D = next(s for s in range(d,-1,-1)
                             if witness(rows,g,m,s,a) is not None)
                    ans = (n,d,a,b,o,g,m,M,comb(n,d),D)
                    print("COUNTEREXAMPLE (n,d,a,b,o,g,m,M,bound,VC)",ans,flush=True)
                    hit.append(ans)
                elif largest_first is None or n>largest_first[0]:
                    largest_first = (n,a,b,o,M-comb(n,d),W)
    print("d",d,"canonical shapes",shapes,"oversize somewhere",pos,
          "never oversize",shapes-pos,"counterexamples",len(hit),
          "largest first oversize (n,a,b,o,gain,witness)",largest_first,
          "ALL a,b,overlaps,n>=2d" if not untested else f"PARTIAL: {untested} untested",
          flush=True)
    if hit or untested:
        break
```
