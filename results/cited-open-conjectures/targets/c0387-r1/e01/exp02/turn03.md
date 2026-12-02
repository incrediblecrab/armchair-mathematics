```python
from collections import Counter
from math import comb, prod
from operator import mul
from random import Random

D = 144
B = [[comb(n, j) for j in range(n + 1)] for n in range(D + 2)]
powers = {}

def side_terms(side, R):
    return [(a, n, (a-side[0])//R) for a, n in Counter(side).items() if a > 1]

def fiber(terms, k, N):
    out = None
    for a, n, delta in terms:
        lo = k*delta
        hi = lo + N
        col = powers.setdefault((a, n), [])
        if hi > len(col):
            col.extend(comb(a-1+u, a-1)**n for u in range(len(col), hi))
        part = col[lo:hi]
        out = part if out is None else list(map(mul, out, part))
    return [1]*N if out is None else out

def gamma_half(d, s, L):
    g = []
    signs = [(-1)**j * v for j, v in enumerate(B[d+1])]
    for i in range(s//2 + 1):
        h = sum(map(mul, signs, L[i::-1]))
        g.append(h - sum(v*B[s-2*j][i-j] for j, v in enumerate(g)))
    return tuple(g)

def evaluate(R, f, b):
    d = 1 + sum(a-1 for a in f+b)
    s = d+1-R
    W = (f[0]+b[0])//R
    F, T = side_terms(f,R), side_terms(b,R)
    L = []
    for k in range(s//2+1):
        N = k*W+1
        L.append(sum(map(mul, fiber(F,k,N), reversed(fiber(T,k,N)))))
    return d, s, gamma_half(d,s,L)

def certificate(R, f, b):
    M = -f[0]
    arcs = [(a,e,(a+e*M)//R,n) for e,S in ((1,f),(-1,b))
            for a,n in Counter(S).items()]
    assert all(R*C == a+e*M for a,e,C,n in arcs)
    d = 1 + sum((a-1)*n for a,e,C,n in arcs)
    s = d+1-R
    L = [sum(prod(comb(k*C-e*z+a-1,a-1)**n for a,e,C,n in arcs)
             for z in range(-k*((b[0]-M)//R),1)) for k in range(d+1)]
    h = [sum((-1)**j*comb(d+1,j)*L[i-j] for j in range(i+1))
         for i in range(d+1)]
    g = gamma_half(d,s,L)
    assert h == [sum(x*comb(s-2*j,i-j) for j,x in enumerate(g)
                     if 0 <= i-j <= s-2*j) for i in range(d+1)]
    return dict(R=R,M=M,forward=f,back=b,d=d,s=s,L=L,h=h[:s+1],gamma=g)

def scan(label, cases):
    stat = Counter()
    dimensions = []
    discrepancy = None
    for R,f,b in sorted(cases):
        d,s,g = evaluate(R,f,b)
        if min(g)<0:
            print("NEGATIVE",next(i for i,v in enumerate(g) if v<0),
                  certificate(R,f,b),flush=True)
            raise SystemExit
        dimensions.append(d)
        mixed = (f[0]!=f[-1] or b[0]!=b[-1])
        W = (f[0]+b[0])//R
        forced = (not mixed and W==1 and
                  (len(f)-1)*(f[0]-1)%2==1 and (len(b)-1)*(b[0]-1)%2==1)
        zi = tuple(i for i,x in enumerate(g) if x==0)
        if zi != ((s//2,) if forced else ()):
            stat["other_zero_patterns"] += 1
            if discrepancy is None:
                discrepancy = (R,f,b,g)
        stat["tested"] += 1
        stat["mixed"] += mixed
        stat["coefficients_i>0"] += len(g)-1
        stat["has_zero"] += bool(zi)
        stat["mixed_has_zero"] += bool(zi) and mixed
        stat["max_path_count_imbalance"] = max(stat["max_path_count_imbalance"],
                                               abs(len(f)-len(b)))
    print(label, "dimension_range", (min(dimensions),max(dimensions)),
          "stats",dict(stat),"first_other_pattern",discrepancy,flush=True)
    powers.clear()

# Move off the observed top-zero locus while preserving index, width,
# and even degree: lengthen selected paths by one or two entire indices.
near = set()
edits = [((),()), ((1,),()), ((),(1,)), ((2,),()), ((),(2,)),
         ((1,),(1,)), ((1,1),()), ((),(1,1)), ((1,2),(1,)), ((1,),(1,2))]
for a in (2,4,6,8,10,12):
    for b in range(a,13,2):
        R = a+b
        for p in (2,4,8,16,32,64):
            for q in (2,4,8,16,32,64):
                for I,J in edits:
                    if len(I)>=p or len(J)>=q:
                        continue
                    d = 1+(a-1)*p+(b-1)*q+R*(sum(I)+sum(J))
                    if not 20<d<=D:
                        continue
                    F = (a,)*(p-len(I)) + tuple(a+i*R for i in I)
                    T = (b,)*(q-len(J)) + tuple(b+j*R for j in J)
                    near.add((R,*sorted((F,T))))
scan("uniform top-zero controls and their length perturbations",near)

# Stress the reflexive slice beyond the exhaustive d<=20 search, including
# wide height intervals, direct arcs, and highly unequal side multiplicities.
rng = Random(832641)
for low,high in ((2,2),(3,6),(7,12),(13,24),(25,48),(49,64)):
    cases = set()
    while len(cases)<240:
        W = rng.randint(low,high)
        a = rng.randrange(1,W)
        b = W-a
        sides = [[a],[b]]
        remaining = rng.randint(max(24,W-1),D) - (W-1)
        bias = rng.choice((1,2,5,9))
        while remaining:
            avail = [i for i in range(2) if max(1,sides[i][0]-1)<=remaining]
            if not avail:
                break
            i = rng.choices(avail,weights=[bias if j==0 else 1 for j in avail])[0]
            m = sides[i][0]
            options = [m+x for x in (0,0,1,2,4,8,16)
                       if 1 <= m+x-1 <= remaining]
            ell = rng.choice(options)
            copies = min(remaining//(ell-1),rng.choice((1,1,2,4,8,16,32)))
            sides[i].extend([ell]*copies)
            remaining -= copies*(ell-1)
        F,T = sorted(tuple(sorted(side)) for side in sides)
        if 1+sum(a-1 for a in F+T)>20:
            cases.add((1,F,T))
    scan(("R=1",low,high),cases)

# Full independently counted h* certificates on either side of one perturbation.
for f in ((2,2),(2,6)):
    c = certificate(4,f,(2,)*6)
    assert evaluate(4,f,(2,)*6)[2] == c["gamma"]
    print("perturbation certificate",c)
```
