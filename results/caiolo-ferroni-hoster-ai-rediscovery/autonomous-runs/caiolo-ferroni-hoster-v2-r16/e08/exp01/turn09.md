```python
from math import comb, factorial, gcd
from functools import reduce
from fractions import Fraction
from sympy import Poly, Rational, symbols, ZZ

# Test a rank-uniform candidate interlacer: W_{r-2}(t), enumerating all
# permutations of r-2 by stable ascents, with no endpoint restriction.
# K_{r-1,2,1} is exactly W_{r-2}: its last two entries must be 2,1.
R = 28
width = (factorial(R) * 2**R).bit_length() + 2
mask = (1 << width) - 1
t = symbols("t")

def decode(a):
    g = []
    while a:
        g.append(a & mask)
        a >>= width
    return tuple(g)

def prefix(v):
    a = [0]
    for x in v:
        a.append(a[-1] + x)
    return a

def parts(pair):
    D, A = pair
    return prefix(D), prefix([a+b for a,b in zip(D,A)])

def primitive(g):
    g = list(g)
    while g and not g[-1]:
        g.pop()
    if not g:
        return ()
    k = reduce(gcd, g, 0)
    return tuple(a//k for a in g)

def rem(g, W):
    # Positive scaling preserves all signs at zeros of W.
    g = primitive(g)
    while len(g) >= len(W):
        h = [a*W[-1] for a in g]
        off = len(g)-len(W)
        for i,b in enumerate(W):
            h[i+off] -= g[-1]*b
        g = primitive(h)
    return g

def root_boxes(W):
    q = 1 << 112
    P = Poly.from_list([(-1)**i*a for i,a in reversed(list(enumerate(W)))], t, domain=ZZ)
    boxes = []
    for (a,b),m in P.intervals(eps=Rational(1,16*q)):
        assert m == 1 and a > 0
        lo = int(q*a.p//a.q)
        hi = int(-((-q*b.p)//b.q))
        assert lo > 0 and lo <= hi <= lo+2
        e = len(W)-2
        lower,upper = [],[]
        for j in range(e+1):
            u,v = lo**j*q**(e-j),hi**j*q**(e-j)
            lower.append(-v if j%2 else u)
            upper.append(-u if j%2 else v)
        boxes.append((lo,hi,q,lower,upper))
    assert len(boxes)==len(W)-1
    return boxes

def algebraic_sign(g,box):
    if not g:
        return 0
    lo,hi,q,L,U = box
    low = sum(x*(l if x>0 else u) for x,l,u in zip(g,L,U))
    if low>0:
        return 1
    high = sum(x*(u if x>0 else l) for x,l,u in zip(g,L,U))
    if high<0:
        return -1
    return 0 if low==high==0 else None

def eval_at(g,a,b):
    v = g[-1]
    bp = 1
    for z in reversed(g[:-1]):
        bp *= b
        v = -a*v + bp*z
    return v

def check(r,K,W):
    assert decode(K[r-1,2,1]) == W
    boxes = root_boxes(W)
    distinct = {decode(x) for x in K.values()}
    residues = {rem(g,W) for g in distinct}
    wrong = [0]*len(boxes)
    unresolved = [0]*len(boxes)
    first = None
    for g in residues:
        for i,box in enumerate(boxes):
            s = algebraic_sign(g,box)
            if s is None:
                unresolved[i] += 1
            elif s*(-1)**(i+1)<0:
                wrong[i] += 1
                if first is None:
                    first = (i+1,g)
    d = (r-1)//2
    full = rem(decode(K[r-1,r,r]),W)
    strict_full = all(algebraic_sign(full,z)==(-1)**(i+1)
                      for i,z in enumerate(boxes[:d-1]))
    print("r",r,"K distinct",len(distinct),"distinct normalized remainders",len(residues),
          "W separator wrong/undecided",list(zip(wrong,unresolved)),
          "strict full-threshold term",strict_full,flush=True)
    if first:
        i,g = first
        key = next(k for k,v in K.items() if rem(decode(v),W)==g)
        print("first incompatible threshold (not a matroid):",i,key,decode(K[key]),flush=True)
    if any(wrong[:d-1]) or any(unresolved[:d-1]) or not strict_full:
        # A miss exactly at the boundary need not mean loss of separation.
        # Test points slightly inside the band; evaluations are exact.
        found = []
        for i,(lo,hi,q,L,U) in enumerate(boxes[:d-1],1):
            for u,v in [(101,100),(21,20),(11,10),(6,5),(5,4),(3,2)]:
                z = Fraction(hi*u,q*v)
                # Round to about 12 significant binary digits for faster tests.
                scale = 1 << max(0,12+z.denominator.bit_length()-z.numerator.bit_length())
                a,b = Fraction(round(z*scale),scale).as_integer_ratio()
                if all((-1)**i*eval_at(g,a,b)>=0 for g in distinct) and (
                        (-1)**i*eval_at(decode(K[r-1,r,r]),a,b)>0):
                    found.append(Fraction(a,b))
                    break
            else:
                found.append(None)
        print("fallback rational separators",list(map(str,found)),
              "complete",all(x is not None for x in found) and found==sorted(found),flush=True)

# Reuse each marked-prefix table in the next rank. For a final value h,
# removing h changes a threshold k to k-[h<=k]. The preceding last value
# must be >=h in the reduced alphabet for the final comparison to descend.
un = ([1],[0])
marks = {}
W_by_size = {1:(1,)}
for n in range(2,R+1):
    pu,tu = parts(un)
    ud = [tu[-1]-tu[h-1] for h in range(1,n+1)]
    ua = [pu[h-1]<<width for h in range(1,n+1)]
    new,K = {},{}
    for c in range(2,n+1):
        wt = comb(n-1,c-1)
        if c<n:
            P = [parts(marks[c,k]) for k in range(n)]
        for k in range(n+1):
            ds,asc = [],[]
            cum = 0
            for h in range(1,n+1):
                inside = h<=k
                if c<n:
                    pp,tt = P[k-inside]
                    old_d,old_a = tt[-1]-tt[h-1],pp[h-1]<<width
                else:
                    old_d,old_a = 0,0
                cum += old_d
                if cum and n>=5:
                    K[c,k,h] = cum
                ds.append(old_d+(wt*ud[h-1] if inside else 0))
                asc.append(old_a+(wt*ua[h-1] if inside else 0))
            new[c,k] = ds,asc
    marks,un = new,(ud,ua)
    W_by_size[n] = decode(sum(ud)+sum(ua))
    if n>=5:
        check(n,K,W_by_size[n-2])
```
