```python
from collections import defaultdict
from fractions import Fraction
from functools import cache

# Exponent vectors use balanced base 64. Each factor has coordinates in
# [-1,1], so all products, differences, and lookup keys below fit without aliasing.
B = 64
def unpack(k, n):
    out = []
    for _ in range(n):
        x = (k + 32) % B - 32
        out.append(x)
        k = (k - x) // B
    assert k == 0
    return tuple(out)

def pack(v):
    return sum(x * B**j for j, x in enumerate(v))

z,a,b,c,h,i,j = (B**k for k in range(7))  # 05,02,24,04,57,79,59

# Ptolemy: p14=(b+c)/a, p15=(1+z*p14)/c, p07=(z*i+h)/j,
# p08=(p07+1)/i, p58=(h+j)/i. Lists retain individual summands.
p15 = [-c, z+b-a-c, z-a]
p07 = [z+i-j, h-j]
p08 = [z-j, h-i-j, -i]
p58 = [h-i, j-i]
A = [h-z] + [x+y-z for x in p15 for y in p07]
E = [x-z for x in p58] + [x+y-z for x in p15 for y in p08]

@cache
def F(r,s):
    if r == s == 0:
        return {0:1}
    prev, factor = (F(r-1,s), A) if r else (F(0,s-1), E)
    out = defaultdict(int)
    for v,n in prev.items():
        for w in factor:
            out[v+w] += n
    return dict(out)

def test(r,s):
    P = F(r,s)
    assert sum(P.values()) == 7**r * 11**s
    groups, full, diag = defaultdict(list), defaultdict(int), defaultdict(int)
    rotated = {}
    for v,n in P.items():
        t,*off = unpack(v,7)
        left,right = pack(off[:3]),pack(off[3:])
        rotated[pack((t,*off[3:],*off[:3]))] = n
        delta = left-right
        u,w = t+B*left,t+B*right
        diag[u+w] += n*n
        full[u+w] += n*n
        # Symmetry requires equal left-minus-right triples. Swapped distinct
        # pairs give precisely the same exponent, hence the factor of two.
        g = groups[delta]
        for old,m in g:
            full[u+old] += 2*n*m
        g.append((w,n))

    slices = defaultdict(dict)
    for k,n in full.items():
        q = (k+32)%B-32
        d = (k-q)//B
        assert (n-diag.get(k,0)) % 2 == 0
        slices[d][q] = n

    selected = set()
    strict = equal = failed = 0
    best = None
    for k,X in diag.items():
        if k+2 not in diag:
            continue
        even = (k+32)%B-32
        assert even%2 == 0 and -10 <= even <= 8
        d = (k-even)//B
        selected.add(d)
        x,y,v = full[k],full.get(k+1,0),full[k+2]
        ratio = Fraction(y*y,x*v)
        strict += ratio > 1
        equal += ratio == 1
        failed += ratio < 1
        rec = (ratio,r,s,unpack(d,3),even+1,(x,y,v),(X,diag[k+2]))
        if best is None or rec < best:
            best = rec

    gaps = badlc = badmode = interiors = 0
    firstbad = None
    for d,H in slices.items():
        lo,hi = min(H),max(H)
        seq = [H.get(q,0) for q in range(lo,hi+1)]
        m = seq.index(max(seq))
        nonuni = (any(seq[k]>seq[k+1] for k in range(m)) or
                  any(seq[k]<seq[k+1] for k in range(m,len(seq)-1)))
        gaps += 0 in seq
        badmode += nonuni
        for k in range(1,len(seq)-1):
            interiors += 1
            if seq[k]**2 < seq[k-1]*seq[k+1]:
                badlc += 1
                if firstbad is None:
                    firstbad = (unpack(d,3),lo+k,seq[k-1:k+2])
        if nonuni and firstbad is None:
            firstbad = (unpack(d,3),lo,seq)
    if firstbad is not None:
        print("FAILURE r,s,d,q,coefficients:",r,s,*firstbad,flush=True)
    if best is not None:
        ratio,_,_,d,q,triple,_ = best
        direct = tuple(sum(n*rotated.get(pack((Q,*d,*d))-v,0)
                           for v,n in P.items()) for Q in (q-1,q,q+1))
        assert direct == triple
    counts = (len(slices),len(selected),strict,equal,failed,interiors,badlc,gaps,badmode)
    print(r,s,"Fterms",len(P),"counts",counts,
          "minR",str(best[0]) if best else "-",flush=True)
    return counts,best

print("counts: symmetric slices, selected slices, targeted strict/equal/fail,"
      " all interior tests, all LC failures, gapped slices, nonunimodal slices",flush=True)
total = [0]*9
closest = None
for deg in range(2,6):
    for r in range(1,deg):
        counts,best = test(r,deg-r)
        total = [x+y for x,y in zip(total,counts)]
        if best is not None and (closest is None or best < closest):
            closest = best
print("TOTAL",total)
print("CLOSEST (R,r,s,d,middle q,full triple,equal-pair neighbor contributions)",closest)
```
