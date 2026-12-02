```python
from collections import Counter
from itertools import combinations
from math import comb, factorial
import sympy as sp

def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1) & s

def verify(n, h, chosen, expected):
    m = n-7
    # Relabel only to put the indistinguishable unused common points last.
    marked = max(6-h, 1+max((q for q,_,_ in chosen), default=-1))
    na = m-marked
    ns = n-na
    M = 1 << ns
    E = (1 << n)-1
    e = 1 << (ns-1)
    Q = [1 << i for i in range(marked)] + [M << i for i in range(na)]
    X = [1 << (marked+i) for i in range(3)]
    Y = [1 << (marked+3+i) for i in range(3)]
    L = sum(Q)
    A, B = L|sum(X), L|sum(Y)
    edges = ((0,1),(0,2),(1,2))
    def groups(X,c):
        if not 0 <= c < 3:
            return X
        a,b = edges[c]
        return [X[a]|X[b], X[3-a-b]]

    oldP = {A,B}
    long = {L}
    for q,z in enumerate(Q):
        gx,gy = groups(X,q), groups(Y,q-(3-h))
        long.update(z|g for g in gx+gy if g.bit_count()==2)
        oldP.update(z|a|b for a in gx for b in gy)
    lines = long.copy()
    for a,b in combinations(bits(E^e),2):
        if not any((a|b)&~l==0 for l in long):
            lines.add(a|b)
    sel = [Q[q]|sum(X[i] for i in a)|sum(Y[j] for j in b)
           for q,a,b in chosen]
    assert set(sel) <= oldP-{A,B} and len(set(sel))==len(sel)
    assert all((u&v).bit_count()<=1 for u,v in combinations(sel,2))
    planes = {p|e if p in sel else p for p in oldP}
    planes.update(l|e for l in lines if not any(l&~p==0 for p in sel))
    lines.update(e|b for b in bits(E^e))

    # Check the primal incidence axioms on the full labeled ground set.
    pairline = {}
    for l in lines:
        for a,b in combinations(bits(l),2):
            assert (a|b) not in pairline
            pairline[a|b] = l
    assert len(pairline)==comb(n,2)
    through = Counter()
    for p in planes:
        for a,b in combinations(bits(p),2):
            assert pairline[a|b]&~p==0
        for a,b,c in combinations(bits(p),3):
            if not c & pairline[a|b]:
                through[a|b|c] += 1
    assert len(through)==comb(n,3)-sum(comb(l.bit_count(),3) for l in lines)
    assert set(through.values())=={1}
    assert all(not any((E^p)&~t==0 for t in planes) for p in planes)

    # Rank of every subset modulo permutations of the na anonymous points.
    # An orbit is (special mask, anonymous cardinality), not a rank signature.
    N = M*(na+1)
    rank = bytearray([4])*N
    for v,flats in ((3,planes),(2,lines),(1,list(bits(E))),(0,[0])):
        for mask,k in {(p&(M-1), (p>>ns).bit_count()) for p in flats}:
            for t in subsets(mask):
                for j in range(k+1):
                    rank[j*M+t]=v

    r = n-4
    levels = [[] for _ in range(r+1)]
    for k in range(na+1):
        for s in range(M):
            i = k*M+s
            v = rank[i]
            if ((k==0 or rank[i-M]==v)
                and all(rank[i-b]==v for b in bits(s))):
                levels[k+s.bit_count()-v].append(i)
    assert levels[0]==[0] and levels[r]==[N-1]
    flatcount = sum(comb(na,i//M) for level in levels for i in level)

    # Exact polynomial packing: each coefficient is nonnegative, bounded by
    # n! * 2^r subchains/refinements times 2^r per product of D entries.
    width = (factorial(n)*4**r).bit_length()+1
    x = 1 << width
    D = [(-1)**u*((x**(u+1)-1)//(x-1)) for u in range(r+1)]
    H = [0]*N
    for v,level in enumerate(levels):
        ini = (-x)**v
        for i in level:
            H[i] += ini
        if v==r:
            break
        # Subset zeta transform of already solved actual dual flats at
        # nullity v. Binom(k,j) counts destinations from ONE fixed source.
        rows = {}
        for i in level:
            k,s = divmod(i,M)
            if k not in rows:
                rows[k] = [0]*M
            rows[k][s] = H[i]
        for z in rows.values():
            step = 1
            while step < M:
                for start in range(step,M,2*step):
                    for j in range(start,start+step):
                        z[j] += z[j-step]
                step *= 2
        factors = [[(comb(k,j),z) for j,z in rows.items() if j<=k]
                   for k in range(na+1)]
        for w in range(v+1,r+1):
            c = D[w-v]
            for i in levels[w]:
                k,s = divmod(i,M)
                H[i] -= c * sum(a*z[s] for a,z in factors[k])

    packed = H[-1]
    coef = []
    for _ in range(r):
        packed,a = divmod(packed,x)
        coef.append(a)
    assert packed==0 and coef==coef[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(coef[j]-sum(comb(r-1-2*i,j-i)*a for i,a in enumerate(g)))
    assert tuple(g)==expected, (n,h,g)

    t = sp.Symbol('t')
    p = sp.Poly.from_list(coef[::-1],t,domain=sp.ZZ).sqf_part()
    seq = [p,p.diff().primitive()[1]]
    while seq[-1].degree()>0:
        a,b = seq[-2:]
        # prem multiplies rem by LC(b)^(deg(a)-deg(b)+1).
        c = -a.prem(b)
        if b.LC()<0 and (a.degree()-b.degree()+1)%2:
            c = -c
        assert not c.is_zero
        seq.append(c.primitive()[1])
    def var(values):
        s = [int(sp.sign(a)) for a in values if a!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    variations = (var(f.LC()*(-1)**f.degree() for f in seq),
                  var(f.TC() for f in seq),var(f.LC() for f in seq))
    print("n,h,selected:",n,h,len(sel),"primal lines/planes:",len(lines),len(planes),
          "all plane complements rank 4; actual dual flats/orbits:",flatcount,
          sum(map(len,levels)),"H* square-free degree, Sturm:",p.degree(),variations,
          "Gamma:",g,flush=True)

verify(14,3,(),(309,206769,6491238,29930133,19383003))
verify(14,3,((0,(0,1),(0,1)),(0,(2,),(2,)),(3,(0,),(2,)),
             (3,(2,),(0,)),(4,(1,),(2,)),(4,(2,),(1,))),
       (296,193891,5991558,27255589,17431667))
verify(30,2,((0,(0,1),(2,)),(1,(0,2),(0,1)),(3,(1,),(0,)),
             (4,(1,),(1,)),(4,(2,),(2,))),
       (2672,125929694563,3964533675431511,6003805751012138209,
        1584333219389042809632,122957020590381259988488,
        3601314069642941033240058,45118528540466404020250642,
        255147692781961850612228828,650597996327383735833010144,
        703296823186245941919160535,274008062227813159516939617,
        25021813508029867768142096))
```
