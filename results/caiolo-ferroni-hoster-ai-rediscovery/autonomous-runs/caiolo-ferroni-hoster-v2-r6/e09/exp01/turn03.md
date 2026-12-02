```python
# Test every ambient n >= 5, not just n <= 18, at the five field orders.
# For fixed truncation rank r <= 18 the ambient counts are polynomials
# of degree <= 2(r-1) in T=q^s on each sufficiently large parity class.
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import groupby
from math import comb, gcd, lcm, prod
from fractions import Fraction

R = 18
layers = [[(d,k,e) for k in range(d+1) for e in ((1,-1) if k else (1,))]
          for d in range(R)]
types = sum(layers, [])
O = (0,0,1)
U = [[(-1)**i*comb(j-i,i) for i in range(j//2+1)] for j in range(R+1)]

def exact(a,b):
    v,m = divmod(a,b)
    assert m == 0
    return v

def run_field(q):
    M = 1 if q%4 == 1 else -1
    @lru_cache(None)
    def nums(m,e,T):
        # Actual nonsingular dimension m+2s, determinant character e*M^s.
        # Return (q-1)P_zero, 2P_square, 2P_nonsquare.
        if m == 0:
            assert T == 1
            return (0,0,0)
        assert m > 0
        a = q**(m-1)*T*T
        b = e*M**(m//2)*q**((m-1)//2)*T
        if m%2:
            return (a-1,a+b,a-b)
        return (a-1+(q-1)*b,a-b,a-b)

    points, hyper, lower = {},{},{}
    line = [(q**j-1)//(q-1) for j in range(2*R+2)]
    den = {}
    for t in types:
        d,k,e = t
        h = d-k
        z,a,b = nums(k,e,1)
        z,a,b = exact(z,q-1),exact(a,2),exact(b,2)
        points[t] = line[h]+q**h*z, q**h*a, q**h*b
        hp = {}
        if h: hp[d-1,k,e] = q**k*line[h]
        if z: hp[d-1,k-2,e*M] = z
        if a: hp[d-1,k-1,e] = a
        if b: hp[d-1,k-1,-e] = b
        assert sum(hp.values()) == line[d] == sum(points[t])
        hyper[t] = hp
        rows = [{} for _ in range(d)]+[{t:1}]
        for j in range(d-1,-1,-1):
            tmp = defaultdict(int)
            for v,c in hp.items():
                for w,m in lower[v][j].items():
                    tmp[w] += c*m
            rows[j] = {w:exact(c,line[d-j]) for w,c in tmp.items()}
        lower[t] = rows
        den[t] = prod(q**j-1 for j in range(1,h+1))*prod(
            nums(j,e,1)[2 if j==1 and e==-1 else 1] for j in range(k,0,-1))
    D = lcm(*den.values())
    weights = defaultdict(list)
    for mask in range(1,7):
        pts = {t:sum(c for i,c in enumerate(v) if mask & (1<<i))
               for t,v in points.items()}
        L = {}
        for t in types:
            if any(pts[t]==pts[w] for w in hyper[t]):
                continue
            d,k,e = t
            out = [int(t==O)]+[0]*(d//2)
            for j,row in enumerate(lower[t][:d]):
                v = [0]*(j//2+1)
                for w,c in row.items():
                    if w in L:
                        for i,a in enumerate(L[w]):
                            v[i] += c*a
                gap = d-j
                for i,a in enumerate(v):
                    for l,b in enumerate(U[gap]):
                        out[i+l] += (-1)**(gap+1)*a*b
            L[t] = out
            weights[t].append((mask,tuple(a*(D//den[t]) for a in out)))

    def gammas(n,E,T):
        sums = {mask:[[0]*(d//2+1) for d in range(R)] for mask in range(1,7)}
        totals = [0]*R
        for t in types:
            d,k,e = t
            if d >= n:
                break
            h,m,f,c = d-k,n,E,1
            for _ in range(h):
                c *= nums(m,f,T)[0]
                m,f = m-2,f*M
                if not c: break
            if c:
                for j in range(k,0,-1):
                    c *= nums(m,f,T)[2 if j==1 and e==-1 else 1]
                    m -= 1
                    if not c: break
            if T==1:
                totals[d] += exact(c,den[t])
            if c:
                for mask,w in weights[t]:
                    v = sums[mask][d]
                    for i,b in enumerate(w):
                        v[i] += c*b
        if T==1:
            gauss = 1
            for d in range(min(n,R)):
                assert totals[d]==gauss
                gauss = exact(gauss*(q**(n-d)-1),q**(d+1)-1)
        for mask,summ in sums.items():
            for r in range(1,min(n,R)+1):
                g = [0]*((r-1)//2+1)
                for d in range(r):
                    gap = r-d
                    sign = (-1)**(gap+1)
                    for i,c in enumerate(summ[d]):
                        for j,b in enumerate(U[gap-1]):
                            g[i+j] += sign*c*b
                yield (mask,r),tuple(g)

    def val(g,a,b):
        # b^deg(g) G(-a/b), exactly.
        v,h = g[-1],1
        for c in reversed(g[:-1]):
            h *= b
            v = c*h-a*v
        return v

    @lru_cache(None)
    def grid(res):
        xs = [Fraction(q*(res+j),res)*Fraction(2)**k
              for k in range(-10,15) for j in range(res)]
        return [(x.numerator,x.denominator) for x in xs]

    def probes(rows):
        # Rows give coefficients of binom(T-1,j), starting at j=0.
        # Common signs for every row imply signs for every integer T>=1.
        deg = len(rows[0])-1
        assert min(rows[0][0],rows[0][-1]) > 0
        if any(min(g[0],g[-1])<0 for g in rows):
            return None
        if deg<=1:
            return ()
        for res in (8,32,128):
            pts = grid(res)
            signs = [((v>0)-(v<0)) for a,b in pts for v in [val(rows[0],a,b)]]
            chosen = []
            for sign,inds in groupby(range(len(pts)),key=signs.__getitem__):
                if sign != (-1)**(len(chosen)+1):
                    continue
                ids = list(inds)
                for i in sorted(ids,key=lambda i:abs(2*i-ids[0]-ids[-1])):
                    a,b = pts[i]
                    if all(sign*val(g,a,b)>=0 for g in rows[1:]):
                        chosen.append((a,b))
                        break
                if len(chosen)==deg-1:
                    return tuple(chosen)
        return None

    def passes(g,P):
        return g[0]>0 and g[-1]>0 and all(
            (-1)**i*val(g,a,b)>0 for i,(a,b) in enumerate(P,1))

    stats = Counter()
    bank = defaultdict(list)
    example = None
    # The bases 34 and 35 ensure no negative formal dimensions occur in
    # any orthogonal flag used to count spaces of dimension <= 17.
    for n in (34,35):
        for E in (1,-1):
            table = defaultdict(list)
            for T in range(1,2*(R-1)+3):
                for key,g in gammas(n,E,T):
                    table[key].append(g)
            for (mask,r),vals in table.items():
                dif = []
                vs = vals
                for j in range(2*(r-1)+2):
                    a = vs[0]
                    if j==2*(r-1)+1:
                        assert not any(a)
                    elif any(a):
                        div = gcd(*a)
                        dif.append(tuple(c//div for c in a))
                    vs = [tuple(y-x for x,y in zip(u,v)) for u,v in zip(vs,vs[1:])]
                P = probes(dif)
                if P is None:
                    print("UNCERTIFIED TAIL (not a counterexample)",q,n,E,mask,r,flush=True)
                    stats["unresolved tails"] += 1
                else:
                    stats["certified tails"] += 1
                    if P not in bank[mask,r]:
                        bank[mask,r].append(P)
                    if n==34 and E==1 and mask==1 and r==18:
                        example = P

    for n in range(5,34):
        for E in (1,-1):
            for (mask,r),g in gammas(n,E,1):
                if not any(passes(g,P) for P in bank[mask,r]):
                    P = probes([g])
                    if P is None:
                        import sympy as sp
                        x = sp.Symbol("x")
                        f = sp.Poly.from_list(list(reversed(g)),x).sqf_part()
                        nr = f.count_roots(-sp.oo,0)
                        if nr != f.degree():
                            print("CANDIDATE",q,n,E,mask,r,
                                  "gamma",tuple(exact(c,D) for c in g),
                                  "distinct negative roots",nr,"sqfree degree",f.degree(),
                                  flush=True)
                            raise SystemExit
                        stats["finite Sturm fallbacks"] += 1
                    else:
                        bank[mask,r].append(P)
                stats["certified finite"] += 1
                if (q,n,E,mask,r)==(3,5,1,1,5):
                    assert tuple(exact(c,D) for c in g)==(7290,29160,6840)
    print("q",q,dict(stats),"rank 18 zero-locus tail interior probes |y|:",
          example,flush=True)

for q in (3,5,7,9,11):
    run_field(q)
```
