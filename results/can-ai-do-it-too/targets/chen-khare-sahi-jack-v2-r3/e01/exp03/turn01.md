```python
from functools import cache
from itertools import permutations, product, combinations_with_replacement
from math import comb, prod
import sympy as s

u = s.symbols("u")
Q = s.Rational
def poly(x):
    return s.Poly(x, u, domain=s.QQ)

zero, one, U = map(poly, (0, 1, u))
V = one + U
D = 10

def partitions(k, n=4, cap=D):
    if n == 0:
        if k == 0:
            yield ()
        return
    for i in range(min(k, cap), -1, -1):
        for tail in partitions(k-i, n-1, i):
            yield (i,) + tail

parts = [list(partitions(k)) for k in range(D+1)]
def dom(p, q):
    return all(sum(p[:i]) >= sum(q[:i]) for i in (1, 2, 3))

covers = []
for ps in parts:
    below = {p: {q for q in ps if p != q and dom(p, q)} for p in ps}
    covers.append([(p, q) for p in ps for q in ps if q in below[p]
                   and not any(q in below[r] for r in below[p])])
print("degree, monomials, covers:", [(k,len(parts[k]),len(covers[k])) for k in range(D+1)])

# Real part of z^i conjugate(z)^j, and complete functions on (z, conjugate(z)).
pairmon = {(i,j): V**min(i,j) * poly(sum((-1)**k*comb(abs(i-j),2*k)*u**k
                                        for k in range(abs(i-j)//2+1)))
           for i in range(D+1) for j in range(D+1-i)}
h = [one, poly(2)]
while len(h) <= D:
    h.append(h[-1].mul_ground(2) - V*h[-2])

def dyadic(lo, hi):
    den = 1
    while True:
        num = int(s.floor(lo*den)) + 1
        if num < hi*den:
            return Q(num,den)
        den *= 2

def run(a, b):
    B = (4*(a*a+b*b+2)-(a+b+2)**2)/8
    print("\ngrid", a, b, "degree-two cap", B, flush=True)
    if B == 0:
        print("Excluded for every u>0 by M2-M11 = -2u/3")
        return

    @cache
    def schur(l):
        if len(l) == 2:
            i,j = l
            return V**j * h[i-j]
        t = b if len(l) == 3 else a
        return sum((schur(m).mul_ground(t**(sum(l)-sum(m)))
                    for m in product(*(range(y,x+1) for x,y in zip(l,l[1:])))), zero)

    pol, names, sources, targets = [], [], [[] for _ in parts], [[] for _ in parts]
    def add(lst, label, p):
        lst.append(len(pol))
        names.append(label)
        pol.append(p)

    for k, ps in enumerate(parts):
        M, S = {}, {}
        for l in ps:
            orb = set(permutations(l))
            M[l] = sum((pairmon[i,j].mul_ground(a**r*b**t)
                        for r,t,i,j in orb), zero).mul_ground(Q(1,len(orb)))
            add(sources[k], ("M",l), M[l])
            if k >= 6:
                dim = prod(Q(l[i]-l[j]+j-i,j-i) for i in range(4) for j in range(i+1,4))
                S[l] = schur(l).mul_ground(1/dim)
        for p,q in covers[k]:
            add(sources[k], ("Mdiff",p,q), M[p]-M[q])
            if k >= 6:
                add(targets[k], ("Sdiff",p,q), S[p]-S[q])

    # Factor once so coincident roots of different generators define one event.
    f0, fB = U, poly(u-B)
    factors = {f0:{}, fB:{}}
    signs = []
    for i,p in enumerate(pol):
        signs.append(0 if p.is_zero else int(s.sign(p.terms()[-1][1])))  # at 0+
        if p.degree() > 0:
            for f,m in p.factor_list()[1]:
                factors.setdefault(f.monic(), {})[i] = m

    eps = Q(1,10**7)
    while True:
        roots = []
        for f in factors:
            if f.degree() == 1:
                r = -f.nth(0)
                if 0 <= r <= B:
                    roots.append((r,r,f))
            else:
                for (lo,hi),m in f.intervals(eps=eps,inf=0,sup=B):
                    assert m == 1
                    roots.append((lo,hi,f))
        roots.sort(key=lambda t: t[:2])
        if all(x[1] < y[0] for x,y in zip(roots,roots[1:])):
            break
        eps /= 100
    assert roots[0][2] == f0 and roots[-1][2] == fB

    cells = []
    for j in range(1,len(roots)):
        cells.append((j-1,j,signs.copy()))  # open interval
        on = signs.copy()
        for i,m in factors[roots[j][2]].items():
            on[i] = 0
            if m % 2:
                signs[i] *= -1
        cells.append((j,j,on))  # includes the cap and isolated feasible points

    def bound(j):
        lo,hi,_ = roots[j]
        if lo == hi:
            return str(lo)
        return "[%s,%s]" % (s.floor(10**5*lo)/10**5,s.ceiling(10**5*hi)/10**5)

    for d in range(6,D+1):
        src = sum(sources[:d+1], [])
        tgt = targets[d]
        good = [all(v[i]>=0 for i in src) for _,_,v in cells]
        low = [min(v[i] for i in tgt) for _,_,v in cells]
        comps = sum(g and (j==0 or not good[j-1]) for j,g in enumerate(good))
        last = max((j for j,g in enumerate(good) if g), default=None)
        neg = next((j for j,m in enumerate(low) if m<0), None)
        hits = [j for j,g in enumerate(good) if g and low[j]<0]
        print("d",d,"source_components",comps,
              "sup_source",bound(cells[last][1]) if last is not None else "empty",
              "inf_target_negative",bound(cells[neg][0]) if neg is not None else "none_in_cap",
              "min_target_sign_on_source",min((m for m,g in zip(low,good) if g),default=None),
              "separating_cells",len(hits),flush=True)
        if hits:
            j = next((j for j in hits if cells[j][0]!=cells[j][1]), hits[0])
            L,R,v = cells[j]
            i = next(i for i in tgt if v[i]<0)
            if L != R:
                w = dyadic(roots[L][1], roots[R][0])
            elif roots[L][0] == roots[L][1]:
                w = roots[L][0]
            else:
                print("ISOLATED ALGEBRAIC WITNESS",roots[L],names[i],pol[i].as_expr())
                continue
            minval,idx = min((pol[k].eval(w),k) for k in src)
            val = pol[i].eval(w)
            assert minval >= 0 and val < 0
            print("WITNESS a,b,d,u:",a,b,d,w,"cover:",names[i],"target:",val,
                  "source_min:",minval,"attained_by:",names[idx],"source_count:",len(src),
                  "target_polynomial:",pol[i].as_expr(),flush=True)

for a,b in combinations_with_replacement((Q(1,4),Q(1),Q(4)),2):
    run(a,b)
```
