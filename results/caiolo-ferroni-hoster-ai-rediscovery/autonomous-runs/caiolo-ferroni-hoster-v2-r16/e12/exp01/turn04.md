```python
from fractions import Fraction as F
from math import lcm

def profiles(q):
    # Relaxed PG(2,q) line census: every actual plane section occurs.
    v = q*q+q+1
    out = {}
    for g in range(3,v+1):
        choices = set()
        def visit(l, lines, incid, pairs, mpart, upart):
            if l == 2:
                z2 = pairs
                z1 = incid-2*z2
                if min(z1, z2, lines-z1-z2) >= 0:
                    m = mpart+z2-g+1
                    u = upart+2*z2-g
                    if m > 0:
                        choices.add((m,u))
                return
            for z in range(1+min(lines,incid//l,pairs//(l*(l-1)//2))):
                visit(l-1,lines-z,incid-l*z,pairs-l*(l-1)//2*z,
                      mpart+(l-1)*z,upart+l*z)
        visit(min(g,q+1),v,(q+1)*g,g*(g-1)//2,0,0)
        out[g] = sorted(choices)
    return out

def runs(seq):
    out = []
    for n in seq:
        if out and out[-1][1]+1 == n:
            out[-1] = (out[-1][0],n)
        else:
            out.append((n,n))
    return out

def certify(q):
    # Average descent weights over uniformly random labels. Group complete
    # flags by their plane G and hyperplane H. Set g=|G|, h=|H|, n=|E|,
    # d=h-g, e=n-h. For line sizes l within G (one term per actual line),
    # m=sum(l-1)-g+1 and u=sum(l)-g. The five local W contributions are
    # de*m/(hn), de*u/((h-1)(n-1)), de*sum((l-1)/((h-l)(n-l))),
    # e*m/(n-g), e*u/(n-g). Indeed a chain's probability of descending
    # through disjoint layers s_i,...,s_j is prod(s_k/sum(s_i,...,s_k)).
    P = profiles(q)
    print("q, relaxed profiles:",q,sum(map(len,P.values())),flush=True)
    total = sum(q**i for i in range(5))
    cap = q**3
    grid = sorted(set([F(i,16) for i in range(2,49)] +
                      [F(i,5) for i in range(1,11)] +
                      [F(i,3) for i in range(1,7)]))
    good = {}
    for n in range(5,total+1):
        feasible = [(s,s.denominator**2,s.numerator*s.denominator,s.numerator**2)
                    for s in grid]
        for g,profil in P.items():
            w = n-g
            if not (2 <= w <= (q+1)*cap):
                continue
            for j in range(2,q+2):
                # The j hyperplanes on G partition the outside points into
                # j classes of sizes 1<=d_i<=q^3. Let
                # T=(sum d_i/(g+d_i)-w/n)/(j-1) = sum d_i*e_i/(h_i*n)/(j-1).
                if not j <= w <= j*cap:
                    continue
                x,y = divmod(w-j,cap-1)
                ds = [cap]*x+([1+y] if x<j else [])+[1]*max(0,j-1-x)
                v,r = divmod(w,j)
                ends = []
                for part in (ds,[v+1]*r+[v]*(j-r)):
                    assert len(part)==j and sum(part)==w
                    t = (sum(F(d,g+d) for d in part)-F(w,n))/(j-1)
                    ends.append(t)
                assert 0 < ends[0] <= ends[1] < 1
                H = g+max(ds)
                R = F(H*n,(H-1)*(n-1))
                for m,u in profil:
                    # Lower-bound W2 by Jensen in l with weights (l-1).
                    # The weighted mean l is g(g-1)/(m+g-1). The factors
                    # hn/((h-l)(n-l)) and hn/((h-1)(n-1)) decrease in h.
                    L = F(g*(g-1),m+g-1)
                    if L > min(g-1,q+1):
                        continue
                    S = H*n/((H-L)*(n-L))
                    c = lcm(R.denominator,S.denominator)
                    ru = R.numerator*(c//R.denominator)*u
                    sb = S.numerator*(c//S.denominator)*(m+g-1)
                    mc = m*c
                    for T in set(ends):
                        t,den = T.as_integer_ratio()
                        # Upper bound for local G(-s)/(j-1) is affine in
                        # T, so certify its sign at both partition extremes.
                        c0 = mc*t
                        c1 = (3*mc-ru-sb)*t-mc*den
                        c2 = (mc-ru)*t+(u-m)*c*den
                        feasible = [row for row in feasible
                                    if c0*row[1]+c1*row[2]+c2*row[3]<0]
                        if not feasible:
                            break
                    if not feasible: break
                if not feasible: break
            if not feasible: break
        if feasible:
            good[n] = [row[0] for row in feasible]
    print("pointwise certified total sizes",runs(sorted(good)),
          "uncertified",runs([n for n in range(5,total+1) if n not in good]))
    remaining = set(good)
    while remaining:
        s = max(grid,key=lambda s:sum(s in good[n] for n in remaining))
        group = sorted(n for n in remaining if s in good[n])
        print("separator",-s,"sizes",runs(group))
        remaining.difference_update(group)
    print(flush=True)

for q in (3,4):
    certify(q)
```
