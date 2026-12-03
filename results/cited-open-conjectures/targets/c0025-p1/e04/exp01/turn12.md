```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd, isqrt
from sympy import divisors, factorint, totient

# Rank-one exceptional groups. Test every Suzuki maximal-subgroup type,
# and the nonsoluble maximal-subgroup types of the small Ree groups.
target = Fraction(89, 325)

def ds(n):
    return [int(m) for m in divisors(n) if m > 1]

def checked(T, size):
    assert all(n > 0 and c % m == 0 and size % c == 0 for (m,c),n in T.items())
    assert sum(n*(size//c) for (m,c),n in T.items()) == size
    return T

def cyclic(T, t, w, omit_involution=False):
    for m in ds(t):
        if omit_involution and m == 2:
            continue
        a = int(totient(m))
        assert a % w == 0
        T[m,t] += a//w

def match(G,H):
    # Capacitated matching on equal (order,centralizer) rows, selecting
    # ambient classes in descending weight. All capacities are integers.
    gs,hs = defaultdict(dict),defaultdict(dict)
    for (m,c),n in G.items():
        gs[m][c] = n
    for (m,c),n in H.items():
        hs[m][c] = n
    missing = Fraction()
    for m,levels in gs.items():
        free = hs[m].copy()
        edges = {c:[h for h in free if c%h == 0] for c in levels}
        held = defaultdict(Counter)
        def path(c,limit,seen_g,seen_h):
            seen_g.add(c)
            for h in edges[c]:
                if h in seen_h:
                    continue
                seen_h.add(h)
                if free[h]:
                    f = min(free[h],limit)
                    free[h] -= f
                    held[h][c] += f
                    return f
                for old,num in list(held[h].items()):
                    if num and old not in seen_g:
                        f = path(old,min(num,limit),seen_g,seen_h)
                        if f:
                            held[h][old] -= f
                            held[h][c] += f
                            return f
            return 0
        for c,n in sorted(levels.items()):
            while n:
                f = path(c,n,set(),set())
                if not f:
                    break
                n -= f
            missing += Fraction(n,c)
    return missing

def sz(q):
    S = q*q*(q*q+1)*(q-1)
    T = Counter({(1,S):1,(2,q*q):1,(4,2*q):2})
    for t,w in ((q-1,2),(q-isqrt(2*q)+1,4),(q+isqrt(2*q)+1,4)):
        cyclic(T,t,w)
    assert sum(T.values()) == q+3
    return S,checked(T,S)

def frobenius_torus(t,w):
    # C_t:C_w, with fixed-point-free complement. Each element outside
    # the kernel is conjugate to a unique nonidentity complement element.
    H = Counter({(1,t*w):1})
    cyclic(H,t,w)
    for m in ds(w):
        H[m,w] += int(totient(m))
    return checked(H,t*w)

def sz_borel(q):
    s = q*q*(q-1)
    H = Counter({(1,s):1,(2,q*q):1,(4,2*q):2})
    cyclic(H,q-1,1)
    return checked(H,s)

def ree(q):
    S = q**3*(q**3+1)*(q-1)
    T = Counter({(1,S):1,(2,q*(q*q-1)):1,(3,q**3):1,
                 (3,2*q*q):2,(6,2*q):2,(9,3*q):3})
    cyclic(T,q-1,2,True)
    # The torus of order q+1 is V4 x C_s. Away from its four
    # 2-elements its rational Weyl group is free of order six.
    s = (q+1)//4
    for m in ds(s):
        a = int(totient(m))
        assert a%6 == 0
        T[m,q+1] += a//6
        T[2*m,q+1] += a//2
    for t in (q+1-isqrt(3*q),q+1+isqrt(3*q)):
        cyclic(T,t,6)
    assert sum(T.values()) == q+8
    return S,checked(T,S)

def ree_inv_centralizer(q):
    # C_G(i) = C2 x PSL2(q).
    s = q*(q*q-1)//2
    L = Counter({(1,s):1,(3,q):2})
    for t in ((q-1)//2,(q+1)//2):
        for m in ds(t):
            if m==2:
                L[m,2*t] += 1
            else:
                L[m,t] += int(totient(m))//2
    checked(L,s)
    H = Counter()
    for (m,c),n in L.items():
        H[m,2*c] += n
        H[m if m%2==0 else 2*m,2*c] += n
    return checked(H,2*s)

def mass(T,absent):
    return sum((Fraction(n,c) for (m,c),n in T.items() if absent(m,c)),Fraction())

results = defaultdict(list)
for f in range(3,26,2):
    q = 2**f
    S,G = sz(q)
    groups = [("Suzuki Borel",q*q*(q-1),sz_borel(q))]
    for tag,t,w in (("split",q-1,2),("minus",q-isqrt(2*q)+1,4),
                    ("plus",q+isqrt(2*q)+1,4)):
        groups.append(("Suzuki torus "+tag,t*w,frobenius_torus(t,w)))
    for r in factorint(f):
        q0 = 2**(f//r)
        if q0 > 2:  # Sz(2) is soluble, not an additional maximal type.
            s,H = sz(q0)
            groups.append(("Suzuki subfield",s,H))
    for label,s,H in groups:
        assert S%s==0
        lo = match(G,H)
        # Actual image: each odd order lies in a unique torus type,
        # and powers of one generator meet every class of that order.
        # The two order-four classes are inverse, so both or neither meet H.
        orders = {m for m,c in H}
        exact = mass(G,lambda m,c:m not in orders)
        assert lo<=exact and (S*exact).denominator==1
        results[label].append((q,S//s,lo,exact))

    q = 3**f
    S,G = ree(q)
    H = ree_inv_centralizer(q)
    lo = match(G,H)
    # Actual permutation character support: commuting with an involution
    # is equivalent to having even centralizer, since all involutions fuse.
    exact = mass(G,lambda m,c:c%2==1)
    plus,minus = q+1+isqrt(3*q),q+1-isqrt(3*q)
    torus_part = Fraction(plus-1,6*plus)+Fraction(minus-1,6*minus)
    assert exact == torus_part + Fraction(q*q+1,q**3)
    assert lo<=exact and (S*exact).denominator==1
    results["Ree involution centralizer"].append((q,S//(q*(q*q-1)),lo,exact))
    if f==3:
        print("Ree(27) involution action: order",S,"degree",S//(q*(q*q-1)),
              "D",S*exact,"exact",exact,"matching",lo,
              "missing (order,centralizer,multiplicity)",
              sorted((m,c,n) for (m,c),n in G.items() if c%2))
    for r in factorint(f):
        q0 = 3**(f//r)
        s,H = ree(q0)  # includes the nonsimple full subfield group Ree(3)
        assert S%s==0 and gcd(s,q-1)==q0-1
        # The split torus alone certifies this lower bound, independently
        # of any ambiguity in fusion of the subfield's order-nine classes.
        split_part = Fraction(q-q0,2*(q-1))
        lo = match(G,H)
        assert lo>=split_part
        results["Ree subfield"].append((q,S//s,lo,None))

for label,rows in results.items():
    exacts = [(d,q,degree) for q,degree,lo,d in rows if d is not None]
    print(label,"pairs",len(rows),"minimum matching (bound,q,degree)",
          min((lo,q,degree) for q,degree,lo,d in rows),
          "minimum exact (delta,q,degree)",min(exacts) if exacts else None,
          "matching survivors",[(q,degree,str(lo),str(d)) for q,degree,lo,d in rows if lo<target],
          "exact violations",[(q,degree,str(d)) for d,q,degree in exacts if d<target])
```
