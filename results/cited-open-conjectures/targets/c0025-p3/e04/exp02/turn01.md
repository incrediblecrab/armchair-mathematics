```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n, n if cap is None else cap), 0, -1):
        for p in partitions(n-j, j):
            yield (j,) + p

def columns_squared(p):
    return sum(sum(j >= i for j in p)**2 for i in range(1, max(p, default=0)+1))

def chi(a, q):
    a %= q
    assert a
    return 1 if pow(a, (q-1)//2, q) == 1 else -1

def sp_order(n, q):
    assert n % 2 == 0
    h = n//2
    return q**(h*h) * prod(q**(2*i)-1 for i in range(1, h+1))

def o_order(n, det, q):
    if n == 0:
        return 1
    h = n//2
    if n % 2:
        return 2*sp_order(2*h, q)
    eps = chi(-1, q)**h * det
    return 2*q**(h*(h-1))*(q**h-eps)*prod(q**(2*i)-1 for i in range(1,h))

def eig_primary(n, q):
    """Wall parameters for one of the two eigenvalues. Q(x)=x^T B x."""
    neg = chi(-1, q)
    for p in partitions(n):
        mult = Counter(p)
        if any(j % 2 == 0 and m % 2 for j, m in mult.items()):
            continue
        odd = sorted(j for j in mult if j % 2)
        dim_c = (columns_squared(p) - sum(mult[j] for j in odd))//2
        dim_red = sum(m*(m-1 if j % 2 else m+1)//2 for j,m in mult.items())
        for signs in product((1,-1), repeat=len(odd)):
            # Odd blocks use the determinant of their middle-layer form.
            t = dict(zip(odd, signs))
            det = neg**sum((j//2)*m for j,m in mult.items()) * prod(signs)
            c = q**(dim_c-dim_red) * prod(
                o_order(m,t[j],q) if j % 2 else sp_order(m,q)
                for j,m in mult.items())
            rank = mult[1]
            eig = (len(p), rank, t.get(1,1))
            label = ".".join(f"{j}^{mult[j]}" + (
                ("s" if t[j] == 1 else "n") if j % 2 else "")
                for j in sorted(mult)) or "-"
            yield det, c, eig, label

def monics(d,q):
    for a in product(range(q), repeat=d):
        yield a+(1,)

def divides(b,a,q):
    r = list(a)
    for i in range(len(r)-len(b),-1,-1):
        k = r[i+len(b)-1]
        for j,c in enumerate(b):
            r[i+j] = (r[i+j]-k*c) % q
    return not any(r)

def val(f,x,q):
    return sum(a*x**i for i,a in enumerate(f)) % q

def other_primary_systems(h,q):
    # f is the minimal polynomial of alpha+alpha^-1.
    # Record dimension/2, determinant character of B, spinor character,
    # full orthogonal centralizer order, and primary parameters.
    by_weight = [[(1,1,1,"")]] + [[] for _ in range(h)]
    for d in range(1,h+1):
        trial = [b for e in range(1,d//2+1) for b in monics(e,q)]
        for f in monics(d,q):
            a,b = val(f,2,q),val(f,-2,q)
            if not a*b or any(divides(u,f,q) for u in trial):
                continue
            eps = chi(a*b,q)               # +1: GL; -1: unitary
            sn = chi((-1)**d*b,q)          # det((1+g)/2) modulo squares
            det0 = chi(-1,q)**d * eps
            Q = q**d
            tag = "".join(map(str,f[:-1]))
            for w in range(h,-1,-1):
                for k in range(1,(h-w)//d+1):
                    for p in partitions(k):
                        mult = Counter(p)
                        c = Q**(columns_squared(p)-sum(m*m for m in mult.values()))
                        for m in mult.values():
                            c *= Q**(m*(m-1)//2)*prod(Q**i-eps**i for i in range(1,m+1))
                        suffix = "/" + tag + ":" + "".join(map(str,p))
                        by_weight[w+d*k].extend(
                            (det*det0**k, spin*sn**k, z*c, name+suffix)
                            for det,spin,z,name in by_weight[w])
    return by_weight

def fixed_lines(eig, s, q):
    e,r,t = eig
    if not r:
        return 0
    h = r//2
    eps = chi(-1,q)**h*t
    vectors_of_one_value = (q**(r-1) + s*eps*q**h if r % 2 else
                            q**(r-1) - eps*q**(h-1))
    return q**(e-r)*vectors_of_one_value//2

def rank_tag(eig):
    _,r,t = eig
    return "0" if r == 0 else ("S" if t == 1 else "N") if r == 1 else str(r)

def run(n,q):
    full = o_order(n,1,q)
    G = full//4
    prim = [list(eig_primary(i,q)) for i in range(n+1)]
    other = other_primary_systems(n//2,q)
    total = classes = 0
    D = [0,0]
    burnside = [0,0]
    missed = defaultdict(list)
    for a in range(1,n+1,2):
        for b in range(0,n-a+1,2):        # even negative primary dimension: det(g)=1
            for dp,cp,ep,lp in prim[a]:
                for dm,cm,em,lm in prim[b]:
                    for dw,sw,cw,lw in other[(n-a-b)//2]:
                        if dp*dm*dw != 1 or dm*sw != 1:
                            continue      # ambient determinant of B; spinor norm of g
                        C = cp*cm*cw
                        assert full % C == 0
                        size = full//C     # retained O-class = SO-class, even if Omega splits it
                        total += size
                        classes += 1
                        hits = [fixed_lines(ep,s,q)+fixed_lines(em,s,q) for s in (1,-1)]
                        for i,F in enumerate(hits):
                            burnside[i] += F*size
                            if not F:
                                D[i] += size
                        if 0 in hits:
                            key = (rank_tag(ep),rank_tag(em))
                            missed[key].append((C,lp+"|"+lm+(lw or "/-")))
    assert total == G and burnside == [G,G], (n,q,total,G,burnside)
    print(f"\nOmega_{n}({q}), Q=sum(x_i^2), |G|={G}, retained SO-classes={classes}")
    for i,s in enumerate((1,-1)):
        print("square" if s==1 else "nonsquare",
              "degree",fixed_lines((n,n,1),s,q),
              "D",D[i],"delta",Fraction(D[i],G),"325D-89|G|",325*D[i]-89*G)
    print("Missed-class ledger: (rank/type at +1,-1), number of SO-classes, element count,",
          "then full-O centralizer:class parameters. S,N mean rank one.")
    for key, rows in sorted(missed.items()):
        print(key,len(rows),sum(full//c for c,_ in rows),
              " ".join(f"{c}:{name}" for c,name in rows))

for n,q in [(7,3),(7,5),(9,3)]:
    run(n,q)
```
