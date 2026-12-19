```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb, isqrt, lcm
import networkx as nx
from sympy import divisors, factorint, totient

# Reconstruct generic class tables for Sp4(2^f) and maximal subgroup
# types. Store multiplicities: classes with identical weights are still
# distinct matching vertices, represented by integral capacities.
target = Fraction(89, 325)
def ds(t):
    return [int(d) for d in divisors(t) if d > 1]
def phi(d):
    return int(totient(d))
def checked(rows, size):
    assert all(n > 0 and size % c == 0 and c % m == 0
               for (m,c),n in rows.items())
    assert sum(n*(size//c) for (m,c),n in rows.items()) == size
    return rows

def matching(G, H):
    byG, byH = defaultdict(dict), defaultdict(dict)
    for (m,c),n in G.items():
        byG[m][c] = n
    for (m,c),n in H.items():
        byH[m][c] = n
    missing = Fraction()
    for m, levels in byG.items():
        net = nx.DiGraph()
        net.add_nodes_from(("src","dst"))
        for ch,n in byH[m].items():
            net.add_edge(("h",ch),"dst",capacity=n)
        rank = 0
        # The maximum weight in a transversal matroid is obtained from
        # the successive ranks of the prefixes in descending weight order.
        for cg,num in sorted(levels.items()):
            net.add_edge("src",("g",cg),capacity=num)
            for ch in byH[m]:
                if cg % ch == 0:
                    net.add_edge(("g",cg),("h",ch),capacity=num)
            r = nx.maximum_flow_value(net,"src","dst")
            missing += Fraction(num - (r-rank), cg)
            rank = r
    return missing

def sl2(q):
    size = q*(q*q-1)
    H = Counter({(1,size):1, (2,q):1})
    for t in (q-1,q+1):
        for m in ds(t):
            H[m,t] += phi(m)//2
    return checked(H,size)

def sp4(q):
    size = q**4*(q*q-1)*(q**4-1)
    G = Counter()
    miss = [Counter() for _ in range(3)]  # P1, O4+, O4-
    def row(m,c,n=1,flags=(False,False,False)):
        if not n:
            return
        G[m,c] += n
        for i,v in enumerate(flags):
            if v:
                miss[i][m,c] += n
    row(1,size)
    # Three involution classes. The rank-two alternating type has
    # a totally singular fixed Lagrangian for every invariant refinement.
    row(2,q**4*(q*q-1))
    row(2,q**4*(q*q-1),flags=(0,0,1))
    row(2,q**4)
    row(4,2*q*q,2)
    # Both orthogonal groups have exactly one class of order four
    # (in their outer coset), so each misses one of two equal-weight classes.
    miss[1][4,2*q*q] += 1
    miss[2][4,2*q*q] += 1

    types = []
    for sign,t in ((1,q-1),(-1,q+1)):
        for m in ds(t):
            num = phi(m)//2
            types.append((sign,t,m,num))
            # A toral plane plus a symplectic 1-primary plane. Identity
            # and transvection on the latter both admit forms of both signs.
            row(m,t*q*(q*q-1),num)
            row(2*m,t*q,num)
            # Repeated toral plane; GL2 or GU2 centralizer in the
            # semisimple case. Its unique fixed quadratic form is plus.
            flags = (sign < 0, False, True)
            row(m,q*t*(q*q-1),num,flags)
            row(2*m,q*t,num,flags)

    for i,j in combinations_with_replacement(range(len(types)),2):
        a,t,m,h = types[i]
        b,u,k,v = types[j]
        num = h*v if i!=j else comb(h,2)
        row(lcm(m,k),t*u,num,(a==b==-1,a*b==-1,a*b==1))

    for t,sign in ((q*q-1,1),(q*q+1,-1)):
        for m in ds(t):
            if sign==1 and ((q-1)%m==0 or (q+1)%m==0):
                continue
            assert phi(m)%4==0
            row(m,t,phi(m)//4,(True,sign==-1,sign==1))
    return size, checked(G,size), miss

def wreath(q):
    K = sl2(q)
    H = Counter()
    rows = list(K.items())
    for i,j in combinations_with_replacement(range(len(rows)),2):
        (m,c),h = rows[i]
        (k,d),v = rows[j]
        if i!=j:
            H[lcm(m,k),c*d] += h*v
        else:
            if h>1:
                H[m,c*c] += comb(h,2)
            H[m,2*c*c] += h
    for (m,c),n in rows:
        H[2*m,2*c] += n
    return checked(H,2*(q*(q*q-1))**2)

def twisted(q):
    H = Counter()
    for (m,c),n in sl2(q*q).items():
        if m<=2 or (q-1)%m==0 or (q+1)%m==0:
            H[m,2*c] += n
        else:
            assert n%2==0
            H[m,c] += n//2
    # Shintani descent on the field coset of SL2(q^2):2:
    # square conjugate to the norm, and H-centralizer twice its
    # SL2(q)-centralizer.
    for (m,c),n in sl2(q).items():
        H[2*m,2*c] += n
    return checked(H,2*q*q*(q**4-1))

def suzuki(q):
    size = q*q*(q*q+1)*(q-1)
    H = Counter({(1,size):1,(2,q*q):1,(4,2*q):2})
    for t,w in ((q-1,2),(q-isqrt(2*q)+1,4),(q+isqrt(2*q)+1,4)):
        for m in ds(t):
            assert phi(m)%w==0
            H[m,t] += phi(m)//w
    return checked(H,size)

results = defaultdict(list)
for f in range(2,17):
    q = 2**f
    S,G,miss = sp4(q)
    assert sum(G.values()) == q*q+2*q+3
    for name,absent in zip(("P1","O4+","O4-"),miss):
        exact = sum((Fraction(n,c) for (m,c),n in absent.items()),Fraction())
        assert (S*exact).denominator==1
        H = wreath(q) if name=="O4+" else twisted(q) if name=="O4-" else None
        lo = None if H is None else matching(G,H)
        assert lo is None or lo<=exact
        results[name].append((q,lo,exact))
        if f==2:
            print("Sp4(4)",name,"matching",lo,"exact",exact,
                  "D",S*exact,"of",S,"missing (order,centralizer,multiplicity)",
                  sorted((*k,n) for k,n in absent.items()))
    if f%2:
        results["Suzuki"].append((q,matching(G,suzuki(q)),None))
    for r in factorint(f):
        _,H,_ = sp4(2**(f//r))
        results["subfield"].append((q,matching(G,H),None))

for name,rows in results.items():
    exacts = [(d,q) for q,lo,d in rows if d is not None]
    bounds = [(lo,q) for q,lo,d in rows if lo is not None]
    print(name,"pairs",len(rows),
          "minimum exact (delta,q)",min(exacts) if exacts else None,
          "minimum matching (lower bound,q)",min(bounds) if bounds else None,
          "matching survivors",[(q,str(lo),str(d)) for q,lo,d in rows
                                if lo is not None and lo<target],
          "exact violations",[(q,str(d)) for d,q in exacts if d<target])
```
