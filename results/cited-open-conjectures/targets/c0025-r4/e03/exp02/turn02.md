```python
from collections import Counter
from fractions import Fraction as F
import sympy as sp

# Semisimple multiplicities from the Weyl-orbit enumeration in turn 1.
# Regular rows list (centralizer order, multiplicity); nonregular rows
# other than s=1 and the involution list (rational center order, multiplicity).
data = {
    3: {
        "torus": [(49,1),(56,7),(73,18),(104,19),(112,3),(169,5)],
        "A1": [(26,6),(28,10)], "3A1": [(4,1)], "A2": [(7,3),(13,6)]
    },
    5: {
        "torus": [(441,15),(496,15),(504,94),(601,150),(744,154),(756,34),(961,35)],
        "A1": [(124,46),(126,52)], "3A1": [(4,1),(6,2)], "A2": [(21,10),(31,15)]
    }
}

def order(q):
    return q**12*(q**8+q**4+1)*(q**6-1)*(q**2-1)

def unipotent(q):
    # Triality-stable orthogonal partitions in odd characteristic:
    # 1^8, 2^2 1^4, 3 2^2 1, 3^2 1^2, 5 3, 7 1.
    # Only 3^2 1^2 splits: two rational classes, with the two
    # twists of its rank-two torus and component group of order 2.
    return [order(q), q**12*(q**6-1), q**10*(q**2-1),
            2*q**8*(q*q+q+1), 2*q**8*(q*q-q+1), q**6, q**4]

Q = sp.symbols("q")
assert sp.cancel(sum(1/c for c in unipotent(Q)) - Q**24/order(Q)) == 0

def test(q, tab):
    G = order(q)
    rows = Counter()
    odd = Counter()
    def add(label, multiplicity, c):
        assert c > 0 and G % c == 0
        rows[c] += multiplicity
        if c % 2:
            odd[label] += F(multiplicity,c)

    for c,m in tab["torus"]:
        add("regular semisimple",m,c)
    for typ, f in [("A1",q),("3A1",q**3)]:
        for z,m in tab[typ]:
            c = z*f*(f*f-1)
            add(typ,m,c)
            add(typ,m,z*f)

    for z,m in tab["A2"]:
        eps = 1 if z == q*q+q+1 else -1
        assert z == q*q+eps*q+1
        c = z*q**3*(q*q-1)*(q**3-eps)
        # Identity, rank-one unipotent, regular unipotent of A2.
        sizes = (1, z*(q*q-1), q*(q*q-1)*(q**3-eps))
        assert sum(sizes) == q**6
        for size in sizes:
            assert c % size == 0
            add("mixed A2",m,c//size)

    # Involution centralizer: A1(q) times A1(q^3) up to central
    # isogeny. When both components are regular there are two classes.
    a,b = q*q-1,q**6-1
    c = q**4*a*b
    for mult,size in [(1,1),(1,a),(1,b),(2,a*b//2)]:
        add("involution semisimple part",mult,c//size)

    for c in unipotent(q):
        add("pure unipotent",1,c)

    mass = sum(F(m,c) for c,m in rows.items())
    assert mass == 1
    delta = sum(odd.values())
    D = delta*G
    assert D.denominator == 1
    print("q =", q, "|G| =", G, "#classes =", sum(rows.values()), "unrestricted mass =",mass)
    print("odd (centralizer order, multiplicity):", sorted((c,m) for c,m in rows.items() if c%2))
    print("odd subtotals:", {k:str(v) for k,v in odd.items()})
    print("delta =",delta,"D =",D,"325D - 89|G| =",325*D-89*G)

for q,tab in data.items():
    test(q,tab)
```
