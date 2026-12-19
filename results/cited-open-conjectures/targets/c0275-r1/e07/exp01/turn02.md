```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Positive resolution of Pappus, in homogeneous coordinates, then a
# negatively parallel copy of A. All computations below are over Z.
v = [(0,0,1),(1,0,1),(3,0,1),(0,1,1),(2,1,1),(7,1,1),
     (2,1,3),(21,3,10),(19,2,7)]
names = "ABCDEFXYZa"
def chi(i,j,k):
    if {i,j,k} == {6,7,8}:
        return (-1)**((i>j)+(i>k)+(j>k))
    (a,b,c),(d,e,f),(g,h,l) = v[i],v[j],v[k]
    x = a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g)
    return (x>0)-(x<0)

bases = [frozenset(B) for B in combinations(range(9),3) if chi(*B)]
bs = set(bases)
assert all(any((B-{i})|{j} in bs for j in C-B)
           for B in bases for C in bases for i in B-C)
for i in range(9):
    for a,b,c,d in combinations([j for j in range(9) if j!=i],4):
        signs = {chi(i,a,b)*chi(i,c,d), -chi(i,a,c)*chi(i,b,d),
                 chi(i,a,d)*chi(i,b,c)}-{0}
        assert signs in (set(),{-1,1})

n = len(names)
allbits = (1<<n)-1
coc = set()
for i,j in combinations(range(9),2):
    w = [chi(i,j,k) for k in range(9)]
    w.append(-w[0])
    p,m = (sum(1<<k for k,s in enumerate(w) if s==t) for t in (1,-1))
    coc.update(((p,m),(m,p)))
faces = {(0,0)}
todo = [(0,0)]
while todo:
    p,m = todo.pop()
    z = allbits^(p|m)
    for a,b in coc:
        f = (p|(z&a),m|(z&b))
        if f not in faces:
            faces.add(f)
            todo.append(f)
topes = sorted(p for p,m in faces if p|m==allbits)
flats = {allbits^(p|m) for p,m in faces}
def largest_face(q, bit):
    p=m=0
    for a,b in faces:
        if not ((a|b)&bit or a&~q or b&q):
            p |= a
            m |= b
    assert (p,m) in faces
    return (p,m)

# Construct V = (V at b_e=0) H_e. Opposite-side column coefficients
# of H_e are lambda[r,q] * b_{r xor q}; same-side block is identity.
# Check every coefficient of this equality as a multivariate polynomial,
# without assuming a formula for the determinant or for the support.
def label(mask):
    return "".join(names[k] for k in range(n) if mask>>k&1)
factors = Counter()
polynomial_checks = pair_checks = 0
for e in range(n):
    bit = 1<<e
    D = {q:largest_face(q,bit) for q in topes}
    G = nx.DiGraph()
    G.add_nodes_from(topes)
    for q in topes:
        other = sorted((p for p in topes if (p^q)&bit),
                       key=lambda p:(p^q).bit_count())
        lam = {}
        for r in other:
            sep = r^q
            c = 1-sum(h for s,h in lam.items() if not (s^q)&~sep)
            if c:
                lam[r] = c
                G.add_edge(q,r,c=c,sep=sep)
        for p in other:
            # Divide the (p,q) product entry by b_{p xor q}. The
            # residual monomial is the square of b_{(r xor q) \ (p xor q)}.
            coeff = Counter()
            for r,c in lam.items():
                coeff[(r^q)&~(p^q)] += c
            assert {k:h for k,h in coeff.items() if h} == {0:1}
            polynomial_checks += 1
    # Strong components give the diagonal blocks in a triangular ordering.
    for block in nx.strongly_connected_components(G):
        if len(block)==1:
            continue
        assert len(block)==2, (names[e],len(block))
        p,q = block
        J = p^q
        assert G[p][q]["c"]*G[q][p]["c"]==1
        assert D[p]==D[q] and J==allbits^(D[p][0]|D[p][1]) and J in flats
        pair_checks += 1
        # Telescope V by setting b_A, b_B, ... to zero in order.
        # This 2x2 diagonal block contributes 1 if an earlier weight
        # vanishes; otherwise its determinant is precisely 1-b_J^2.
        if not J&(bit-1):
            factors[J] += 1

print("topes, covectors, nonempty flats:",len(topes),len(faces),len(flats)-1)
print("exact opposite-side polynomial identities:",polynomial_checks)
print("antipodal diagonal pairs with verified covector zero set:",pair_checks)
print("multivariate determinant factors (J, exponent):",
      [(label(J),h) for J,h in sorted(factors.items(),key=lambda x:(x[0].bit_count(),x[0]))])
print("nonflat factors:",[label(J) for J in factors if J not in flats])
```
