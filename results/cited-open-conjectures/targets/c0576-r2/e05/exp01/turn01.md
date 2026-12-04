```python
from itertools import combinations, product
from collections import Counter
import numpy as np

labels = "abcdefxyz"
E = (1 << len(labels)) - 1
def mask(s):
    return sum(1 << labels.index(c) for c in s)
def name(S):
    return "".join(c for i, c in enumerate(labels) if S >> i & 1) or "empty"
J = mask("abcdef")
lines = [mask(s) for s in "abc def aex bdx afy cdy bfz cez".split()]
Hs = [E ^ L for L in lines]
Is = sorted({F & G for F, G in combinations(Hs, 2) if (F & G).bit_count() == 4})
P = np.array(list(product(range(6), range(6), range(-2,7), range(-6,3),
                          (1,2), range(4))), dtype=np.int64)
u,v,b,s,w,t = P.T
def coeff(F):  # z(F), in parameter order u,v,b,s,w,t
    inside = lambda S: int((F & S) == S)
    j = inside(J)
    return (sum(inside(J ^ (1 << i)) for i in range(3))-3*j,
            sum(inside(J ^ (1 << i)) for i in range(3,6))-3*j,
            j, sum(map(inside,Hs)), sum(map(inside,Is)), int(F == E))
def C(x,k):
    y = 1
    for i in range(k):
        y = y*(x-i)
    from math import factorial
    return y//factorial(k)

def lattice(relaxed):
    forbidden = set(lines + ([] if relaxed else [E ^ J]))
    def rank(S):
        T = E ^ S
        return S.bit_count() - 3 + min(3,T.bit_count()) - int(T in forbidden)
    R = list(map(rank,range(E+1)))
    flats = [F for F in range(E+1) if all(R[F|1<<i] > R[F]
             for i in range(9) if not (F>>i&1))]
    return R, flats

def scores(relaxed):
    R,flats = lattice(relaxed)
    assert all(R[I] == 4 and I in flats for I in Is)
    assert all(R[F] >= 5 for F in Hs+[J]+[J^(1<<i) for i in range(6)])
    a = P @ coeff(E)
    # First exclude four copies at one rank-four flat, including any fifth
    # choice. The remaining bad degree-five selections span a unique hyperplane.
    bad4 = lambda x: C(w,5) + (x-w)*C(w,4)
    bad4ord = lambda x: w**5 + 5*(x-w)*w**4
    Q = C(a-1,5) + len(Is)*(C(w,4)-bad4(a))
    V = a**5 - len(Is)*bad4ord(a)
    types = Counter((coeff(F),sum(F&I == I for I in Is))
                    for F in flats if R[F]==5)
    for (row,nI),multiplicity in types.items():
        z = P @ row
        Q -= multiplicity*(C(z,5)-nI*bad4(z))
        V -= multiplicity*(z**5-nI*bad4ord(z))
    return V,Q

V,Q = scores(True)
V0,Q0 = scores(False)
assert np.array_equal(V-V0,b**5-3*u**5-3*v**5)
assert np.array_equal(Q-Q0,C(b,5)-3*C(u,5)-3*C(v,5))

R,flats = lattice(True)
zrow = {F:np.array(coeff(F)) for F in flats}
cuts = {}
for A in flats:
    for B in flats:
        if A&B != A or R[B]-R[A] != 2:
            continue
        mid = [U for U in flats if R[U]==R[A]+1 and A&U==A and U&B==U]
        row = tuple(zrow[B]+(len(mid)-1)*zrow[A]-sum(zrow[U] for U in mid))
        if any(row):
            cuts.setdefault(row,(A,B))
allok = np.ones(len(P),dtype=bool)
bigneg = (V>0)&(Q<0)
print("four-element supports",len(Is),"; grid",len(P),"; positive volume",int((V>0).sum()),
      "; negative Q",int((Q<0).sum()),"; both",int(bigneg.sum()))
print("jump checks: both identities exact on entire grid; signal",
      sorted(set(zip((V-V0)[(u==5)&(v==5)&(b==0)].tolist(),
                     (Q-Q0)[(u==5)&(v==5)&(b==0)].tolist()))))
for row,(A,B) in cuts.items():
    ok = P @ row >= 0
    before = int((bigneg&allok).sum())
    allok &= ok
    after = int((bigneg&allok).sum())
    if after < before:
        print("cut",name(A),name(B),tuple(map(int,row)),before,"->",after)
print("rank-two survivors: grid",int(allok.sum()),"positive volume",int((allok&(V>0)).sum()),
      "big-negative",int((allok&bigneg).sum()))
def examples(sel):
    ids=np.flatnonzero(sel)
    return [(P[i].tolist(),int(V[i]),int(Q[i])) for i in
            sorted(ids,key=lambda i:(Q[i],V[i],i))[:5]]
print("lowest absolute relaxed Q at positive volume after cuts:",examples(allok&(V>0)))
print("signal at positive volume before cuts:",examples((u==5)&(v==5)&(b==0)&(V>0)))
```
