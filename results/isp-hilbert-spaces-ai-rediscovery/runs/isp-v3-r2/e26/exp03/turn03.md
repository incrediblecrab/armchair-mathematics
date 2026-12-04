```python
from fractions import Fraction as F
from math import sqrt

def bond(j):
    q, level = j+1, 1
    while q % 3 == 0:
        q //= 3
        level *= 3
    return F(1 if q % 3 == 1 else -1, 2**level)

# d=3h. Split into three consecutive h-site blocks, not residue classes.
# The ONLY off-block bonds are +2^-h (0->1) and -2^-h (1->2).
# Test X=|0><2| tensor V, V=p(W_h). Then [X,W_d] has two rank-one
# blocks in distinct block rows AND columns, hence trace norm exactly
# 2^-h (||V e_0|| + ||V* e_{h-1}||). Reflection of the signed weights
# gives equal endpoint norms. Write V=sum c_k W_h^k / b_k; both norms
# equal ||c||_2. This optimizes over ALL polynomial tests in this corner.
for h in (3, 9, 27, 81, 243):
    L = (h+1)//2   # cardinality of each maximally pinned support in d=3h
    b = [F(1)]
    for j in range(h-1):
        b.append(b[-1]*bond(j))
    assert all(abs(b[-1]/b[h-1-k]) == abs(b[k]) for k in range(h))
    assert bond(h-1) == F(1,2**h) and bond(2*h-1) == -bond(h-1)

    # In the top block u is flat on residue 1; in the bottom block v is
    # flat on residue 0. Both amplitudes are 1/sqrt(L).
    t = [F(0)]*h
    for k in range(2,h,3):
        t[k] = sum((b[j+k]/(b[j]*b[k]*L) for j in range(1,h-k,3)), F(0))
    if h >= 9:
        # In the fifth moment, consecutive deeper carries cancel in pairs;
        # each full nine-site group contributes -1/512 before normalization.
        assert t[5]*b[5] == -F(h,9*512*L)
        fifth = 2**(h-1)*abs(t[5])
        assert fifth == F(2**h*h,36*(h+1))
    # By trace duality, ||B||^2 >= 2^(2h-2) sum_k |t_k|^2, exactly.
    sq = 2**(2*h-2)*sum(a*a for a in t)
    print("d =",3*h,"nonzero polynomial tests =",sum(bool(a) for a in t),
          "optimal corner lower bound =",sqrt(float(sq)),
          "exact squared bound =" if h<=27 else "",sq if h<=27 else "")

# A distinct pin regime: localized e_1 e_0* attains the global minimum
# ||B||=1 at EVERY depth. B=-I+2 e_0 e_0*, including the zero wrap.
# Its common normalized pin is 1/sqrt(d/3), so this gives the exact
# optimum for the SAME lower pin 1/3 at d=3,9,27 but not uniform pins
# as d->infinity.
for d in (3,9,27):
    diag = [1]+[-1]*(d-1)
    assert [bond(j)*(diag[j]-diag[j+1]) for j in range(d-1)] == [1]+[0]*(d-2)
    print("d =",d,"optimal norm at common pin >= 1/3: 1; actual pin^2 =",F(3,d))
```
