```python
from itertools import product, combinations_with_replacement
from collections import defaultdict
import sympy as sp

# Check whether the 100-point threshold and the 112-point near miss are
# attained on the reported surface, including its ambient projective boundary.
p = 101
A = ((0,0),(1,0),(0,1),(0,2),(3,1))
fibers = defaultdict(list)
for I in combinations_with_replacement(range(5), 4):
    fibers[tuple(sum(A[i][j] for i in I) for j in (0,1))].append(I)
D = sorted(fibers)
omega = sorted((a for a in product(range(5), repeat=5)
                if sum(a) == 4 and 4 not in a[1:4]), reverse=True)
t = sp.symbols("t")
T = sp.Poly(t, t, modulus=p)
x0,x1,x2,x3,x4 = X = sp.symbols("x0:5")
q = x0*x3-x2**2
b = x0**3*x4-x1**3*x2
c = x0**2*x2*x4-x1**3*x3
F = x0**4+x2**4+x4**4

def pull(f):
    a = defaultdict(int)
    for I,n in sp.Poly(f,*X,modulus=p).terms():
        assert sum(I) == 4
        e = tuple(sum(i*v[j] for i,v in zip(I,A)) for j in (0,1))
        a[e] = (a[e]+int(n)) % p
    return {e:n for e,n in a.items() if n}

def shifts(P):
    x,y = next(iter(P))
    return sorted((u-x,v-y) for u,v in D
                  if all((u-x+i,v-y+j) in fibers for i,j in P))

def rank(rows):
    piv = {}
    for row in rows:
        a = {i:x % p for i,x in enumerate(row) if x % p}
        while a:
            j = min(a)
            if j not in piv:
                inv = pow(a[j],-1,p)
                piv[j] = {i:x*inv % p for i,x in a.items()}
                break
            v = a[j]
            for i,x in piv[j].items():
                n = (a.get(i,0)-v*x) % p
                if n:
                    a[i] = n
                else:
                    a.pop(i,None)
    return len(piv)

assert not any(map(pull,(q**2,x0**2*q,b,c)))
print("quartic monomials, |D|, collision kernel:",
      sum(map(len,fibers.values())), len(D), 70-len(D))
for k in (7,8):
    G = x0**4+3*x1**4+(2*x2*x3**3 if k == 7 else 2*x3**4)
    J = x0**3*x2+2*x3**4+3*x0**2*x1*x4 if k == 7 else c
    lifts = (F,G,J) if k == 7 else (F,G)
    f,g = pull(F),pull(G)
    assert f == {(0,0):1,(0,4):1,(12,4):1}
    assert g == {(0,0):1,(0,k):2,(4,0):3}
    if k == 7:
        assert pull(J) == {(i,j+1):v for (i,j),v in g.items()}
    fp,gp = shifts(f),shifts(g)
    rk = rank([[pull(L).get(e,0) for e in D] for L in lifts])
    assert rk == len(fp)+len(gp)
    r = 70-len(D)+rk
    a = omega[r-4]
    predicted = sum(a[i]*4**(3-i) for i in range(4))

    # Modulo x0 the four quartics have no projective zero iff the homogeneous
    # quotient in x1,...,x4 has dimension zero.
    gb = sp.groebner([z.subs(x0,0) for z in (q**2,F,G,J)],
                     *X[1:], modulus=p, order="grevlex")
    assert gb.is_zero_dimensional
    pure = sorted((i,m[i]) for h in gb.polys
                  for m in [h.LM(order=gb.order).exponents]
                  for i in range(4) if m[i] and sum(m)==m[i])

    # In x0=1, x0^2*q and b force the graph. G gives s^4=S(t).
    # F then gives E(t)=0 without division by t or any nonconstant.
    S = -(1+2*T**k)*pow(3,-1,p)
    E = (1+T**4+T**4*S**3).monic()
    dg = tuple(E.gcd(z).degree() for z in (E.diff(),T,S))
    assert dg == (0,0,0)
    n = 4*E.degree()
    # Full evaluation rank in F101[t,s]/(E,s^4-S), free on 1,s,s²,s³.
    blocks = defaultdict(list)
    for i,j in D:
        h = (T**j*S**(i//4)).rem(E)
        blocks[i%4].append([int(h.nth(z)) for z in range(E.degree())])
    ranks = [rank(blocks[i]) for i in range(4)]
    print("k, f shifts, g shifts, translate preimage dim:",k,fp,gp,r)
    print("tuple, H', deg E, gcd degrees (E',t,S), reduced points:",
          a,predicted,E.degree(),dg,n)
    print("infinity initial ideal pure powers (0=x1), four regular quartics:",
          pure, (q**2,F,G,J))
    print("full evaluation ranks by s residue, full quartic kernel dimension:",
          ranks,70-sum(ranks))
```
