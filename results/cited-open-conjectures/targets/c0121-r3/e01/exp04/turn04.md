```python
from functools import cache
from collections import Counter
from math import comb, gcd
from functools import reduce
import sympy as sp

a,b,c,d,e,f,h = X = sp.symbols("a b c d e f h")
T = dict(zip([(0,2),(2,4),(0,4),(5,7),(7,9),(5,9),(0,5)], X))

def cross(i,j,u,v):
    return i<u<j<v or u<i<v<j

@cache
def p(i,j):
    if i>j:
        return p(j,i)
    if j-i in (1,9):
        return sp.Integer(1)
    if (i,j) in T:
        return T[i,j]
    u,v = next((u,v) for u,v in T if cross(i,j,u,v))
    return sp.cancel((p(i,u)*p(j,v)+p(i,v)*p(j,u))/T[u,v])

# Rebuild from Ptolemy, without the marked-split formula.
U = sp.cancel(p(1,8)*h*a*c*e*f)
V = sp.cancel(p(3,6)*h*b*c*d*f)
assert U.is_polynomial(*X) and V.is_polynomial(*X)
print("Cleared p18:", U)
print("Cleared p36:", V)
# E=-r selects precisely the constant coefficient in e of U**r V.
U0,V0 = U.subs(e,0),V.subs(e,0)
assert sp.expand(U0-(d+f)*(a*c*f+a+h*b+h*c)) == 0
print("e=0 factors:", sp.factor(U0), ";", V0)

def extract(r, off):
    A,B,C,D,E,F = off
    assert E == -r
    target = (A+r,B+1,C+r+1,D+1,F+r+1)
    pieces = {}
    for (ia,ib,ic,id_,if_,ih),coef in sp.Poly(V0,a,b,c,d,f,h).terms():
        # Enumerate (d+f)^r and the multinomial of (acf+a+hb+hc)^r.
        row=Counter()
        for nd in range(r+1):
            if nd+id_ != target[3]:
                continue
            for n_acf in range(r+1):
                for n_a in range(r-n_acf+1):
                    for n_hb in range(r-n_acf-n_a+1):
                        n_hc=r-n_acf-n_a-n_hb
                        exp=(n_acf+n_a+ia,n_hb+ib,n_acf+n_hc+ic,
                             nd+id_,r-nd+n_acf+if_)
                        if exp == target:
                            q=n_hb+n_hc+ih-(r+1)
                            row[q] += (int(coef)*comb(r,nd)*comb(r,n_acf)
                                       *comb(r-n_acf,n_a)*comb(r-n_acf-n_a,n_hb))
        if row:
            term=a**ia*b**ib*c**ic*d**id_*f**if_*h**ih
            pieces[str(term)] = dict(row)
    total=Counter()
    for row in pieces.values():
        total.update(row)
    return dict(sorted(total.items())), pieces

for r,off,expected in [
    (15,(-7,6,-7,0,-15,7),(3,10,35)),
    (19,(-10,6,-7,2,-19,6),(120,116,119)),
    (39,(-19,14,-15,4,-39,15),(3,2,3))]:
    total,pieces=extract(r,off)
    g=reduce(gcd,total.values())
    assert tuple(x//g for x in total.values())==expected
    print("r",r,"off",off,"actual slice",total,"gcd",g)
    print("contributions by term of cleared p36 at e=0:",pieces)

Tgood=[(1,3),(1,6),(1,7),(1,8),(1,9),(3,5),(3,6)]
assert len(set(Tgood))==7 and all(1<j-i<9 for i,j in Tgood)
assert not any(cross(i,j,u,v) for i,j in Tgood for u,v in Tgood)
print("comparison triangulation:",Tgood)
```
