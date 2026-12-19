```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

# Order: p03, p36, p06, p02, p35, p68, p69.
x,y,z,u,v,w,t = sp.symbols("x y z u v w t")
p13, p46, p08 = (1+x)/u, (1+y)/v, (z+w)/t
p04, p38, p16 = (x*p46+z)/y, (y*p08+x*w)/z, (y+z*p13)/x
pt = ((1+p04*p13)/x, (w+p38*p46)/y, (w+p08*p16)/z)
A, B, C = z*p13/y, x*p46/z, y*p08/(x*w)
fact = ((1+A+A*B)/x, w*(1+B+B*C)/y, w*(1+C+C*A)/z)
assert all(sp.cancel(f-g) == 0 for f,g in zip(pt,fact))

# H[i,j,k] is the coefficient of A^i B^j C^k before substitution.
@cache
def H(a,b,c):
    if not (a or b or c):
        return {(0,0,0): 1}
    if c:
        prev, moves = H(a,b,c-1), ((0,0,1),(1,0,1))
    elif b:
        prev, moves = H(a,b-1,c), ((0,1,0),(0,1,1))
    else:
        prev, moves = H(a-1,b,c), ((1,0,0),(1,1,0))
    out = defaultdict(int, prev)
    for (i,j,k),h in prev.items():
        for I,J,K in moves:
            out[i+I,j+J,k+K] += h
    return dict(out)

# At fixed (i,j,k), the Laurent polynomial layer is exactly
# H*x^(j-k-a)*y^(k-i-b)*z^(i-j-c)*w^(b+c-k)
#    *(1+x)^i*(1+y)^j*(z+w)^k / (u^i*v^j*t^k).
# Consequently x and y rows are scaled binomials. The invariant
# exp(z)+exp(w)+exp(u)-exp(v)=b forces singleton rows in z,w,u,v.
bins = [tuple(comb(n,r) for r in range(n+1)) for n in range(13)]
for row in bins:
    assert all(C*C > L*R for L,C,R in zip(row,row[1:],row[2:]))
    mode = row.index(max(row))
    assert list(row[:mode+1]) == sorted(row[:mode+1])
    assert list(row[mode:]) == sorted(row[mode:],reverse=True)

rows, triples = [0]*3, [0]*3  # x, y, t
monomials = cases = equal = 0
best = (0,1,None)
for degree in range(3,13):
    degbest = (0,1,None)
    for a in range(1,degree-1):
        for b in range(1,degree-a):
            c = degree-a-b
            cases += 1
            by_ij = defaultdict(list)
            for (i,j,k),h in H(a,b,c).items():
                by_ij[i,j].append((k,h))
                mult_x, mult_y = (j+1)*(k+1), (i+1)*(k+1)
                rows[0] += mult_x
                rows[1] += mult_y
                triples[0] += mult_x*max(i-1,0)
                triples[1] += mult_y*max(j-1,0)
                monomials += (i+1)*mult_x
            for (i,j),layer in by_ij.items():
                fibers = defaultdict(list)
                for k,h in sorted(layer):
                    for r,cr in enumerate(bins[i]):
                        X = j-k-a+r
                        for d,cd in enumerate(bins[j]):
                            Y = k-i-b+d
                            scale = h*cr*cd
                            for s,cs in enumerate(bins[k]):
                                fibers[X,Y,s].append((k,scale*cs))
                for (X,Y,s),fiber in fibers.items():
                    rows[2] += 1
                    lo,hi = fiber[0][0],fiber[-1][0]
                    vals = [0]*(hi-lo+1)
                    for k,h in fiber:
                        vals[k-lo] = h
                    desc = False
                    fixed = (X,Y,i-j-c+s,-i,-j,b+c-s)
                    for L,R in zip(vals,vals[1:]):
                        if desc and L<R:
                            print("UNIMODALITY HIT", (a,b,c), "p69", fixed,
                                  "starting k",-(-lo),"q=-k",vals)
                            raise SystemExit
                        desc |= L>R
                    for k,(L,m,R) in enumerate(zip(vals,vals[1:],vals[2:]),lo+1):
                        num,den = L*R,m*m
                        if num>den:
                            print("LC HIT",(a,b,c),"p69",fixed,
                                  "center q",-k,"in increasing q",(R,m,L))
                            raise SystemExit
                        if num:
                            triples[2] += 1
                            equal += num==den
                            if num*degbest[1] > degbest[0]*den:
                                degbest = (num,den,((a,b,c),fixed,-k,(R,m,L)))
    if degbest[0]*best[1] > best[0]*degbest[1]:
        best = degbest
    print("degree",degree,"max LR/C^2 in p69",Fraction(*degbest[:2]),flush=True)
print("bounded cases",cases,"support points summed across cases",monomials)
print("nonempty rows (p03,p36,p69)",rows,"positive-flank triples",triples,
      "equalities in p69",equal)
print("overall p69 maximum",Fraction(*best[:2]),"witness",best[2])
```
