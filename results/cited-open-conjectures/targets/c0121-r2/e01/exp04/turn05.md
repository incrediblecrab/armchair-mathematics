```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, factorial

# Falling-factorial basis in six variables (A,J,E,G,Y,Z):
# the four color counts, then marked and unmarked non-x counts.
# Treat Y,Z as independent even though the actual slices have Y+Z=J+E+G.
def row(p):
    s = 2-p
    masks = [(0,1)]*p + [(0,1,2,3)]*p + [(0,1,2)]*s + [(1,)]*s
    r = Counter()
    for seq in product(*masks):
        colors = tuple(seq.count(i) for i in range(4))
        ell = sum(i != 0 for i in seq[p:2*p])
        # Choose marks on two distinguished non-x positions: ell must
        # be marked, s unmarked, and the remaining positions are free.
        free = 2-ell-s
        for t in range(free+1):
            marked = ell+t
            r[colors+(marked,2-marked)] += comb(free,t)
    return r

@lru_cache(None)
def one_product(p,q):
    return tuple((p+q-h,comb(p,h)*comb(q,h)*factorial(h))
                 for h in range(min(p,q)+1))

def add_product(out,left,right,sign):
    for x,c in left.items():
        for y,d in right.items():
            for seq in product(*(one_product(i,j) for i,j in zip(x,y))):
                coeff = sign*c*d
                for _,v in seq:
                    coeff *= v
                out[tuple(i for i,_ in seq)] += coeff

r0,r1,r2 = row(2), row(1), row(0)
diff = Counter()
add_product(diff,r1,r1,1)
add_product(diff,r0,r2,-1)
pos = [c for c in diff.values() if c>0]
neg = [(k,c) for k,c in diff.items() if c<0]
print("row sizes:", *(len(r) for r in (r0,r1,r2)))
print("r1^2-r0*r2 in independent falling basis: positive count, negative count,",
      "min positive, sum positive:",len(pos),len(neg),min(pos),sum(pos))
print("first negative coefficients:",neg[:3])

# Independently verify the sharpness sequence directly from the numerator:
# A=0, k=0 => only bare slots, so the three y-polynomials reduce to
# y^2(1+y)^(m+2), 4y(1+y)^(m+2), and (1+y)^(m+2).
from fractions import Fraction
for t in (0,1,2,4,8,16,50):
    h = (comb(2*t+2,t),4*comb(2*t+2,t+1),comb(2*t+2,t+2))
    margin = Fraction(h[1]**2,h[0]*h[2])
    assert margin == 16*Fraction(t+2,t+1)**2
    print("m =",2*t,"balanced slice ratio =",margin)
```
