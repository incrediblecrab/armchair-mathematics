```python
from math import comb
from fractions import Fraction

# Exact rank-five test for the dimension-two cone of turn 6.
# Keep the four complement-descent statistics separate to see whether
# nonadjacent missing descents can be strongly positively correlated.
def cone(q,n,lines,I):
    m,u,v=I-lines-n+1,lines-1,n-1
    z=m*q**7
    a=m*(q**4+q**3)+q**7*u
    b=m*(q**5+q**4+q)+q**7*v+u*(q**5+q**4)
    c=m*(q**6+q**5+q**3)+q**3*u+v*(q**6+q**5)
    d=m*(q**2+q)+q**6+q**5+u*(q**6+q**5+q**2+q)+v*(q**4+q**3)
    return z,a,b,c,d
best=(0,None)
for q in [2,3,7,31,127,257,65537]:
    # Steiner line designs, including formal ones, and the rank-three near-pencil.
    for lsize in set([2,3,4,7,q,max(2,q-1),q+1,q+2,2*q]):
        for n in [lsize+1,2*lsize,lsize**2-lsize+1,lsize**2,lsize**3,lsize**5]:
            lines=Fraction(n*(n-1),lsize*(lsize-1))
            for z,a,b,c,d in [cone(q,n,lines,lsize*lines),cone(q,n,n,3*(n-1))]:
                ratio=Fraction(4*d*z,(a+b+c)**2)
                if ratio>best[0]:best=ratio,(q,lsize,n)
print("largest 4*g0*g2/g1^2:",float(best[0]),best[1],"strictly below 1:",best[0]<1)
# Verify a different structural approach: in a rank-r paving matroid the
# hyperplanes partition the (r-1)-subsets; use this to get positive
# interlacing weights. Test some designs, including nonuniform ones.
for r,n,hs in [(3,7,[3]*7),(4,8,[4]*14),(5,6,[5]+[4]*10),(5,7,[5]+[4]*30)]:
    assert sum(comb(h,r-1) for h in hs)==comb(n,r-1)
    w=[sum(comb(h-1-k,r-2-k) for h in hs)-comb(n-1-k,r-2-k) for k in range(r-1)]
    print("paving",r,n,"hyperplane sizes",dict(__import__('collections').Counter(hs)),"weights",w)
```
