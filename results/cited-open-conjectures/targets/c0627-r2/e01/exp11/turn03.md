```python
from itertools import product
from math import gcd
from collections import Counter
import sympy as sp

# Private cycle from turn 2: try a single rule for all words and all m.
# Take s_i=q-1, F_i=0, y_i=2, h_i=c_(i+1)-1, x_i=q-1-h_i.
Q, c, cn = sp.symbols("Q c cn", integer=True)
h, prev_h = cn-1, c-1
x = Q-1-h
size = sp.expand(Q-1+x+2+h)
shared = sp.expand(c*(Q-1)+x+h+2+prev_h)
assert size == 2*Q and sp.expand(shared-(c+1)*Q) == 0
print("private certificate: size per site =", size, "; shared sum at i =", shared,
      "; private sum = 0", flush=True)

# For the split family, use SMALLER caps so every witness lifts by
# multiplying its counts by q/p for all q=3^n divisible by p.
def pair_survey(p):
    caps = (p-1,(p-1)//2,(p-1)//2)
    units = [u for u in range(p) if gcd(u,p)==1]
    columns = list(product(range(p),repeat=2))
    def canonical(z):
        return min(tuple(u*v%p for v in z) for u in units)
    def basis(L,R):
        return gcd(L[0]*R[1]-L[1]*R[0],p)==1
    canon = [z for z in columns if z==canonical(z)]
    allframes = [(L,R) for L,R in product(columns,repeat=2) if basis(L,R)]
    # Independently scale each of the 3 coordinates of a two-site chain.
    # Normalize both columns of the first frame and the last of the second.
    first = [(L,R) for L,R in product(canon,repeat=2) if basis(L,R)]
    second = [(L,R) for L,R in product(columns,canon) if basis(L,R)]
    assert len(first)*len(second)*len(units)**3 == len(allframes)**2
    triples = [(x+2*h,y+h,x+y+h) for x,y,h in
               product(*(range(v+1) for v in caps))]
    stride = 2*p+1
    def masks(frame, reverse):
        L,R = frame
        A = [0]*p
        for X,Y,d in triples:
            a = -(L[0]*X+L[1]*Y)%p
            b = (R[0]*X+R[1]*Y)%p
            if reverse:
                A[b] |= 1 << (stride*a+2*p-d)
            else:
                A[a] |= 1 << (stride*b+d)
        return A
    F = [(z,masks(z,False)) for z in first]
    S = [(z,masks(z,True)) for z in second]
    sizes = Counter()
    rowsets, colsets, row0, col0 = set(),set(),set(),set()
    minimum = p*p+1
    for z,A in F:
        for zz,B in S:
            rows = [0]*p
            cols = [0]*p
            for i,ai in enumerate(A):
                for j,bj in enumerate(B):
                    if ai & bj:  # Same intermediate boundary; degrees sum to 2p.
                        rows[i] |= 1<<j
                        cols[j] |= 1<<i
            n = sum(v.bit_count() for v in rows)
            sizes[n] += 1
            if n < minimum:
                minimum,example = n,(z,zz,tuple(rows))
            rowsets.update(rows)
            colsets.update(cols)
            row0.add(rows[0])
            col0.add(cols[0])
    def saturate(ss):
        return {sum(1<<(u*j%p) for j in range(p) if mask>>j&1)
                for mask in ss for u in units}
    def minmeet(aa,bb):
        return min((a&b).bit_count() for a in saturate(aa) for b in saturate(bb))
    print("p,caps,frames,normalized pairs:",p,caps,len(allframes),sum(sizes.values()))
    print("two-site degree-2p endpoint support: min,max,example at min:",
          minimum,max(sizes),example)
    print("min row size, col size:",min(map(int.bit_count,rowsets)),min(map(int.bit_count,colsets)))
    print("four-site min number of middle residues via two degree-2p pairs,",
          "0->0:",minmeet(row0,col0),"arbitrary endpoints:",minmeet(rowsets,colsets))
    print("four-cycle lower bound on matching endpoint pairs by cardinality:",
          max(0,2*minimum-p*p),flush=True)

pair_survey(3)
pair_survey(9)
```
