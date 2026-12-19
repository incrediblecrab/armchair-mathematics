```python
from itertools import product
from math import comb, prod
from functools import lru_cache

# U coordinates: (w1-w3,w2-w3). Use classes 00,01,10,11 modulo 2.
cycles = [((0,), (1,), (2,)), ((0,1), (2,)), ((0,1,2),)]
sizes = (1,3,2)
chars = ((1,1,1), (1,-1,1), (2,0,-1))

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

@lru_cache(None)
def cube(r,j,s):
    even = 2*(r//2)+1
    counts = [0]*4
    for bits in product(range(2),repeat=len(cycles[j])):
        b = [0]*3
        f = 1
        for C,h in zip(cycles[j],bits):
            for i in C:
                b[i] = h
            if s == -1 and len(C)%2:
                f *= int(h == 0)  # cycle parameter forced to zero
            else:
                f *= 2*r+1-even if h else even
        counts[2*(b[0]^b[2])+(b[1]^b[2])] += f
    return counts

@lru_cache(None)
def plane(kind,n,j,v):
    if (j,v) == (0,1):
        # Pick on Delta or Hex: 2*area = boundary = 3 or 6.
        B = 3 if kind == 'T' else 6
        E = lambda q: 1+B*q*(q+1)//2
        other,rem = divmod(E(2*n)-E(n),3)
        assert not rem
        return (E(n),other,other,other)
    if j != 1:
        return (1,0,0,0)
    # For (12), primitive fixed directions b3 and b1-b2 both have class 11.
    lo,hi = ((-n,2*n) if kind == 'T' else
             (-2*n,2*n) if v == 1 else (-n,n))
    e = hi//2-(lo-1)//2
    return (e,0,0,hi-lo+1-e)

@lru_cache(None)
def denom(j,s,v,a):
    p = [1,-1]
    for sign in (s,v):
        for C in cycles[j]:
            l = len(C)
            p = conv(p,[1]+[0]*(l-1)+[-sign**l])
    # Remove the diagonal line from the second permutation representation.
    q = [p[0]]
    for x in p[1:-1]:
        q.append(x+v*q[-1])
    assert p[-1] == -v*q[-1]
    return conv(q,[1,-a]) if a else q

def evaluate(kind,H,k,A,last=22,show=False):
    vs = (1,) if kind=='T' else (1,-1)
    aa = (1,-1) if A else (0,)
    cs = list(product(vs,aa,range(3)))
    traces,counts = [],[]
    for v,a,j in cs:
        s = (-1 if j==1 else 1) if kind=='T' else v
        N = [sum(x*y for x,y in zip(cube(H*m,j,s),plane(kind,k*m,j,v))) *
             ((2*A*m+1) if a==1 else 1) for m in range(last+1)]
        traces.append(conv(denom(j,s,v,a),N)[:last+1])
        counts.append(N)
    rows = []
    for m in range(last+1):
        row = []
        for b,c,ch in product(range(len(vs)),range(len(aa)),chars):
            z = sum(sizes[j]*v**b*(a**c)*ch[j]*tr[m]
                    for (v,a,j),tr in zip(cs,traces))
            q,r = divmod(z,6*len(vs)*len(aa))
            assert r==0
            row.append(q)
        rows.append(row)
    if show:
        print(kind,H,k,A,'class order (plane sign,interval sign,S3 class)',cs)
        print('N at m=0..3:',list(zip(*counts))[:4])
        print('multiplicities by degree:',rows[:6+bool(A)])
    return rows

# Newton coefficients on the positive parameter grids. Cube counts have
# degree <=3 in H, plane counts <=2 in k, interval counts <=1 in A,
# on each fixed parity grid. Thus the finite differences below are exhaustive.
for kind,extended,start in [('T',False,1),('X',False,1),('X',True,1),
                            ('X',False,2),('X',True,2)]:
    bounds = (3 if kind=='T' else 0,2,1 if extended else 0)
    indices = list(product(*(range(n+1) for n in bounds)))
    grid = {}
    for h,k,a in indices:
        grid[h,k,a] = evaluate(kind,1+2*h,start+2*k,(1+a) if extended else 0,
                               show=(h,k,a)==(0,0,0) and start==1)
    d = 5+extended
    bad,tail = [],[]
    minima = [None]*(d+1)
    for I in indices:
        weights = [(J,(-1)**(sum(I)-sum(J))*prod(comb(i,j) for i,j in zip(I,J)))
                   for J in indices if all(j<=i for i,j in zip(I,J))]
        for m,row in enumerate(grid[0,0,0]):
            coeff = [sum(w*grid[J][m][r] for J,w in weights) for r in range(len(row))]
            if m<=d:
                if min(coeff)<0:
                    bad.append((I,m,coeff))
                if minima[m] is None or min(coeff)<minima[m]:
                    minima[m]=min(coeff)
            elif any(coeff):
                tail.append((I,m,coeff))
    print('Newton certificate',kind,'interval',extended,'k starts',start,
          'minima by degree',minima,'negative rows',len(bad),bad[:3],
          'nonzero tail rows',len(tail),tail[:3])
```
