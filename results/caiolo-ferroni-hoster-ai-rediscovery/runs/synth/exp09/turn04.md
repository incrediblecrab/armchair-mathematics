```python
from math import comb, factorial
from fractions import Fraction
from itertools import permutations
from time import monotonic

# Covers the 75-vertex tree endpoint whenever the four marked vertices
# induce a subtree: every F9 modification is a rank-three matroid N
# on that subtree's span, in direct sum with 71 unchanged coloops.
# Compute the linear map Psi_N -> H*_(N + 71 coloops) on all four words.
def sector(h, sigma):
    r = h+3
    W = 4+(factorial(r)*2**r).bit_length()
    X = 1 << W
    U = {}
    for d in range(r+1):
        for i in range(4):
            a = d-(3-i)
            if not 0 <= a <= h:
                continue
            def increasing(j):
                return all(sigma[b] < sigma[b+1] for b in range(i,j-1))
            # For a prescribed flag, labels in each rank gap must increase.
            # The low labels in a gap are a consecutive segment of sigma;
            # the chosen high labels follow them in their unique sorted order.
            V = [0]*d
            for j in range(i,4):
                if not increasing(j):
                    break
                for b in range(a+1):
                    e = b+3-j
                    if e < d:
                        V[e] += comb(a,b)*U[j,b]
            v = sum((x << (W*(d-e+1)))-x for e,x in enumerate(V))
            U[i,a] = (X**d if increasing(3) else 0)-v//(X-1)
    val = (-1)**r*U[0,h]
    c = [(val >> (W*i)) & (X-1) for i in range(r)]
    assert val >> (W*r) == 0 and c == c[::-1]
    return c

def lin(w,cs):
    return [sum(a*b for a,b in zip(w,col)) for col in zip(*cs)]

def gamma(c):
    d=len(c)-1
    g=[]
    for i in range(d//2+1):
        g.append(c[i]-sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)))
    return g

def eulerian(r):
    c=[1]
    for n in range(2,r+1):
        c=[(k+1)*(c[k] if k<len(c) else 0)+(n-k)*(c[k-1] if k else 0)
           for k in range(n)]
    return c

def sign(g,p,q):
    a,b=g[-1],1
    for v in reversed(g[:-1]):
        b*=q
        a=b*v-p*a
    return (a>0)-(a<0)

def gaps(gs):
    out=[Fraction(0)]
    assert all(g[0]>0 for g in gs)
    want=-1
    for e in range(-130,21):
        for i in range(32,64):
            p,q=i<<max(0,e),32<<max(0,-e)
            if all(sign(g,p,q)==want for g in gs):
                out.append(Fraction(p,q))
                want=-want
    return out

# A rank-three simple matroid can be built from B3 by inserting points.
# With ell old lines of the contraction (i.e. ell lines through the new
# point in the extension), s of them new two-point lines, Thm 6.2 gives
# Delta Psi = ba + (ell-1)bb + s ab. Here ell>=2, 0<=s<=ell.
# Normalizing by ell-1 gives coefficients (ba,ab) in the quadrilateral
# 0<=u<=1, 0<=v<=1+u. Use its four vertices, plus the starting B3.
rays=[(1,2,2,1),(0,0,0,1),(0,1,0,1),(0,0,1,1),(0,2,1,1)]
start=monotonic()
for h in (0,4,71):
    words=[sector(h,w) for w in ((0,1,2),(0,2,1),(1,0,2),(2,1,0))]
    assert lin(rays[0],words)==eulerian(h+3)
    gs=[gamma(lin(w,words)) for w in rays]
    S=gaps(gs)
    print("coloops",h,"common sign changes",len(S)-1,"degree",len(gs[0])-1,
          "gamma constant terms",[g[0] for g in gs],flush=True)
    if h==4:
        print("rank 7 universal gamma rays",gs,flush=True)
    if h==71:
        print("all five leading gamma coefficients",[g[-1] for g in gs],flush=True)
        print("rational evaluation points -t, t =",[str(q) for q in S],flush=True)
        if len(S)!=len(gs[0]):
            print("sign gaps individually",[len(gaps([g]))-1 for g in gs],flush=True)
print("seconds",round(monotonic()-start,2))
```
