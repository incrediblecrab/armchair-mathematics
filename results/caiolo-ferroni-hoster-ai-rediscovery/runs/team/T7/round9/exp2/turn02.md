```python
from math import comb
from fractions import Fraction

def gamma(H):
    R = H[:]
    d = len(R)-1
    G = []
    for k in range(d//2+1):
        a = R[k]
        G.append(a)
        for j in range(d-2*k+1):
            R[k+j] -= a*comb(d-2*k,j)
    assert not any(R)
    return G

def single(n,s):
    def rank(a,b):
        return min(3,min(2,a)+b)
    states = []
    for i in range(s+1):
        for j in range(n-s+1):
            a,b = s-i,n-s-j
            u = rank(a,b)
            if (a and rank(a-1,b)<u) or (b and rank(a,b-1)<u):
                continue
            r = i+j+u-3
            F = [int(i+j==0)]+[0]*r
            for p,q,v,P in states:
                if p<=i and q<=j:
                    d = r-v
                    z = (-1)**(d+1)*comb(i,p)*comb(j,q)
                    for k,c in enumerate(P):
                        for l in range(d+1):
                            F[k+l] += z*c
            states.append((i,j,r,F))
    r = n-3
    H = [0]*(r+1)
    for i,j,v,P in states:
        d = r-v
        z = (-1)**d*comb(s,i)*comb(n-s,j)
        for k,c in enumerate(P):
            H[k+d] += z*c
    assert H.pop()==0
    return gamma(H)

def lower(base,deltas,cost,budget):
    dp = [0]*(budget+1)
    for c,w in zip(cost,deltas):
        if w<0:
            for k in range(c,budget+1):
                dp[k] = min(dp[k],dp[k-c]+w)
    return base+dp[-1]

def variations(a):
    s = [x>0 for x in a if x]
    return sum(i!=j for i,j in zip(s,s[1:]))

grid = sorted({Fraction(a,b) for a in range(1,17) for b in range(1,65)}
              | {Fraction(1,b) for b in range(1,1025)}
              | {Fraction(a) for a in range(1,65)},
              key=lambda q:(q.numerator+q.denominator,q))
for n in range(10,17):
    U = single(n,0)
    m = len(U)-1
    sizes = range(3,n-1)
    D = [[a-b for a,b in zip(single(n,s),U)] for s in sizes]
    cost = [comb(s,2) for s in sizes]
    budget = comb(n,2)
    cuts = {}
    endpoints = [lower(U[i],[p[i] for p in D],cost,budget) for i in (0,-1)]
    for q in grid:
        a,b = q.numerator,q.denominator
        sh = [sum(comb(i,k)*U[i]*(-a)**(i-k)*b**(m-i)
                  for i in range(k,m+1)) for k in range(m+1)]
        j = variations(sh)  # # roots of real-rooted U to the right of -q.
        if not sh[0] or not 0<j<m or j in cuts:
            continue
        w = [(-1)**j*(-a)**i*b**(m-i) for i in range(m+1)]
        lb = lower((-1)**j*sh[0],[sum(x*y for x,y in zip(p,w)) for p in D],
                   cost,budget)
        if lb>0:
            cuts[j] = (q,lb)
            if len(cuts)==m-1:
                break
    ordered = [cuts[j] for j in sorted(cuts)]
    assert all(v[0]<w[0] for v,w in zip(ordered,ordered[1:]))
    print(n,"min constant/leading",endpoints,"cuts (-a/b, min (-1)^j b^m G(-a/b))",
          [(str(-q),lb) for q,lb in ordered],"missing",sorted(set(range(1,m))-cuts.keys()))
    if n==16:
        affine_prediction = [a+20*b for a,b in zip(U,D[1])]

# Independent check for the 20 four-point lines of AG(2,4), using
# symmetry orbits and the Mobius chain formula (Theorem 4.1), not additivity.
K = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
lines = {sum(1<<(x+4*y) for y in range(4)) for x in range(4)}
lines |= {sum(1<<(x+4*(K[m][x]^b)) for x in range(4)) for m in range(4) for b in range(4)}
def table(p):
    t = []
    for offset in (0,8):
        h = [0]*256
        for a in range(1,256):
            bit = a & -a
            h[a] = h[a-bit] | (1 << p[offset+bit.bit_length()-1])
        t.append(h)
    return t

perms = [[f(v%4,v//4) for v in range(16)] for f in (
    lambda x,y: (x^1)+4*y, lambda x,y: y+4*x,
    lambda x,y: K[2][x]+4*y, lambda x,y:(x^y)+4*y)]
tabs = [table(p) for p in perms]
assert len(lines)==20 and all({lo[L&255]|hi[L>>8] for L in lines}==lines for lo,hi in tabs)
full = 65535
orb = [-1]*(full+1)
reps = []
for S in range(full+1):
    if orb[S]>=0:
        continue
    idx = len(reps)
    reps.append(S)
    orb[S] = idx
    queue = [S]
    for T in queue:
        for lo,hi in tabs:
            W = lo[T&255]|hi[T>>8]
            if orb[W]<0:
                orb[W] = idx
                queue.append(W)

def dualrank(F):
    C = full^F
    k = C.bit_count()
    rp = k if k<=2 else 2 if any((C&L)==C for L in lines) else 3
    return F.bit_count()+rp-3

nodes = sorted((dualrank(S),S,i) for i,S in enumerate(reps)
               if all(dualrank(S|1<<j)>dualrank(S) for j in range(16) if not S>>j&1))
idx = {i:j for j,(_,_,i) in enumerate(nodes)}
mu,H = [],[]
for j,(r,S,_) in enumerate(nodes):
    z = [0]*(j+1)
    T = S
    while True:
        k = idx.get(orb[T])
        if k is not None:
            z[k] += 1
        if not T:
            break
        T = (T-1)&S
    assert z[j]==1
    col = [0]*j+[1]
    for k,count in enumerate(z[:j]):
        if count:
            for i,c in enumerate(mu[k]):
                col[i] -= count*c
    mu.append(col)
    P = [(-1)**r*col[0]]+[0]*max(0,r-1)
    for i,c in enumerate(col[:j]):
        if c:
            d = r-nodes[i][0]
            assert d>0
            for l in range(1,d):
                for k,v in enumerate(H[i]):
                    P[l+k] += (-1)**d*c*v
    H.append(P)
assert nodes[-1][1]==full and gamma(H[-1])==affine_prediction
print("AG(2,4) dual:",len(nodes),"flat orbits; G =",affine_prediction,"H* =",H[-1])
```
