```python
from functools import cache
from math import comb

# Extend the rank-five test to all integer q >= 4, m >= 3.
# Use F=Q^-1 on lower intervals, then H*=FC at the top.
def accumulate(out, p, gap, weight, omit_last=False):
    for h, a in enumerate(p):
        for j in range(gap + 1 - int(omit_last)):
            out[h+j] += weight*a

@cache
def boolean(h):
    if h == 0:
        return (1,)
    f = [0]*(h+1)
    for t in range(h):
        g = h-t
        accumulate(f, boolean(t), g, (-1)**(g+1)*comb(h,t))
    return tuple(f)

@cache
def gamma5(n, s=0, k=5):
    u = n-s
    full = []
    for b in range(5-k):
        f = [0]*(k+b+1)
        for a in range(k):
            for j in range(b+1):
                g = k+b-a-j
                accumulate(f, boolean(a+j), g,
                           (-1)**(g+1)*comb(s,a)*comb(b,j))
        for j,p in enumerate(full):
            g = b-j
            accumulate(f, p, g, (-1)**(g+1)*comb(b,j))
        full.append(tuple(f))

    H = [0]*5
    for a in range(k):
        for j in range(5-a):
            g = 5-a-j
            accumulate(H, boolean(a+j), g,
                       (-1)**(g+1)*comb(s,a)*comb(u,j), True)
    for b,p in enumerate(full):
        g = 5-k-b
        accumulate(H, p, g, (-1)**(g+1)*comb(u,b), True)
    assert H == H[::-1]
    a = H[0]
    b = H[1]-4*a
    return a,b,H[2]-6*a-2*b

def disc(g):
    a,b,c = g
    return b*b-4*a*c

@cache
def values(q,m):
    n = q*q+m
    I,J = q*(q+1),q*q*(q-1)
    U,A = gamma5(n),gamma5(n,m,2)
    L = tuple(x-y for x,y in zip(gamma5(n,q,3),U))
    P = tuple(x-y for x,y in zip(gamma5(n,q+1,4),U))
    def G(i,j):
        return tuple(x+i*y+j*z for x,y,z in zip(A,L,P))
    v = {}
    for ii in (0,1):
        for jj in (0,1):
            i,j = ii*I,jj*J
            a,b,c = G(i,j)
            for name,val in [('a',a),('c',c),('b-a-c',b-a-c),
                             ('b-10a',b-10*a),('b-2c',b-2*c)]:
                v[name,ii,jj] = val
            # The first differences of D are affine in (i,j).
            t = ii*(I-1)
            v['D(i,j)-D(i+1,j)',ii,jj] = disc(G(t,j))-disc(G(t+1,j))
            t = jj*(J-1)
            v['D(i,j)-D(i,j+1)',ii,jj] = disc(G(i,t))-disc(G(i,t+1))
    v['D(full)',1,1] = disc(G(I,J))
    return v

assert gamma5(19,3,2) == (2940,36918,18172)
assert values(4,3)['D(full)',1,1] == 760936932

# A single-cap gamma coefficient has total degree <=4 in s,n-s:
# the Boolean terms choose at most four points, and the complete-cap
# terms choose at most k-1 inside and 4-k outside. Multiplication by
# I or J thus gives degree <=11 in q and <=4 in m for every corner.
# Quadratic expressions have degrees <=22,8, respectively.
def differences(seq):
    col = list(seq)
    ans = []
    while col:
        ans.append(col[0])
        col = [y-x for x,y in zip(col,col[1:])]
    return ans

stats = {}
for key in values(4,3):
    name,ii,jj = key
    dq,dm = (22,8) if name.startswith('D') else (11,4)
    rows = [differences([values(4+s,3+t)[key] for t in range(dm+1)])
            for s in range(dq+1)]
    coeff = {(i,j):c for j in range(dm+1)
             for i,c in enumerate(differences([row[j] for row in rows])) if c}
    # f(4+s,3+t) = sum coeff[i,j] binom(s,i) binom(t,j).
    assert sum(c*comb(27,i)*comb(12,j) for (i,j),c in coeff.items()) == values(31,15)[key]
    stats.setdefault(name,[]).append((min(coeff.values()),coeff.get((0,0),0),
                                      sum(c<0 for c in coeff.values()),len(coeff)))
for name,rows in stats.items():
    print(name, "min nonzero Newton coefficient",min(x[0] for x in rows),
          "min constant",min(x[1] for x in rows),
          "negative/total nonzero coefficients",
          (sum(x[2] for x in rows),sum(x[3] for x in rows)))
```
