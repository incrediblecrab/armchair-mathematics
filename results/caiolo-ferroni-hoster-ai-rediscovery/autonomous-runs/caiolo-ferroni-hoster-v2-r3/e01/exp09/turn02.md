```python
from itertools import combinations
from math import comb, prod
import numpy as np

# Try to certify -4 gamma(-q/2)>0 on an integer domain containing the
# entire family: s=2+a, q=s^2+b, p=s^(n-5)=1+c, v=q^(n-5)=p^2+d.
# Clear denominators by F_s(5) F_q(4), F_z(l)=prod_{h=1}^l(z^h-1).
# Test all coefficients in the multivariate Newton binomial basis.
chains = []
for m in range(6):
    for ranks in combinations(range(1, 6), m):
        rr = (0,) + ranks
        gaps = [rr[h+1]-rr[h] for h in range(m)] + [5-rr[-1]]
        h1 = sum(g >= 1 for g in gaps)
        h2 = comb(h1, 2) + sum(g >= 2 for g in gaps)
        # W^{-1}Y: combine paths with/without final W-step to top.
        # The last factor is x^(6-r)-[7-r]_x = -[6-r]_x.
        sign = (-1)**(m+1)
        w = tuple(sign*z for z in (-4, -10+2*h1, -5+3*h1-h2))
        for t in range(m+1):  # first t proper flats at infinity
            i = rr[t]
            sgaps = tuple(rr[l+1]-rr[l] for l in range(t))
            if t == m:
                j, first, qgaps = -1, -1, ()
            else:
                dims = (i,) + tuple(r-1 for r in ranks[t:])
                j, first = dims[-1], dims[1]
                qgaps = tuple(y-x for x,y in zip(dims,dims[1:]))
            chains.append((i,j,first,sgaps,qgaps,w))

def F(z, r):
    fs = [1]
    for h in range(1, r+1):
        fs.append(fs[-1]*(z**h-1))
    return fs

C, D = np.array(range(11), dtype=object)[:,None], np.array(range(6), dtype=object)
p = 1+C
v = p*p+D

def block(s, q):
    fs, fq = F(s,5), F(q,4)
    K = {}
    for i,j,first,sgaps,qgaps,(w0,w1,w2) in chains:
        # Products of F's divide the common denominator polynomially
        # (Gaussian multinomials, and extra unused factors).
        scale = (fs[5]//prod(fs[h] for h in sgaps))*(fq[4]//prod(fq[h] for h in qgaps))
        if first >= 0:
            scale *= q**(5-first)
        key = i,j
        K[key] = K.get(key,0) + scale*(w0+q*(w1+q*w2))
    Sp = [1]
    for h in range(5):
        Sp.append(Sp[-1]*(s**(5-h)*p-1))
    out = np.zeros((11,6), dtype=object)
    for i in range(6):
        out += K[i,-1]*Sp[i]
        Qp = v
        for j in range(i,5):
            out += K[i,j]*Sp[i]*Qp
            Qp = Qp*(q**(5-j)*v-1)
    return out

sample = block(2,4)[0,0]
assert sample == F(2,5)[5]*F(4,4)[4]*(-4)*(762904576-2*1339393344+4*365347680)

# Before q=s^2+b the degree bounds in s,q are 30=15+15 and
# 31=10+14+5+2. The remaining factors have the shape p^i v^(j-i+1)
# or lower, j<=4 (pure infinity: degree <=5), hence c<=10 and d<=5.
shape = (93,32,11,6)
V = np.empty(shape, dtype=object)
for a in range(shape[0]):
    for b in range(shape[1]):
        s = 2+a
        V[a,b] = block(s,s*s+b)
print("evaluation grid", shape, "minimum", V.min(), flush=True)

for axis in range(4):
    T = np.moveaxis(V,axis,0)
    work = T.copy()
    for i in range(len(T)):
        T[i] = work[0]
        if i+1 < len(T):
            work = work[1:]-work[:-1]

neg = np.argwhere(V < 0)
nz = np.argwhere(V != 0)
print("Newton coefficients positive, zero, negative:",
      int(np.sum(V>0)), int(np.sum(V==0)), len(neg))
print("constant", V[0,0,0,0], "actual multidegree", nz.max(axis=0).tolist())
print("first negative indices and coefficients:",
      [(idx.tolist(), V[tuple(idx)]) for idx in neg[:6]])
```
