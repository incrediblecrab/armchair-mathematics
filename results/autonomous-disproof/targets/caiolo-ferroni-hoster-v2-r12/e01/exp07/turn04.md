```python
from math import prod, factorial
from collections import Counter
import hashlib

# Check whether D is positive even BETWEEN admissible ambient dimensions.
# Use ordinary monomials in Q=q-2, U=Y/q^7-1, V=Y/(qZ)-1.
stable = [S for S in range(32) if not S & (S << 1)]
W = [[sum((-1)**(6-k-T.bit_count()) for S in stable
          if S.bit_count() == k and not (S & T))
      for k in range(4)] for T in range(64)]
facts = [factorial(i) for i in range(229)]

def differences(vals):
    v = list(vals)
    d = []
    while v:
        d.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return d

def ordinary(d):
    # Newton forward differences -> ordinary coefficients, in ascending order.
    p = []
    for j in reversed(range(len(d))):
        c,r = divmod(d[j],facts[j])
        assert r == 0
        if p:
            p = [c-j*p[0]] + [a-j*b for a,b in zip(p,p[1:])] + [p[-1]]
        else:
            p = [c]
    return p

def disc(g):
    a,b,c,d = g
    return (b*c)**2-4*a*c**3-4*b**3*d-27*(a*d)**2+18*a*b*c*d

def slice_at_q(q):
    p = [q**i for i in range(8)]
    C = q**15 * prod(z-1 for z in p[1:7])
    w = [[[0]*4 for _ in range(7)] for _ in range(7)]
    for T in range(1,64):
        r = [i+1 for i in range(6) if T & (1<<i)]
        den = prod(p[b]-p[j] for a,b in zip([0]+r,r) for j in range(a,b))
        scale, rem = divmod(C,den)
        assert not rem
        for k in range(4):
            w[r[0]][r[-1]][k] += scale*W[T][k]
    rows = []
    for U in range(25):
        Y,A = p[7]*(1+U),p[6]*(1+U)
        free = [C*z for z in W[0]]
        weights = []
        first = 1
        for m in range(1,7):
            first *= Y-p[m-1]
            v = [0]*4
            tail = 1
            for t in range(m,7):
                for k in range(4):
                    v[k] += tail*w[m][t][k]
                tail *= Y-p[t]
            for k in range(4):
                free[k] += first*v[k]
            weights.append(v)
        vals = []
        for L in range(1,26):
            g = [L**6*a for a in free]
            zprod = 1
            for j,v in enumerate(weights):
                zprod *= A-L*p[j]
                mult = zprod*L**(5-j)
                for k in range(4):
                    g[k] -= mult*v[k]
            vals.append(disc(g))
        rows.append(ordinary(differences(vals)))
    return [a for col in zip(*rows) for a in ordinary(differences(col))]

slices = [slice_at_q(q) for q in range(2,231)]
stats, mixed = Counter(), Counter()
firstneg = []
digest = hashlib.sha256()
for j,seq in enumerate(zip(*slices)):
    v,u = divmod(j,25)
    dq = differences(seq)
    mixed.update((a>0)-(a<0) for a in dq)
    for i,a in enumerate(ordinary(dq)):
        stats[(a>0)-(a<0)] += 1
        if a<0 and len(firstneg)<5:
            firstneg.append((i,u,v,a))
        digest.update((str(a)+"\n").encode())
print("ordinary coefficient sign counts:",dict(stats))
print("first negative (Q,U,V orders and coefficient):",firstneg)
print("alternative: Newton in Q, ordinary in U and V:",dict(mixed))
print("constant:",slices[0][0])
print("ordinary-coefficient SHA256; V outer, U middle, Q inner:",digest.hexdigest())
print("D>0 on full continuous domain q>=2, Y>=q^7, 0<Z<=Y/q:",
      stats[-1]==0 and slices[0][0]>0)
```
