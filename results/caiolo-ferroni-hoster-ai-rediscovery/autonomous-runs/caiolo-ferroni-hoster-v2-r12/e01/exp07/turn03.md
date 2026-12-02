```python
from math import prod
from collections import Counter
import hashlib

# Cover every geometric parameter by nonnegative integers Q,U,V:
# q=2+Q, Y=q^7(1+U), Z=q^6(1+U)/(1+V).
# For (q,n,s) take U=q^(n-7)-1, V=q^(n-s-1)-1.
stable = [S for S in range(32) if not S & (S << 1)]
W = [[sum((-1)**(6-k-T.bit_count()) for S in stable
          if S.bit_count()==k and not (S & T))
      for k in range(4)] for T in range(64)]

def setup(q):
    p = [q**i for i in range(8)]
    C = q**15 * prod(z-1 for z in p[1:7])
    w = [[[0]*4 for _ in range(7)] for _ in range(7)]
    for T in range(1,64):
        r = [i+1 for i in range(6) if T & (1<<i)]
        den = prod(p[b]-p[j] for a,b in zip([0]+r,r) for j in range(a,b))
        assert C % den == 0
        for k in range(4):
            w[r[0]][r[-1]][k] += (C//den)*W[T][k]
    return p,C,w

def disc(g):
    a,b,c,d = g
    return (b*c)**2-4*a*c**3-4*b**3*d-27*(a*d)**2+18*a*b*c*d

def differences(row):
    row = list(row)
    result = []
    while row:
        result.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    return result

def slice_at_q(q):
    p,C,w = setup(q)
    rows = []
    for U in range(26):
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
        for L in range(1,27):
            # L=1+V. g = C L^6 times the actual gamma vector.
            g = [L**6*a for a in free]
            zprod = 1
            for j,v in enumerate(weights):
                zprod *= A-L*p[j]
                mult = zprod*L**(5-j)
                for k in range(4):
                    g[k] -= mult*v[k]
            vals.append(disc(g))
        dv = differences(vals)
        assert dv.pop() == 0
        rows.append(dv)
    out = []
    for col in zip(*rows):
        du = differences(col)
        assert du.pop() == 0
        out.extend(du)
    return out  # index 25*v_order + u_order

# Each scaled gamma coefficient has degree <=57 in q: deg C=36,
# and a flag ending at t adds at most 7t-sum b(b-a) <= 21.
# C/den is polynomial: stripping q^binom(t,2) from den leaves
# a product of q-factorials of the jumps (using factors q^i-1).
# The scaled discriminant therefore has multidegree <=(228,24,24).
slices = [slice_at_q(q) for q in range(2,232)]
stats = Counter()
firstneg = []
lowest = None
highest = [0,0,0]
digest = hashlib.sha256()
for j,seq in enumerate(zip(*slices)):
    v,u = divmod(j,25)
    dq = differences(seq)
    assert dq.pop() == 0
    for i,a in enumerate(dq):
        sign = (a>0)-(a<0)
        stats[sign] += 1
        if a:
            highest = list(map(max,highest,[i,u,v]))
        if a<0 and len(firstneg)<12:
            firstneg.append((i,u,v,a.bit_length()))
        if lowest is None or a<lowest[0]:
            lowest = (a,(i,u,v))
        digest.update((str(a)+"\n").encode())
print("mixed Newton coefficients (orders Q,U,V), sign counts:",dict(stats))
print("max nonzero orders:",highest,"first negative (i,u,v,bits):",firstneg)
print("constant coefficient:",slices[0][0])
print("minimum coefficient, index:",lowest)
print("SHA256, V outer, U middle, Q inner, decimal + newline:",digest.hexdigest())
print("All parameters certified by nonnegative binomial-basis expansion:",
      stats[-1]==0 and slices[0][0]>0)
```
