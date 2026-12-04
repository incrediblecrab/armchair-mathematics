```python
from itertools import combinations, combinations_with_replacement, product
import numpy as np

I = np.int64
dirs = range(1, 8)
B = np.array([[(v & w).bit_count() % 2 == 0 for w in dirs] for v in dirs], dtype=I)
def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# An independent Chow/K oracle on the actual labeled AG(3,2) flats.
# Columns are (1,p) over F_2, encoded as 8|p; subsets are 8-bit masks.
rank = []
for m in range(256):
    span = {0}
    for p in range(8):
        if m >> p & 1:
            span |= {u ^ (8 | p) for u in span}
    rank.append(len(span).bit_length()-1)
lines = [((1 << p) | (1 << (p^v)), v-1)
         for v in dirs for p in range(8) if p < (p^v)]
planes = [(sum(1 << p for p in range(8) if (p & w).bit_count()%2 == e), w-1)
          for w in dirs for e in range(2)]
F = [m for m,_ in lines+planes] + [255]
assert len(set(F)) == 43 and [rank[m] for m in F] == [2]*28+[3]*14+[4]

def degree_one(ids):
    for k in range(1, len(ids)+1):
        for sub in combinations(ids,k):
            m = 0
            for i in sub: m |= F[i]
            if rank[m] <= k: return False
    return True

idx = range(len(F))
rr = np.array([i for i in idx if degree_one((i,i))])
i2,j2 = np.array([s for s in combinations(idx,2) if degree_one(s)]).T
rrr = np.array([i for i in idx if degree_one((i,i,i))])
r3,s3 = np.array([(i,j) for i in idx for j in idx if i!=j and degree_one((i,i,j))]).T
i3,j3,k3 = np.array([s for s in combinations(idx,3) if degree_one(s)]).T
incident = np.array([[m & h == m for m,_ in lines] for h,_ in planes],dtype=I)
ld = np.array([v for _,v in lines])
hd = np.array([w for _,w in planes])

def independent(a,b,c):
    # Invert Y_F = alpha - sum_{F subset S proper} x_S by actual flat incidence.
    nl = b[ld]
    nh = c[hd] - incident @ nl
    n = np.r_[nl,nh,a-nl.sum()-nh.sum()]
    two = C2(n)[rr].sum() + (n[i2]*n[j2]).sum()
    mixed = (n[i3]*n[j3]*n[k3]).sum()
    three = C3(n)[rrr].sum() + (C2(n[r3])*n[s3]).sum() + mixed
    vol = (n[rrr]**3).sum() + 3*(n[r3]**2*n[s3]).sum() + 6*mixed
    return vol, -1+n.sum()-two+three

# Every expression compared below has total degree <=3 in 15 inputs.
# Agreement on |x|_1<=3, x>=0 integral, proves polynomial identity
# (the multivariate forward differences through total order 3 suffice).
checks = 0
for k in range(4):
    for s in combinations_with_replacement(range(15),k):
        x = np.zeros(15,dtype=I)
        for j in s: x[j] += 1
        Q,b,t = x[0],x[1:8],x[8:]
        a = Q+b.sum()
        c = t+b@B
        delta = Q-B@t
        V,P = independent(a,b,c)
        assert V == a**3-2*(c**3).sum()+8*(b**3).sum()-12*(b*b)@delta
        assert P == C3(a-1)-2*C3(c).sum()+8*C3(b).sum()+4*C2(b)@(1-delta)

        S = Q*Q-t@t
        H = c*c-2*((b*b)@B)
        assert V == a*S + 2*((a-4*b)*b)@delta + (a-2*c)@H
        assert 6*P == V-6*S+3*a+8*Q-6-4*t.sum()
        checks += 1
print("independent degree/Euler and both polynomial identities certified at",checks,"unisolvent nodes")

# For nef inputs a-4b, a-2c, delta are nonnegative.  So is H_W:
# 2 sum_{v in W} b_v^2 <= (2 max b_v) sum b_v <= c_W^2.
# For a feasible point cover z, S>=0 follows from
# sum t_W^2 <= z^T B t <= Q^2. Consequently V>=a*S.
# Also 3 sum t_W <= 7Q by summing Bt<=Q. Hence for a>=6:
# 6P >= (a-6)S+3a-4Q/3-6 >= 5a/3-6 > 0.
# Exhaust all remaining heights directly, WITHOUT a bound on Q or b
# other than what follows from a<=5. Use the supplied point-cover lemma.
for a in range(6):
    T = np.array(list(product(range(a//2+1),repeat=7)),dtype=I)
    Bt = T @ B.T
    nef = big = equality = 0
    minimum = None
    peak_eq = None
    for tup in product(range(a//4+1),repeat=7):
        b = np.array(tup,dtype=I)
        Q = a-b.sum()
        if Q<0: continue
        c = T + b@B
        floor = np.array([2*b[B[:,j]!=0].max() for j in range(7)])
        keep = ((Bt<=Q)&(2*c<=a)&(c>=floor)).all(axis=1)
        if not keep.any(): continue
        cc,d = c[keep],Q-Bt[keep]
        v = a**3-2*(cc**3).sum(axis=1)+8*(b**3).sum()-12*(d@(b*b))
        p = C3(a-1)-2*C3(cc).sum(axis=1)+8*C3(b).sum()+4*((1-d)@C2(b))
        pos = v>0
        nef += len(v)
        big += int(pos.sum())
        eq = pos & (p==0)
        equality += int(eq.sum())
        if pos.any():
            z = int(p[pos].min())
            minimum = z if minimum is None else min(minimum,z)
        if eq.any():
            z = int(v[eq].max())
            peak_eq = z if peak_eq is None else max(peak_eq,z)
    print("a, labeled nef, big, min big P, big equality, max equality volume:",
          a,nef,big,minimum,equality,peak_eq)
```

