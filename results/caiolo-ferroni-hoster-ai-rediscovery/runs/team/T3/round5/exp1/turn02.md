```python
from math import comb, factorial
from functools import cache
from itertools import combinations_with_replacement

# Extend H1 to every prime power q >= 2 and 7 <= j <= |N_q|/2.
# Relax the packing to the triangle l <= binom(j,5), 0 <= 6m <= l.
@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k == 0:
        return 1
    return gb(q,n-1,k-1) + q**k * gb(q,n-1,k)

def lower(q,d,e,f,r):
    for i in range(d+1):
        through = gb(q,d-1,i-1) if e and i else 0
        for inside,num in ((0,gb(q,d,i)-through),(1,through)):
            if not num or (i == 1 and inside):
                continue
            for g in range(min(f,r-1-i)+1):
                yield i,inside,g,num*comb(f,g)

@cache
def aug(q,d,e,f):
    r = d+f
    if not r:
        return (1,0,0)
    out = [0]*3
    for i,h,g,num in lower(q,d,e,f,r):
        delta = r-i-g
        pol = aug(q,i,h,g)
        for t in range(3):
            out[t] += (-1)**(delta+1)*num*sum(pol[max(0,t-delta):t+1])
    return tuple(out)

def base(q,j):
    # (4.6)-(4.7): combining terms cancels the last power x^delta.
    out = [0]*3
    for i,h,g,num in lower(q,6,1,j,6):
        delta = 6-i-g
        pol = aug(q,i,h,g)
        for t in range(3):
            out[t] += (-1)**(delta+1)*num*sum(pol[max(0,t-delta+1):t+1])
    a = out[0]
    b = out[1]-5*a
    return (a,b,out[2]-10*a-3*b)

assert base(11,7) == (7174447118341962,16107353310383801,2588093539146142)
assert base(3,7) == (83702341+21,684176655+52*21-42,504766524+136*21-182)

def mul(p,q):
    out = [0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q):
            out[i+j] += a*b
    return out

def diffs(seq):
    out = []
    while seq:
        out.append(seq[0])
        seq = [b-a for a,b in zip(seq,seq[1:])]
    return out

pairs = list(combinations_with_replacement(range(3),2))
def certificate_rows(q):
    N = gb(q,6,1)-1
    # j = 7 + (N-14)s/[2(1+s)], s >= 0; s=infinity gives j=N/2.
    # basis[i] = 120*[2(1+s)]^5 * binom(j-7,i).
    basis = []
    for i in range(6):
        p = [120//factorial(i)]
        for v in range(i):
            p = mul(p,[-2*v,N-14-2*v])
        for _ in range(5-i):
            p = mul(p,[2,2])
        basis.append(p)
    samples = []
    for j in range(7,13):
        a,b,c = base(q,j)
        L = comb(j,5)
        samples.append(((3*a,3*b,3*c),
                        (3*(a-L),3*(b-52*L),3*(c-136*L)),
                        (3*(a-L),3*(b-45*L),3*c-317*L)))
    W = []
    for i in range(3):
        vec = []
        for d in range(3):
            coef = diffs([s[i][d] for s in samples])
            vec.append([sum(coef[k]*basis[k][t] for k in range(6))
                        for t in range(6)])
        W.append(vec)
    rows = {}
    for i,(A,B,C) in enumerate(W):
        for d,pol in enumerate((A,B,C)):
            rows['gamma',i,d] = pol
    for i,j in pairs:
        A,B,C = W[i]
        U,V,Z = W[j]
        rows['polar',i,j] = [x-2*(y+z) for x,y,z in
                             zip(mul(B,V),mul(A,Z),mul(C,U))]
    return rows

# Base has q-degree <=15 by (4.9): a subspace flag has degree at most
# that of a complete flag in dimension 6. j-degree <=5. Substitution
# therefore gives q-degree <=40 per coordinate, <=80 per polar form.
tables = [certificate_rows(q) for q in range(2,83)]
holdout = certificate_rows(97)
for key in tables[0]:
    grid = []
    for t,col in enumerate(zip(*(row[key] for row in tables))):
        newton = diffs(list(col))
        assert sum(comb(95,u)*v for u,v in enumerate(newton)) == holdout[key][t]
        grid.extend((u,t,v) for u,v in enumerate(newton))
    neg = [(u,t,v) for u,t,v in grid if v<0]
    print(key,"degree q",max(u for u,t,v in grid if v),
          "#negative",len(neg),"first negative",neg[:1],
          "min at q=2",min(v for u,t,v in grid if u==0),
          "min positive coefficient",min(v for u,t,v in grid if v>0))
```
