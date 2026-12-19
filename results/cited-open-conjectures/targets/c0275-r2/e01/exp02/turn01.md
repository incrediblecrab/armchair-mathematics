```python
from itertools import combinations
from collections import Counter
from math import comb, prod
import numpy as np
from scipy.sparse import csr_matrix

labels = ("A1","A2","A3","B1","B2","B3","X12","X13","X23","X12copy")
E = tuple(range(10))
g = 10
U = (1 << 10) - 1
A, B = (0,1,3), (0,2,7)
points = [(x,0,1) for x in A] + [(x,1,1) for x in B]
for i,j in combinations(range(3),2):
    points.append((A[j]*B[j]-A[i]*B[i], A[j]-A[i], A[j]-A[i]+B[j]-B[i]))

def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1]) - a[1]*(b[0]*c[2]-b[2]*c[0])
            + a[2]*(b[0]*c[1]-b[1]*c[0]))

def parity(s):
    return (-1)**sum(x > y for i,x in enumerate(s) for y in s[i+1:])

def alt(table,s):
    if len(set(s)) != len(s):
        return 0
    return parity(s)*table[tuple(sorted(s))]

def gpcheck(table,n,r):
    rows = [tuple(alt(table,a+(e,)) for e in range(n))
            for a in combinations(range(n),r-1)]
    for b in combinations(range(n),r+1):
        terms = [(e,(-1)**j*table[b[:j]+b[j+1:]]) for j,e in enumerate(b)]
        for row in rows:
            pos = neg = False
            for e,h in terms:
                v = row[e]*h
                pos |= v > 0
                neg |= v < 0
                if pos and neg:
                    break
            assert pos == neg, ("Grassmann-Pluecker failure",b,row)

def seed(sign):
    old = {}
    for t in combinations(range(9),3):
        v = det3(*(points[i] for i in t))
        old[t] = (v > 0)-(v < 0)
    assert old[6,7,8] == 0 and list(old.values()).count(0) == 9
    old[6,7,8] = sign
    N = {t:alt(old,tuple(6 if i == 9 else i for i in t))
         for t in combinations(E,3)}
    gpcheck(N,10,3)
    return N

def dual(table,n,r):
    out = {}
    for b in combinations(range(n),n-r):
        c = tuple(i for i in range(n) if i not in b)
        out[b] = parity(b+c)*table[c]
    return out

def lift(N,order):
    ext = dual(N,10,3)
    for a in combinations(E,6):
        vals = (alt(ext,a+(e,)) for e in order)
        ext[a+(g,)] = next((v for v in vals if v),0)
    M = dual(ext,11,7)
    assert all(M[t+(g,)] == N[t] for t in N)
    gpcheck(M,11,4)
    return M

def bits(m):
    while m:
        i = m & -m
        yield i
        m ^= i

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m

def flats(H,rk):
    return sorted(s for s in subs(H)
                  if all(rk(s|i)>rk(s) for i in bits(H^s)))

def invariants(H,rk):
    r = rk(H)
    if any(rk(i)==0 for i in bits(H)):
        return 0,0
    mu = {}
    for f in flats(H,rk):
        mu[f] = -sum(v for k,v in mu.items() if k & f == k) if f else 1
    derivative = sum(v*(r-rk(f)) for f,v in mu.items())
    return ((-1)**(r-1)*derivative if r else 0), (-1)**r*mu[H]

def rhs_data(N):
    bases = [sum(1<<i for i in t) for t,v in N.items() if v]
    ranks = [max((s&b).bit_count() for b in bases) for s in range(U+1)]
    rk = ranks.__getitem__
    exps = Counter()
    details = []
    for k in flats(U,rk):
        if k == U or any(rk(k^i)<rk(k) for i in bits(k)):
            continue
        beta,_ = invariants(U^k,lambda s:rk(s|k)-rk(k))
        _,mob = invariants(k,lambda s:s.bit_count()-rk(k)+rk(k^s))
        details.append((tuple(labels[i] for i in E if k>>i & 1),beta,mob))
        exps[(U^k).bit_count()] += beta*mob
    return ranks,exps,details

def face_counts(M,ranks):
    vertices,inf = set(),set()
    for a in combinations(range(11),3):
        row = tuple(alt(M,a+(e,)) for e in range(11))
        if not any(row):
            continue
        z = sum(1<<i for i in E if row[i]==0)
        p = sum(1<<i for i in E if row[i]>0)
        if row[g]:
            assert z.bit_count()==ranks[z]==3
            vertices.add((z,p if row[g]>0 else U^z^p))
        else:
            inf.update(((z,p),(z,U^z^p)))
    # Every feasible face contains a feasible cocircuit. Its independent
    # zero set permits every partial filling, by covector composition.
    faces = {(z,p|plus) for zv,p in vertices
             for z in subs(zv) for plus in subs(zv^z)}
    topes = sorted(p for z,p in faces if not z)
    bounded = [t for t in topes if all(t & (U^z) != p for z,p in inf)]
    idx = {t:i for i,t in enumerate(bounded)}
    m = len(idx)
    counts = np.zeros((4,m,m),dtype=np.int64)
    for z,p in faces:
        inc = [idx[p|s] for s in subs(z) if p|s in idx]
        dim = 3-z.bit_count()
        for i in inc:
            for j in inc:
                counts[dim,i,j] += 1
    distances = np.array([[(t^u).bit_count() for u in bounded] for t in bounded])
    stats = (len(vertices),len(topes),m)
    return bounded,counts,distances,stats

def bareiss(matrix):
    a = matrix.tolist()
    n,prev,sign = len(a),1,1
    for k in range(n-1):
        if not a[k][k]:
            j = next((j for j in range(k+1,n) if a[j][k]),None)
            if j is None:
                return 0
            a[k],a[j] = a[j],a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1,n):
            c = a[i][k]
            for j in range(k+1,n):
                a[i][j],rem = divmod(pivot*a[i][j]-c*a[k][j],prev)
                assert not rem
        prev = pivot
    return sign*a[-1][-1]

def valuation(n,p):
    if not n:
        return "infinite"
    k = 0
    while n%p == 0:
        k += 1
        n //= p
    return k

def polynomial_check(bounded,counts,dist,S2,exps):
    # Conjugate by diag(q^tope_parity). The result is cubic in t=q^2.
    m = len(bounded)
    par = [t.bit_count()%2 for t in bounded]
    coeff = np.zeros((4,m,m),dtype=np.int64)
    for dim,i,j in zip(*np.nonzero(counts)):
        d,k = int(dist[i,j]),int(dim)
        a = (d+par[i]-par[j])//2
        assert 0 <= a <= a+k <= 3
        for h in range(k+1):
            coeff[a+h,i,j] += (-1)**(d+k-h)*comb(k,h)*counts[k,i,j]
    scales = np.array([2**p for p in par])
    assert np.array_equal(sum(4**k*coeff[k] for k in range(4))*scales[None,:],
                          S2*scales[:,None])
    I = np.eye(m,dtype=np.int64)
    L = coeff[3]
    assert np.array_equal((L-I)@(L-I),np.zeros_like(I))
    # det L=1 and L^{-1}=2I-L. The block companion has characteristic
    # polynomial det S_q, so its first 3m power traces determine the answer.
    C = np.zeros((3*m,3*m),dtype=np.int64)
    C[:2*m,m:] = np.eye(2*m,dtype=np.int64)
    for k in range(3):
        C[2*m:,k*m:(k+1)*m] = -(2*I-L)@coeff[k]
    norm = int(np.abs(C).sum(axis=1).max())
    sparse = csr_matrix(C)
    power = np.eye(3*m,dtype=np.int64)
    assert sum((n-1)*e for n,e in exps.items()) == 3*m
    for k in range(1,3*m+1):
        bound = norm*max(int(power.max()),-int(power.min()))
        if bound > (1<<63)-1:
            return ("not certified: int64 bound",k)
        power = sparse @ power
        tr = sum(map(int,power.diagonal()))
        expected = sum(e*((n if k%n==0 else 0)-1) for n,e in exps.items())
        if tr != expected:
            return ("unequal power trace",k,tr,expected)
    return ("all power traces equal",3*m)

jobs = []
for sign in (-1,1):
    N = seed(sign)
    ranks,exps,details = rhs_data(N)
    target = prod(((4**n-1)//3)**e for n,e in exps.items())
    print("seed",sign,"cyclic flats (labels,beta,dual_mu)",details,
          "exponents",dict(exps),"RHS at q=2",target,flush=True)
    for shift in E:
        order = E[shift:]+E[:shift]
        bounded,counts,dist,stats = face_counts(lift(N,order),ranks)
        S2 = (-2)**dist * sum(3**k*counts[k] for k in range(4))
        det = bareiss(S2)
        print("q2",sign,shift,"(vertices,feasible,bounded)",stats,
              "trace",int(S2.trace()),"nnz",np.count_nonzero(S2),
              "v13",valuation(det,13),"equal",det==target,flush=True)
        if det != target:
            print("MISMATCH",sign,tuple(labels[i] for i in order),det,target,flush=True)
        jobs.append((sign,shift,bounded,counts,dist,S2,exps))

for sign,shift,bounded,counts,dist,S2,exps in jobs:
    print("polynomial",sign,shift,polynomial_check(bounded,counts,dist,S2,exps),flush=True)
```
