```python
from math import comb
from itertools import accumulate
import sympy as S

t = S.symbols("t")

def gammas(m, R):
    B, V = [1], [[1]]
    for r in range(1, R+1):
        a = 1 + (r-1)*m
        B = [a*v+w for v,w in zip(B+[0], [0]+B)]
        D = [0]*(r+1)
        for j in range(r-1):
            for k,v in enumerate(V[j]):
                w = B[j]*v
                D[k+1] += w
                D[k+r-j] -= w
        V.append(list(accumulate(D))[:r])
        H = V[r].copy()
        for j in range(r):
            for k,v in enumerate(V[j]):
                H[k] += B[j]*v
        assert H == H[::-1] and H[0] == B[0]
        g = []
        for k in range((r-1)//2+1):
            g.append(H[k] - sum(comb(r-1-2*i,k-i)*v for i,v in enumerate(g)))
        yield r,g

def minors(g):
    # Bezoutian of f(z)=z^d G(1/z) and f'(z), in descending powers.
    d = len(g)-1
    A = [[0]*d for _ in range(d)]
    for i in range(d):
        for j in range(i,d):
            v = (d-j)*g[i]*g[j]
            if i:
                v -= (d-i+1)*g[i-1]*g[j+1]
                if j+1 < d:
                    v += A[i-1][j+1]
            A[i][j] = A[j][i] = v
    ds, prev = [], 1
    for k in range(d):
        p = A[k][k]
        ds.append(p)
        if p <= 0:
            break
        for i in range(k+1,d):
            for j in range(i,d):
                v = (p*A[i][j]-A[i][k]*A[k][j])//prev
                A[i][j] = A[j][i] = v
        prev = p
    return ds

def sturm(g):
    out = []
    for q,e in S.Poly.from_list(g[::-1],t).sqf_list()[1]:
        C = q.sturm()
        def var(L):
            L = [v for v in L if v]
            return sum(a!=b for a,b in zip(L,L[1:]))
        l = var([S.sign(p.LC())*(-1)**p.degree() for p in C])
        h = var([S.sign(p.eval(0)) for p in C])
        out.append((q.degree(),e,l,h,l-h))
    return out

def check(r,m,g):
    ds = minors(g)
    if any(v <= 0 for v in ds) or any(v <= 0 for v in g):
        s = sturm(g)
        print("exception: rank,order,gamma,minors,sqf-Sturm",r,m,g,ds,s,flush=True)
        if sum(e*n for _,e,_,_,n in s) != len(g)-1:
            raise SystemExit("counterexample")
        raise SystemExit("degeneracy: handle separately")
    return ds

for m in [1,3,4,5,8,16,64,1000]:
    for r,g in gammas(m,40):
        if m == 1 and r == 7:
            assert g == [5040,147518,416724,85680]
        if r < (8 if m == 1 else 3):
            continue
        check(r,m,g)
        if r == 8 and m in (1,3):
            print("rank 8, order",m,"gamma",g,"sqf-Sturm",sturm(g),flush=True)
    print("order",m,"positive definite through rank 40",flush=True)

# Each gamma coefficient has degree <= r-1 in m. The kth leading
# Bezout minor has degree <= 2k(r-1), and is g[0]^(2k) times the
# corresponding Hermite minor. Test the entire integer half-line
# using the forward-difference coefficients at m=3.
R = 18
D = {(r,k):2*k*(r-1) for r in range(3,R+1) for k in range(1,(r-1)//2+1)}
rows = {key:[] for key in D}
for h in range(max(D.values())+1):
    for r,g in gammas(3+h,R):
        d = len(g)-1
        if d and h <= D[r,d]:
            for k,v in enumerate(check(r,3+h,g),1):
                if h <= D[r,k]:
                    rows[r,k].append(v)
mixed = []
for key,row in rows.items():
    assert len(row) == D[key]+1 and row[0] > 0
    for j in range(len(row)):
        if row[0] < 0:
            mixed.append((key,j))
            break
        row = [b-a for a,b in zip(row,row[1:])]
print("minor count",len(rows),"mixed Newton certificates",mixed)
print("certified ranks for every integer m>=3:",
      [r for r in range(3,R+1) if all(key[0]!=r for key,j in mixed)])
```
