```python
import sympy as s
from math import gcd

def reach(F):
    return [A.union(*(F[j] for j in A)) for A in F]

def signed(F):
    R = reach(F)
    return s.Matrix([[1 if j in F[i] else -1 if j in R[i] else 0
                      for j in range(len(F))] for i in range(len(F))])

def op(F, R, u, v):
    K = F[v] - R[u]
    L = {i for i in range(len(F)) if u in F[i] and v not in R[i]}
    if len(K) == len(L) == 1:
        return (u, v, next(iter(K)), next(iter(L)), 1 + int(v in R[u]))

def expand(F, b, size):
    blocks, count = [], 0
    for i in range(len(F)):
        k = size if i in (0,b) else 1
        blocks.append(list(range(count,count+k)))
        count += k
    G = [set() for _ in range(count)]
    z = [None]*count
    for i,A in enumerate(F):
        for j,t in enumerate(blocks[i]):
            G[t] = {w for k in A for w in blocks[k]}
            if len(blocks[i]) == 3:
                G[t].add(blocks[i][(j+1)%3])
            z[t] = s.Rational(1,len(blocks[i]))
    return G,[block[0] for block in blocks],s.Matrix(z)

def test(B, x, f):
    u,v,k,l,c = f
    b,t,g,h = B[v,u],B[v,l],B[k,u],B[k,l]
    D = (1-g)*(1-t) + b*(c-h)
    E = (c-h)*x[v] - (1-t)*x[k]
    T = (1-g)*x[v] + b*x[k]
    y = (1-g)*B[v,:] + b*B[k,:]
    assert y[u] == b and sum(y) == T
    numerator = D*x - E*B[:,u] + T*B[:,l]
    assert numerator[v] == T
    failed = D == 0 or min(numerator/D) <= 0
    dual = (D <= 0 and min(y) >= 0 and max(y) > 0) or (
            D >= 0 and max(y) <= 0 and min(y) < 0)
    return failed,dual,(D,T,None if not D else min(numerator/D),min(y),max(y))

# Include c=2 in at least one orientation. Rotate the single defect's
# source to 0 so many candidate endpoint pairs reuse the same inverse.
best = {}
for n in range(5,19):
    for d in range(1,(n-1)//2+1):
        if gcd(n,d) != 1:  # cycle-power M0 then has nullity >1
            continue
        F = [{(i+j)%n for j in range(1,d+1)} for i in range(n)]
        R = reach(F)
        candidates = []
        for u in range(1,n):
            for v in range(u+1,n):
                if v in F[u] or u in F[v]:
                    continue
                f,g = op(F,R,u,v),op(F,R,v,u)
                if f and g and max(f[-1],g[-1]) == 2:
                    special = set(f[:4]) | set(g[:4])
                    if 0 not in special:
                        candidates.append((f,g,special))
        for b in sorted(R[0]-F[0]):
            pairs = [(f,g) for f,g,H in candidates if b not in H]
            if not pairs:
                continue
            for size in (1,3):
                G,rep,z = expand(F,b,size)
                RG = reach(G)
                M0 = signed(G)
                aa,bb = rep[0],rep[b]
                assert M0[aa,bb] == -1 and M0*z == s.zeros(len(G),1)
                assert z.T*M0 == s.zeros(1,len(G))
                M1 = M0.copy()
                M1[aa,bb] = 0
                try:
                    B1 = M1.inv(method="DM")
                except s.matrices.exceptions.NonInvertibleMatrixError:
                    continue
                for m in (1,64):
                    # M_m = M0 + e_aa e_bb^T / m; kernel vectors give
                    # the exact affine dependence on m without reinversion.
                    B = B1 + (m-1)/(z[aa]*z[bb])*(z*z.T)
                    if min(B) < 0:
                        continue
                    x = B*s.ones(len(G),1)
                    for f,g in pairs:
                        key = (tuple(sorted((f[-1],g[-1]))),m)
                        if key in best and best[key][0] == (2,2,2):
                            continue
                        ops = [tuple(rep[i] for i in q[:4])+(q[-1],) for q in (f,g)]
                        assert all(op(G,RG,q[0],q[1]) == q for q in ops)
                        ans = [test(B,x,q) for q in ops]
                        score = (sum(1 for fail,_,_ in ans if fail),
                                 sum(1 for _,dual,_ in ans if dual),
                                 sum(1 for _,_,a in ans if a[0] != 0))
                        if key in best and score <= best[key][0]:
                            continue
                        Mm = M0.copy()
                        Mm[aa,bb] += s.Rational(1,m)
                        I = s.eye(len(G))
                        assert Mm*B == I
                        for q,(_,_,info) in zip(ops,ans):
                            u,v,k,l,c = q
                            J = [A.copy() for A in G]
                            J[u].add(v)
                            N = signed(J)
                            assert N[aa,bb] == -1
                            N[aa,bb] += s.Rational(1,m)
                            assert N-Mm == I[:,u]*(c*I[v,:]-I[k,:])-I[:,l]*I[v,:]
                            D,T,*_ = info
                            y = (1-B[k,u])*B[v,:]+B[v,u]*B[k,:]
                            assert y*N == D*I[v,:] and sum(y) == T
                            assert N.det(method="domain-ge") == D*Mm.det(method="domain-ge")
                        best[key] = (score,(n,d,b,size,f,g),min(B),[a for _,_,a in ans])
print("key=(promotion coefficients,m); score=(failed refits,endpoint duals,nonsingular)")
print("per orientation: (D,T,min refit,min dual row,max dual row)")
for key,v in sorted(best.items()):
    print(key,v)
```
