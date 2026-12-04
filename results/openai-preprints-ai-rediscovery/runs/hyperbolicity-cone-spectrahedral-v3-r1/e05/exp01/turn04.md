```python
import itertools as it
import sympy as s

pairs = [tuple(range(2*i,2*i+2)) for i in range(4)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = set(map(frozenset,it.combinations(range(8),4))) - bad
Hlist = [tuple(sorted(H)) for H in sorted(bad,key=lambda H:sorted(H))]
b = [s.eye(3)[:,i] for i in range(3)] + [s.ones(3,1)]
E = s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
y = s.Matrix(s.symbols('y0:4'))
Y = sum(y)
z = y-s.ones(4,1)*Y/4
f = s.symbols('f0:4')
B = sum((f[i]*b[i]*b[i].T for i in range(4)),s.zeros(3))
blocks = []
for H in Hlist:
    O = tuple(i for i in range(8) if i not in H)
    S,u,v = z[0]+z[1],z[0]-z[1],z[2]-z[3]
    if H == pairs[0]+pairs[1]:
        T,G = s.Matrix([[S,0,0,0],[0,S,0,0],[0,0,u,v]]),s.eye(4)
    else:
        T,G = s.Matrix([[S,v,0,0,0,0],[0,0,S,0,0,0],[0,0,0,u,S,v]]),s.diag(3,1,4,4,1,3)/4
    Z = E.T*s.diag(s.Rational(1,2),s.Rational(1,2),s.Rational(1,4))*T
    W = Z[:3,:]-s.ones(3,1)*Z[3,:]
    w = W.reshape(3*G.rows,1)
    K = W*G*W.T
    Q = {}
    for k,l in it.combinations(range(4),2):
        rem = {H[h] for h in range(4) if h not in [k,l]}
        Q[k,l] = sum(y[i]*y[j] for i,j in it.combinations(range(4),2)
                     if frozenset(rem|{O[i],O[j]}) in bases)
    Qmat = s.Matrix(3,3,lambda i,j: Q[i,3] if i==j else
                    (Q[i,3]+Q[j,3]-Q[min(i,j),max(i,j)])/2)
    M = (Qmat+K).applyfunc(lambda a:s.cancel(a/Y))
    assert all(s.Poly(a,*y).total_degree()<=1 for a in M)
    A = [None]*8
    for i in range(4):
        A[H[i]] = s.diag(s.kronecker_product(b[i]*b[i].T,G.inv()),0)
    for j in range(4):
        sub = dict(zip(y,s.eye(4)[:,j]))
        top = s.kronecker_product(M.subs(sub)+4*s.eye(3),G.inv())
        wj = w.subs(sub)
        A[O[j]] = top.row_join(wj/2).col_join((wj/2).T.row_join(s.Matrix([[s.Rational(1,4)]])))
        assert (top-wj*wj.T).is_positive_definite
    L1 = sum(A,s.zeros(A[0].rows))
    assert L1[:-1,-1].is_zero_matrix and L1[-1,-1]==1
    for k,l in it.combinations(range(4),2):
        n = s.eye(3)[:,k] if l==3 else s.eye(3)[:,k]-s.eye(3)[:,l]
        # At support H\{k,l}, range part of its kernel is n tensored with feature space.
        # Its Schur threshold for Y>0 is precisely the contracted quadratic plus padding.
        assert s.expand((n.T*(Y*M-K)*n)[0] - Q[k,l])==0
        assert [(n.T*b[i])[0]**2 for i in range(4)] == [int(i in (k,l)) for i in range(4)]
    blocks.append(A)
    print(H, "block size", A[0].rows, "off-support positive definite; 6 contraction identities")
for H in Hlist:
    assert all(any(i not in J for i in H) for J in Hlist if J!=H)
print("Single simultaneous pencil has size", sum(A[0].rows for A in blocks))
```
