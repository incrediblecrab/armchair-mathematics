```python
from itertools import combinations_with_replacement
from math import comb
from fractions import Fraction
from time import monotonic
import numpy as np
import sympy as sp

def joined_rectangle(p,q,r):
    # The upper component is a p-by-q rectangle and the lower component
    # is the r-row staircase. A staircase ideal containing its top-right
    # cell requires the rectangle ideal to contain its bottom-left cell.
    C = p+r
    lam = tuple(range(C+q-1,C+q-p-1,-1))+tuple(range(r,0,-1))
    mu = tuple(range(C-1,C-p-1,-1))
    N = p*q + r*(r+1)//2
    d = 1<<r
    U = [s[::-1] for s in combinations_with_replacement(range(q),p)]
    M = [(q,)+s[::-1] for s in combinations_with_replacement(range(q+1),p-1)]
    def edges(states):
        ix = {s:i for i,s in enumerate(states)}
        by_cell = {}
        for i,s in enumerate(states):
            for row in range(p):
                t = s[:row]+(s[row]+1,)+s[row+1:]
                if t in ix:
                    a,b = by_cell.setdefault((row,t[row]),([],[]))
                    a.append(i)
                    b.append(ix[t])
        ops = [(np.array(a),np.array(b)) for _,(a,b) in sorted(by_cell.items())]
        return ix, ops, np.array([s[-1]==0 for s in states],dtype=bool)
    ui, uops, uempty = edges(U)
    mi, mops, mempty = edges(M)
    drop = np.array([mi[(q,)+s[1:]] for s in U])

    # For U use x <- x Z_U. For M use y <- Z_M^{-1} y. Thus their
    # contraction is A(t)=(Z_U^t D Z_M^{-t})[mu,lambda], where D
    # completes the top row only. Each summand has degree <= N-1.
    x = np.zeros((len(U),d),dtype=object)
    x[ui[(0,)*p],0] = 1
    y = np.zeros((len(M),d),dtype=object)
    y[mi[(q,)*p],d-1] = 1
    values = []
    for t in range(N+1):
        values.append(sum(int((x[g:g+16]*y[drop[g:g+16]]).sum())
                          for g in range(0,len(U),16)))
        if t==N:
            break
        for s,e in uops:
            x[e] += x[s]
        for s,e in mops:
            y[s] -= y[e]
        y[mempty,d//2:] = 0
        # The staircase zeta matrix in part-set order is
        # [[Z,drop_first_part*Z],[0,Z]] with smaller staircase Z.
        for k in range(r-1,-1,-1):
            b = 1<<k
            X = x.reshape(len(U),-1,2*b)
            Y = y.reshape(len(M),-1,2*b)
            X[:,:,b] += X[:,:,0]
            Y[:,:,0] -= Y[:,:,b]
            for h in range(k):
                e = 1<<h
                X[:,:,b:b+e] += X[:,:,e:2*e]
                Y[:,:,e:2*e] -= Y[:,:,b:b+e]
        x[uempty,d//2:] = 0
    H = []
    for k in range(N+1):
        H.append((-1)**k*values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    assert H.pop()==0
    while H and not H[-1]:
        H.pop()
    K = len(H)-1
    assert K>=0
    # Q(y)=sum_k H_k(1-y)^k; L(a)=integral_0^1 y^a Q(y) dy.
    B = [sum(comb(K-k,j)*H[k] for k in range(K-j+1)) for j in range(K+1)]
    def linear(a):
        return sum(Fraction(c,(a+K+1)*comb(a+K,a+j)) for j,c in enumerate(B) if c)
    print("p,q,r",p,q,r,"size",N,"density degree",K,
          "nonzero Bernstein terms",[(j,c) for j,c in enumerate(B) if c],
          "L(0),L(1),L(30)",*(linear(a) for a in (0,1,30)),flush=True)
    if (p,q,r)==(5,5,9):
        assert linear(0)==Fraction(32,16900975)
    if min(B)<0:
        a = sp.Symbol("a")
        P = sp.Poly(0,a)
        f = sp.Poly(1,a)
        from math import factorial
        for k in range(K,-1,-1):
            P += factorial(k)*H[k]*f
            f *= sp.Poly(a+k+1,a)
        roots = P.intervals(inf=0,eps=sp.Rational(1,4))
        probes = {0,1}
        for (lo,hi),_ in roots:
            probes.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
        for x in sorted(probes):
            if linear(x)<0:
                print("NEGATIVE", (lam[0]+x,)+lam[1:],mu,x,linear(x),flush=True)
                return False
        print("nonnegative-root isolation",roots,"no negative integer",flush=True)
    return True

start = monotonic()
for case in [(2,2,3),(5,5,9),(3,12,8),(8,3,8),(4,8,8),(7,5,6),(3,18,6),(6,2,11)]:
    if not joined_rectangle(*case):
        break
print("elapsed",round(monotonic()-start,1),flush=True)
```
