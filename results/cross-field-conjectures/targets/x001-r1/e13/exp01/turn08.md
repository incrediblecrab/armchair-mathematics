```python
from itertools import product
from collections import Counter
import numpy as np
import sympy as sp

# Check whether ANY signed two-setting CHSH equality configuration, not
# just the planted one, is unstable under independent within-group splits.
edges = [(0,0,1),(1,0,-1),(1,1,1),(0,1,-1)]
def oriented(tables):
    N=np.zeros((6,6),dtype=int)
    for h,(a,b,o) in enumerate(edges):
        T=np.array(tables[h],dtype=int).reshape(3,3)
        N[3*a:3*a+3,3*b:3*b+3]=(-1)**(a*b)*(T if o==1 else T.T)
    return N,2*sum(tables[0])
def inv(q):
    return oriented([[q[3*h+(j-i)%3] for i,j in product(range(3),repeat=2)]
                     for h in range(4)])
cases=[
    ("seed",inv((5,1,1,5,1,1,1,5,1,5,1,1))),
    ("joint invariant",inv((0,0,1,0,0,1,0,0,1,1,0,0))),
    ("P denominator 6",inv((0,0,2,0,1,1,0,1,1,0,1,1))),
    ("P denominator 9",inv((0,1,2)*4)),
    ("P denominator 5",oriented([[0,0,1,1,0,1,0,2,0],
                                  [0,0,1,1,0,1,1,1,0],
                                  [0,1,1,1,0,0,1,1,0],
                                  [0,1,1,1,0,1,0,1,0]]))]
J=np.array([[1,1],[1,-1]])
S=np.array(list(product((-1,1),repeat=6)))
def maps(fixsign):
    out=[]
    for tail in product(range(2),repeat=5):
        a=np.array((0,)+tail)
        if not a.any(): continue
        for s in S:
            if fixsign and s[0]!=1: continue
            out.append((a,s,np.eye(2,dtype=int)[a]*s[:,None]))
    return out
L=maps(True); R=maps(False)
right=np.stack([e[2] for e in R])
z=sp.symbols("z")

for name,(N,d) in cases:
    assert np.abs(S@N).sum(1).max()==d
    folds=[]
    for a,s,F in L:
        hits=np.flatnonzero(np.all((F.T@N)@right==(d//2)*J,axis=(1,2)))
        for h in hits:
            b,t,_=R[h]
            # Every allowed fold is nonnegative after restoring its block
            # CHSH signs. No destabilizing negative cells are hidden in sums.
            C=(N*s[:,None]*t)*J[a[:,None],b]
            assert np.array_equal(C,abs(N))
            assert np.array_equal(C[:,b==0].sum(1),C[:,b==1].sum(1))
            assert np.array_equal(C[a==0].sum(0),C[a==1].sum(0))
            folds.append((tuple(a),tuple(b)))
    assert folds
    C=sp.Matrix(abs(N).tolist())
    r=list(C*sp.ones(6,1)); c=list(C.T*sp.ones(6,1))
    DR=sp.diag(*r); DC=sp.diag(*c)
    K2=DR.inv()*C*DC.inv()*C.T
    poly=K2.charpoly(z).as_expr()
    print(name,"signed CHSH folds (first group labels and global sign fixed)",
          len(folds),"distinct unsigned partitions",len(set(folds)))
    print("orthogonal anchors: squared singular-value polynomial, including",
          "the two group-constant modes 1 and 0:",sp.factor(poly))

    # Uniform exact all-angle test. Write p=(1-y)/2 and q=(1-x)/2,
    # where x,y are the within-party anchor dot products. Absorb tangential
    # signs into the centered perturbations f_i,g_j. Twice the negative
    # quadratic coefficient, after positive rescalings of f,g, is a
    # weighted sum of (f_i-g_j)^2 with edge weights proportional to
    # C_ij * (p,1-p)[a_i] * (q,1-q)[b_j]. Verify both marginal identities
    # at all four coefficient corners (the expressions are multiaffine).
    for at,bt in set(folds):
        a,b=np.array(at),np.array(bt)
        for p,q in product((0,1),repeat=2):
            A=np.array([p,1-p])[a]
            B=np.array([q,1-q])[b]
            W=abs(N)*A[:,None]*B
            assert np.array_equal(2*W.sum(1),A*abs(N).sum(1))
            assert np.array_equal(2*W.sum(0),B*abs(N).sum(0))
    # In the interior every support edge has positive weight. Equality
    # requires f=g constant per connected support component; for one
    # component the per-group centering then makes the perturbation zero.
    comps=sp.diag(*(r+c))-sp.BlockMatrix([[sp.zeros(6),C],[C.T,sp.zeros(6)]]).as_explicit()
    print("connected support components (exact Laplacian nullity):",12-comps.rank())

    # Boundary case: constrain only ONE party by a tight classical sign on
    # the other side. Keep all pinned vectors aligned, but allow every free
    # vector and ALL settings of the other party to vary by finite amounts.
    # After merging pinned rows, column j is a_j e + sum_i b_ij u_i.
    # a_j >= sum_i |b_ij|; every free row b_i has zero sum. Thus this
    # merged matrix splits into one-row terms and two-row terms
    # (|b_i|, b_i), with classical bounds summing exactly to one.
    hist=Counter()
    for side,B in enumerate((N,N.T)):
        for t in S[S[:,0]==1]:
            h=B@t
            if sum(abs(h))!=d: continue
            free=(h==0)
            signed=B*t
            a=np.sign(h[~free])@signed[~free]
            b=signed[free]
            rem=a-abs(b).sum(0)
            assert min(rem)>=0 and np.all(b.sum(1)==0)
            assert rem.sum()+abs(b).sum()==d
            hist[(side,int(free.sum()))]+=1
    print("one-sided all-ranks finite-tilt certificates (side, #free):",
          sorted(hist.items()),flush=True)
```
