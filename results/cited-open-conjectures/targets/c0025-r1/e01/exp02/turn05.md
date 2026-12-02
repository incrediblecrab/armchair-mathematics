```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix

# Independent q=8 check: enumerate only the semisimple classes meeting
# the Levi, compute their centralizer orders by Bruhat decomposition,
# and subtract their Jordan-packet masses from 1. No averaging over
# the eleven torus types or use of the previously computed zero masses.
q = 8
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = [I - np.outer(A[:,j], I[j]) for j in range(4)]
F = np.diag([4,4,2,2]) @ I[::-1]
W, seen = [I], {I.tobytes()}
for w in W:
    for s in S:
        v = w @ s
        if v.tobytes() not in seen:
            W.append(v)
            seen.add(v.tobytes())
W = np.stack(W)
WL = np.stack([I, S[0], S[3], S[0] @ S[3]])
roots = np.unique(W.reshape(-1,4),axis=0)
pos = roots[(roots>=0).all(axis=1)]
assert len(pos)==24 and len(W)==1152

def points(M):
    B = Matrix(M-I)
    d = abs(int(B.det()))
    gs = np.array(B.adjugate(), dtype=np.int64).T
    todo, found = deque([(0,)*4]), {(0,)*4}
    while todo:
        v = todo.popleft()
        g = gcd(d,*v)
        yield d//g, np.array(v)//g
        for t in gs:
            u = tuple(map(int,(v+t)%d))
            if u not in found:
                found.add(u)
                todo.append(u)
    assert len(found)==d

def key(H,n,v):
    return n,min(map(tuple,((H@v)%n).tolist()))

def centralizer(M,n,v):
    R = pos[(pos@v)%n==0]
    Ws = W[((W@v-v)%n==0).all(axis=1)]
    # Choose the rational Borel of the connected centralizer: the
    # adjusted Frobenius preserves its selected positive root system.
    B, = [h@M for h in Ws if (R@(h@M)>=0).all()]
    lengths = [int(((R@w<=0).all(axis=1)).sum()) for w in Ws if np.array_equal(w@B,B@w)]
    assert len(R)%2==0 and all(l%2==0 for l in lengths)
    syl = q**(len(R)//2)
    order = syl * abs(int(Matrix(I-B).det())) * sum(q**(l//2) for l in lengths)
    return order,syl,len(R)

Lorder = q*(q-1)*(q**2-1)
Gorder = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
visited, packets, fixed = set(), {}, defaultdict(int)
for w in [I,S[0]]:
    M = w@F
    tor = abs(int(Matrix(M-I).det()))
    for n,v in points(M):
        lkey = key(WL,n,v)
        if lkey in visited:
            continue
        visited.add(lkey)
        gkey = key(W,n,v)
        c,syl,npos = centralizer(M,n,v)
        assert Gorder%c==0 and (c&-c)==syl
        assert packets.setdefault(gkey,(c,syl))==(c,syl)
        lpos = int(v[0]%n==0) + int(v[3]%n==0)
        assert lpos in (0,2) and (npos-lpos)%2==0
        cl = Lorder if lpos else tor
        cp = cl*q**((npos-lpos)//2)
        assert c%cp==0
        fixed[gkey] += c//cp

delta = 1-sum(Fraction(syl**2,c) for c,syl in packets.values())
assert delta==Fraction(200343287,323749075)
assert fixed[(1,(0,0,0,0))]==(q**2+1)*(q**3+1)*(q**6+1)
print("Levi classes, distinct G-packets meeting Levi:",len(visited),len(packets))
print("nonzero semisimple pi(s) : number of G-classes:",sorted(Counter(fixed.values()).items()))
print("complement packet rows (|C_G(s)|, |C_G(s)|_2) : multiplicity:",sorted(Counter(packets.values()).items()))
print("delta from complement alone:",delta)

# Independent family-wide order obstruction using three torus types:
# A*B=q^4-q^2+1 is coprime to q^2-1. For q=2 mod 3, C=q^2-q+1
# has 3-part exactly 3, and no other prime divisor divides q^2-1.
# Hence all but 1,1,3 elements of these tori have order forbidden in P.
# For q>=8, A,B >=37 and C>=57. Their Weyl centralizers are 12,12,6.
bound = 2*Fraction(36,12*37)+Fraction(54,6*57)
print("uniform three-torus lower bound and strict gap:",bound,bound-Fraction(89,325))
```
