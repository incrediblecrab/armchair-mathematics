```python
from itertools import product
from collections import Counter
from fractions import Fraction

def C2(x): return x*(x-1)//2
def C3(x): return x*(x-1)*(x-2)//6

# Exact feasibility of A*y+B*z >= C. Eliminate y, then intersect
# the resulting rational half-lines in z. Return an actual witness.
def witness(rows):
    pos = [(A,B,C) for A,B,C in rows if A>0]
    neg = [(A,B,C) for A,B,C in rows if A<0]
    one = [(B,C) for A,B,C in rows if A==0]
    one += [((-P)*B+A*Q, (-P)*C+A*R)
            for A,B,C in pos for P,Q,R in neg]
    if any(B==0 and C>0 for B,C in one): return None
    lo = max((Fraction(C,B) for B,C in one if B>0), default=None)
    hi = min((Fraction(C,B) for B,C in one if B<0), default=None)
    if lo is not None and hi is not None and lo>hi: return None
    z = lo if lo is not None else hi if hi is not None else 0
    yl = max(((C-B*z)/Fraction(A) for A,B,C in pos), default=None)
    yh = min(((C-B*z)/Fraction(A) for A,B,C in neg), default=None)
    y = yl if yl is not None else yh if yh is not None else 0
    assert all(A*y+B*z>=C for A,B,C in rows)
    return y,z

# The Chow linear relations give coefficients m(G)-h_G where
# sum_i m_i=a. Fixing a flag fixes m(F)=h_F. The open intervals
# between consecutive flag members use disjoint sets of variables;
# thus each interval [A,B] can be checked independently.
def flagtest(n,a,b,c,e,u,v,s,t):
    # [0,H] for the special planes: masses on the two disjoint
    # block lines are at least their weights, and total b.
    if b<max(2*u,u+v): return "special_plane",None
    # Sufficiency here: distribute b uniformly within each block
    # with block totals >= their weights; b>=n*s. In a c-plane
    # put total v on its block, c-v>=t on its singleton. In an
    # e-plane two vertex masses suffice by e>=max(2*s,s+t).
    # All rank-difference-two intervals were tested in the sign scan.
    # Empty flag: y per block 1,2 and z per block 3,4 (block totals).
    emp = witness([(2,2,a),(-2,-2,-a),(1,0,u),(0,1,v),
                   (2,0,n*s),(1,1,n*s),(0,2,n*t),
                   (2,0,b),(1,1,b),(0,n+1,n*c),
                   (2,1,n*e),(1,2,n*e)])
    if emp is None: return "empty",None
    # [p,E], p in block 1: the residual own-block mass is a-y-2z,
    # other block 2 has mass y, blocks 3 and 4 have mass z each.
    p1 = witness([(1,0,n*s),(0,1,n*s),(-1,-2,u-a),
                  (0,-2,b-a),(-1,-1,b-a),(1,1,n*e),(0,2,n*e)])
    if p1 is None: return "point_1",None
    # [p,E], p in block 3: own-block residual a-2y-z, blocks 1
    # and 2 have mass y each, block 4 has mass z.
    p3 = witness([(1,0,n*s),(0,1,n*t),(-2,-1,v-a),
                  (-1,-1,b-a),(-2*n,1-n,n*(c-a)),(0,1,c),
                  (2,0,n*e),(1,1,n*e)])
    if p3 is None: return "point_3",None
    return "nef",(emp,p1,p3)

def search(n,cap):
    counts=Counter()
    first={}
    for s in range(cap//n+1):
        for t in range(cap//n+1):
            for u,v in product(range(cap+1),repeat=2):
                b0=max(u,v)+n*s
                c0=max(v+t,n*t)
                e0=max(2*s,s+t)
                for b,c,e in product(range(b0,cap+1),range(c0,cap+1),range(e0,cap+1)):
                    rows=((2,u,3,3*b),(2,v,n+2,2*b+n*c),
                          (5*n*n,s,2*n+1,b+2*n*e),(n*n,t,2*n+2,2*c+2*n*e))
                    a=max(0,*(B-(k-1)*w for m,w,k,B in rows))
                    V=sum(m*w*w for m,w,k,B in rows)
                    U=sum(m*C2(w) for m,w,k,B in rows)
                    g0=-5*b**3-2*n*c**3-4*n**3*e**3+sum(
                        m*(3*B*w*w-2*(k-1)*w**3) for m,w,k,B in rows)
                    f0=-5*C3(b)-2*n*C3(c)-4*n**3*C3(e)+sum(
                        m*((B+1)*C2(w)-2*(k-1)*C3(w+1)) for m,w,k,B in rows)
                    while True:
                        f=C3(a-1)-a*U+f0
                        if f<0:
                            g=a**3-3*a*V+g0
                            if g>0:
                                reason,cert=flagtest(n,a,b,c,e,u,v,s,t)
                                counts[reason]+=1
                                first.setdefault(reason,(n,a,b,c,e,u,v,s,t,g,f,cert))
                        if a>=2 and f>=0 and C2(a-1)>=U: break
                        a+=1
    return counts,first

total=Counter()
examples={}
for n in range(3,13):
    counts,first=search(n,8)
    print(n,dict(counts))
    total.update(counts)
    for reason,ex in first.items(): examples.setdefault(reason,ex)
print("totals",dict(total))
print("first example per outcome (n,a,b,c,e,u,v,s,t,D^3,-chi,witnesses):")
for reason,ex in examples.items(): print(reason,ex)
```
