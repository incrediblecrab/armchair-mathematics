```python
from math import comb
from functools import cache
from fractions import Fraction

# Test intermediate truncation ranks, not only rank seven or natural rank.
R = 24

@cache
def S(i,k):
    if i == k: return 1
    if not 1 <= k < i: return 0
    return S(i-1,k-1) + k*S(i-1,k)

def add(delta,h,d,c):
    # Add c*h*(1+x+...+x^d) via first differences.
    for i,z in enumerate(h):
        v = c*z
        delta[i] += v
        delta[i+d+1] -= v

def finish(delta):
    h = []
    z = 0
    for v in delta[:-1]:
        z += v
        h.append(z)
    assert h == h[::-1] and z+delta[-1] == 0
    return tuple(h)

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    return tuple(g)

def split_F(p):
    # Sum of F*_{0,w} over flats with a clique mergers, b absorbed
    # leaves is binom(n,b)*C[a,b]. Use Prop. 4.6 from the definitions.
    C = {(0,0):(1,)}
    for a in range(min(p,R)):
        for b in range(R-a):
            if a+b == 0: continue
            delta = [0]*(a+b+2)
            for s in range(a+1):
                sk = S(p-s,p-a)
                for t in range(b+1):
                    d = a+b-s-t
                    if d:
                        c = sk*comb(b,t)*(p-a)**(b-t)
                        add(delta,C[s,t],d,c if d%2 else -c)
            C[a,b] = finish(delta)
    return C

def boolean_F():
    B = [(1,)]
    for i in range(1,R):
        delta = [0]*(i+2)
        for j,h in enumerate(B):
            d = i-j
            add(delta,h,d,(-1)**(d+1)*comb(i,j))
        B.append(finish(delta))
    return B

B = boolean_F()

def arm_F(m,tipped):
    # One J_i has binom(i,j)*m^j lower S_j and binom(i,j) lower J_j.
    J = {}
    for i in range(0 if tipped else 1,R-1):
        delta = [0]*(i+3)
        for j in range(i+1):
            d = i+1-j
            add(delta,B[j],d,(-1)**(d+1)*comb(i,j)*m**j)
        for j,h in J.items():
            d = i-j
            add(delta,h,d,(-1)**(d+1)*comb(i,j))
        J[i] = finish(delta)
    return J

# From 4.6 and 4.7, a proper rank-u flat contributes
# (-1)^(r-u+1)*(1+...+x^(r-u-1))*F*_{0,w} to H*_r.
# The list returned is the gamma vector coefficient of each binom(n,b).
def split_rows(p,C,r):
    out = []
    for b in range(r):
        delta = [0]*(r+1)
        for a in range(min(p,r-b)):
            d = r-a-b
            add(delta,C[a,b],d-1,(-1)**(d+1))
        out.append(gamma(finish(delta)))
    return out

def arm_rows(m,J,r):
    out = []
    for b in range(r):
        delta = [0]*(r+1)
        d = r-b
        add(delta,B[b],d-1,(-1)**(d+1)*m**b)
        if b in J and d>=2:
            add(delta,J[b],d-2,(-1)**d)
        out.append(gamma(finish(delta)))
    return out

def shift(cs,s):
    if not s: return cs
    return [tuple(sum(comb(s,k)*cs[i+k][j] for k in range(min(s,len(cs)-1-i)+1))
                  for j in range(len(cs[0]))) for i in range(len(cs))]

def differences(vs):
    c = []
    while vs:
        c.append(vs[0])
        vs = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(vs,vs[1:])]
    return c

def newton2(rows):
    return [v for col in zip(*rows) for v in differences(col)]

def sep(groups,r):
    # Each group is a Newton coefficient list with its constant term first.
    D = (r-1)//2
    bases = [row[0] for row in groups]
    vs = list(dict.fromkeys(v for row in groups for v in row if any(v)))
    assert all(v[0]>0 and v[-1]>0 for v in bases)
    if any(v[0]<0 or v[-1]<0 for v in vs): return None
    pts = []
    for e in range(-2*r-5,r+4):
        for k in range(16,32):
            f = Fraction(-k*(1<<max(e,0)),1<<max(-e,0))
            a,b = f.numerator,f.denominator
            w = tuple(a**i*b**(D-i) for i in range(D+1))
            s = (-1)**(len(pts)+1)
            def value(v):
                return s*sum(a*b for a,b in zip(v,w))
            if all(value(v)>0 for v in bases) and all(value(v)>=0 for v in vs):
                pts.append(f)
                if len(pts)==D-1: return tuple(pts)
    return None

CF = {p:split_F(p) for p in range(1,3*R)}
JF = {(m,t):arm_F(m,t) for m in range(2,R+2) for t in (False,True)}
assert shift(split_rows(3,CF[3],7),6)[0] == (3645,172369,641550,161481)
assert shift(arm_rows(2,JF[2,False],7),6)[0] == (63,4069,18487,5465)
assert shift(arm_rows(2,JF[2,True],7),6)[0] == (64,4121,18623,5465)

for r in range(7,R+1):
    # All p>=1, n>=0, p+n>=r+1. For p>=r+1 interpolate in p too:
    # at most 2(r-1) clique vertices occur in nonsingleton blocks of
    # the last proper flat of any flag, hence suffice for the whole flag.
    split_groups = [shift(split_rows(p,CF[p],r),r+1-p) for p in range(1,r+1)]
    split_groups.append(newton2([split_rows(p,CF[p],r) for p in range(r+1,3*r)]))
    # Every arm flag involves <=r-1 labeled arms, with <=r-1 choices
    # of a point on them; hence degrees <=r-1 in both n and m.
    arm_groups = [newton2([shift(arm_rows(m,JF[m,t],r),r-1)
                           for m in range(2,r+2)]) for t in (False,True)]
    pts = sep(split_groups+arm_groups,r)
    if pts:
        print("r",r,"universal split/arm certificate",list(map(str,pts)),flush=True)
    else:
        z = [sep(gs,r) for gs in (split_groups,arm_groups)]
        print("r",r,"separate certificates [all split, both arms]",
              [None if v is None else list(map(str,v)) for v in z],flush=True)
        for label,gs,v in zip(("split","arm"),(split_groups,arm_groups),z):
            if v is None:
                failed = [i+1 for i,g in enumerate(gs) if sep([g],r) is None]
                print("    unresolved single Newton regions",label,failed,flush=True)
```
