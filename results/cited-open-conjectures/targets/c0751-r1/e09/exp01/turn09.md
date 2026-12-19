```python
from collections import Counter
from itertools import product

def odd_counts(it):
    return {p for p, n in Counter(it).items() if n & 1}

def audit(k, A, B, M):
    q = 6*k+5
    xs = {-5,-2,1,4}
    zs = set(range(-3*k-2,3*k+2,3))
    mx = set(range(-11,12,2)) - {1}
    mz = set(range(-q,q+1,2)) - {1}
    for P, X, Z in ((A,xs,zs),(B,xs,zs),(M,mx,mz)):
        assert {x for x,z in P} == X and {z for x,z in P} == Z
    S = ({(-x,-1,-z) for x,z in A} | {(x,1,z) for x,z in B} |
         {(x,0,z) for x,z in M} | {(-1,2,-1)})
    def m(u):
        return len({x*u[0]+y*u[1]+z*u[2] for x,y,z in S})
    H = odd_counts((x+v,z+b) for x,z in A for v,b in M) ^ \
        odd_counts((x-v,z-b) for x,z in B for v,b in M)
    assert all(-6 <= s <= 5 for s,w in H)
    L = {-z for x,z in A if x==1}
    C = {z for x,z in M if x==-1}
    small = {(z,-1) for z in L} | {(z,0) for z in C} | {(-1,2)}
    assert {w for s,w in H if s==0} == odd_counts(c-l for l in L for c in C)
    for w in range(-2*q,2*q+1):
        loss = len(small)-len({z-y*w for z,y in small})
        assert (len(S)-m((2*q+3*abs(w)+1,-w,1))-loss)%2 == 0
    boundary = [s for s in (-6,5,-3,2)
                if {w for v,w in H if v==s} ==
                {(-1-z)//2 for x,z in M if x==-1-2*s}]
    lm = min(C)-max(L),max(C)-min(L)
    mt = (-1-max(C))//2,(-1-min(C))//2
    if lm==mt:
        assert len(L)==len(C)==1 and 3*next(iter(C))==2*next(iter(L))-1
        u = (1,0,-1)
    else:
        w = min(lm[0],mt[0]) if lm[0]!=mt[0] else max(lm[1],mt[1])
        u = (2*q+3*abs(w)+1,-w,1)
    assert len(S)%2==0 and m(u)%2
    print("k",k,"A=B",A==B,"N",len(S),"apex identities passed",boundary,
          "LM,MT",lm,mt,"u",u,"m",m(u))

# Reduced U has column degree zero but is not a monomial:
# U=1+t+t^3, V=1+t^2+t^3, T_i=t^i, t=Z^3.
k = 4
a,c = (0,1,3),(0,2,3)
def outer(v):
    return {(-5+3*i,-14+3*(i+2*j)) for i,j in product(range(4),v)}
M = {(-1,z) for z in range(-29,30,2) if z!=1}
for x in (3,5,7,9,11):
    M.update((x,-29+6*j) for j in c)
    M.update((-x,29-6*j) for j in a)
audit(k,outer(a),outer(c),M)

# The residual A=B branch really can pass all four apex identities
# and have collinear singleton fibers at x=-1. Test its final odd normal.
for k in (1,4,12):
    q = 6*k+5
    f = set(range(-3*k-2,3*k+2,3)) - {1}
    A = ({(-5,z) for z in f} | {(4,-1-z) for z in f} |
         {(-2,-2),(1,1)})
    pos = ({(11,1-2*z) for z in f} | {(5,5)} |
           {(x,z) for x in (3,7,9) for z in range(-q,q+1,2) if abs(z)>1})
    M = pos | {(-x,-z) for x,z in pos} | {(-1,-1)}
    audit(k,A,A,M)
```
