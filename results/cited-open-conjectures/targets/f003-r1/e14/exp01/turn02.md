```python
from itertools import product
from collections import Counter
import numpy as np

# Fusion test for J4, using its maximal 11-local subgroup Y=N_G(P).
# P is the exponent-11 Heisenberg group. Its complement acts on P/Z(P)
# as the normalizer of Q8 in GL(2,11), with determinant action on Z(P).
p = 11
I = (1,0,0,1)
def mul(A,B):
    a,b,c,d=A; e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)
def det(A): return (A[0]*A[3]-A[1]*A[2])%p
def inv(A):
    a,b,c,d=A; t=pow(det(A),-1,p)
    return tuple(t*x%p for x in (d,-b,-c,a))
def neg(A): return tuple(-x%p for x in A)
def subgp(gens):
    seen={I}; todo=[I]
    while todo:
        a=todo.pop()
        for b in gens:
            x=mul(a,b)
            if x not in seen: seen.add(x); todo.append(x)
    return seen
def act(A,v):
    x,y=v
    return ((A[0]*x+A[1]*y)%p,(A[2]*x+A[3]*y)%p)
def cross(v,w): return v[0]*w[1]-v[1]*w[0]

i=(0,1,10,0); j=(1,3,3,10)
Q=subgp([i,j]); assert len(Q)==8
GL=[A for A in product(range(p),repeat=4) if det(A)]
K=[A for A in GL if all(mul(mul(A,T),inv(A)) in Q for T in (i,j))]
idx={A:k for k,A in enumerate(K)}
assert len(K)==240
vectors=list(product(range(p),repeat=2))
assert len({act(A,(1,0)) for A in K})==120
stab=[A for A in K if A[2]==0]
print("K, line stabilizer, induced diagonal pairs (on v, on z):",
      len(K),len(stab),sorted({(A[0],det(A)) for A in stab}))

# If noncentral v in P is conjugate in G to a central 11-element,
# E=<v,z> lies also in a Sylow 11-subgroup of C_G(v) of order 11^3.
# Both Sylows normalize E. Their transvections on E fix different lines
# (<z> and <v>), hence generate SL(2,11). The diagonal (2,1/2)
# normalizes the first transvection group U. A lift to N_G(E) can be
# adjusted by the preimage of U to normalize P (Sylow conjugacy there).
# This adjustment only multiplies its action on E by a transvection,
# leaving its diagonal entries unchanged. Test that necessary diagonal.
U=(1,0,1,1); V=(1,1,0,1)
SL=subgp([U,V])
desired=(2,pow(2,-1,p))
assert len(SL)==1320 and (desired[0],0,0,desired[1]) in SL
allow=[A for A in stab if (A[0],det(A))==desired]
print("SL2 order; necessary diagonal; number of lifts in K:",len(SL),desired,len(allow))
assert not allow

# Independent exact local coefficients and fusion signatures for all three
# certified Y classes. Coordinates: (v,z,A)(w,t,B) has central coordinate
# z+det(A)t+(1/2)cross(v,Aw).
R=next(A for A in K if det(A)==10 and mul(A,A)==I)
v=next(v for v in vectors if v!=(0,0) and act(R,v)==v)
reps=[("noncentral-11",22,(v,0,R)),
      ("central-11",22,((0,0),1,neg(I))),
      ("central-11",44,((0,0),1,i))]
T=np.indices((p,p,p),dtype=np.int64).reshape(3,-1)
ux,uy,r=T
def gmul(g,h):
    v,z,A=g; w,t,B=h
    a=act(A,w)
    return (((v[0]+a[0])%p,(v[1]+a[1])%p),
            (z+det(A)*t+6*cross(v,a))%p,mul(A,B))
def orbit(g):
    v,z,A=g
    hit=np.zeros((len(K),p,p,p),dtype=bool)
    for B in K:
        L=mul(mul(B,A),inv(B)); x,y=act(B,v)
        lx,ly=act(L,(ux,uy))
        zz=(det(B)*z+(1-det(L))*r+
            6*(ux*y-uy*x-(ux+x)*ly+(uy+y)*lx))%p
        hit[idx[L],(ux+x-lx)%p,(uy+y-ly)%p,zz]=True
    return hit
def coefficient(hit,parts,h):
    w,t,D=h; total=0
    for A,x,y,z in parts:
        a,b=act(A,w)
        total+=int(hit[idx[mul(A,D)],(x+a)%p,(y+b)%p,
                       (z+det(A)*t+6*(x*b-y*a))%p].sum())
    return total
for tag,n,s in reps:
    hit=orbit(s)
    parts=[(A,*np.where(hit[k])) for k,A in enumerate(K) if hit[k].any()]
    size=int(hit.sum()); cen=1331*240//size
    h=((0,0),0,I); powers=[]
    for b in range(n):
        powers.append(h); h=gmul(h,s)
    assert h==powers[0] and len(set(powers))==n
    values=[coefficient(hit,parts,h) for h in powers]
    assert values[0]==size
    b=n//11
    expected={22:{22:13189,264:1089},44:{44:6534}}[n][cen]
    assert values[b]==expected
    pp=powers[b]
    assert pp[2]==I and (pp[0]==(0,0))==(tag=="central-11")
    print("order, local centralizer, 11-part type, ambient 11-part centralizer's 11-part:",
          n,cen,tag,1331 if pp[0]==(0,0) else 121)
    counts={}
    for b,k in enumerate(values[1:],1): counts.setdefault(k,[]).append(b)
    print("exact k_Y(s^b) -> exponents:",counts)
```
