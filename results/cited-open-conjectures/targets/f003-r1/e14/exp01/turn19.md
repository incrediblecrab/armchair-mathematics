```python
from collections import Counter
from itertools import product
import numpy as np

# Test the same collision c=s^-1, h=s^2 for all three J4 fusion images.
# Also evaluate the exact local coefficient at every prime-order target
# in Y whose order divides the ambient centralizer. A zero is local only.
p = 11
I = (1, 0, 0, 1)
O = (0, 0)
def mm(A, B):
    a,b,c,d=A; e,f,g,h=B
    return ((a*e+b*g)%p, (a*f+b*h)%p, (c*e+d*g)%p, (c*f+d*h)%p)
def det(A):
    return (A[0]*A[3]-A[1]*A[2])%p
def mi(A):
    a,b,c,d=A
    return tuple(x*pow(det(A),-1,p)%p for x in (d,-b,-c,a))
def act(A,v):
    x,y=v
    return ((A[0]*x+A[1]*y)%p, (A[2]*x+A[3]*y)%p)
def bracket(v,w):
    return v[0]*w[1]-v[1]*w[0]
def gm(g,h):
    v,z,A=g; w,t,B=h
    x,y=act(A,w)
    return (((v[0]+x)%p,(v[1]+y)%p),
            (z+det(A)*t+6*bracket(v,(x,y)))%p, mm(A,B))
one=(O,0,I)
def gp(g,n):
    out=one
    while n:
        if n&1: out=gm(out,g)
        g=gm(g,g); n//=2
    return out

i=(0,1,10,0); j=(1,3,3,10)
Q={I}; todo=[I]
while todo:
    a=todo.pop()
    for b in (i,j):
        c=mm(a,b)
        if c not in Q: Q.add(c); todo.append(c)
K=[A for A in product(range(p),repeat=4) if det(A)
   and all(mm(mm(A,b),mi(A)) in Q for b in (i,j))]
idx={A:k for k,A in enumerate(K)}
assert len(Q)==8 and len(K)==240
negI=(10,0,0,10)
R=next(A for A in K if det(A)==10 and mm(A,A)==I)
v=next(v for v in product(range(p),repeat=2) if v!=O and act(R,v)==v)
sources=[(22,22,(v,0,R)),(22,264,(O,1,negI)),(44,44,(O,1,i))]
Ysize=1331*240
U,V,Z=np.indices((p,p,p),dtype=np.int64).reshape(3,-1)

def orbit(s):
    v,z,A=s
    hit=np.zeros((len(K),p,p,p),bool)
    for B in K:
        L=mm(mm(B,A),mi(B)); x,y=act(B,v)
        X,Y=act(L,(U,V))
        newz=(det(B)*z+(1-det(L))*Z+
              6*(U*y-V*x-(U+x)*Y+(V+y)*X))%p
        hit[idx[L],(U+x-X)%p,(V+y-Y)%p,newz]=True
    return hit
def coefficient(hit,parts,h):
    w,t,D=h; N=0
    for A,x,y,z in parts:
        a,b=act(A,w)
        N+=int(hit[idx[mm(A,D)],(x+a)%p,(y+b)%p,
                   (z+det(A)*t+6*(x*b-y*a))%p].sum())
    return N

# For q=2,3 every order-q subgroup of P:K is P-conjugate into K.
# Projection prevents distinct K-classes from fusing inside P:K.
# For q=11 the two classes are central/noncentral in P (turns 2-3).
targets=[(11,"central",(O,1,I)),(11,"noncentral",((1,0),0,I))]
for q in (2,3):
    left={A for A in K if A!=I and gp((O,0,A),q)==one}
    while left:
        A=min(left)
        cl={mm(mm(B,A),mi(B)) for B in K}; left-=cl
        targets.append((q,f"K matrix {A}, K-class size {len(cl)}",(O,0,A)))

for n,H,s in sources:
    hit=orbit(s)
    parts=[(A,*np.where(hit[k])) for k,A in enumerate(K) if hit[k].any()]
    assert int(hit.sum())*H==Ysize
    c=gp(s,n-1); h=gm(s,s)
    inverters=[A for A in K if mm(A,A)==I and
               gm(gm((O,0,A),s),(O,0,A))==c]
    assert inverters and gm(c,h)==s and c!=s and h!=one
    assert gm(gm(c,s),s)==s and gm(gm(s,s),c)==s
    kd=sum(gm(x,h) in (s,c) for x in (s,c))
    ky=coefficient(hit,parts,h)
    assert kd==1 and ky=={(22,22):13189,(22,264):1089,(44,44):6606}[n,H]
    print("order, ambient |H|, s=(v,z,A), explicit inverting involution A:",
          n,H,s,inverters[0])
    print("h=s^2: exact k_dihedral =",kd,"exact k_Y =",ky,"ambient k >=",ky)
    for q,name,hq in targets:
        if H%q==0:
            print("  prime",q,name,"exact k_Y",coefficient(hit,parts,hq))

# Reduce the classwise Fi23 ledger to per-order certificates: the least
# exact ambient coefficient at s^2, and the number of sources attaining it.
fi={
 6:[3564691416,2507829610752,275381697888,250226042400,69723251280,
    7832154384,90636015960,75162750390,125621280,18539280,2388230244,
    856011240,4986832392,687670074,14019642],
 12:[198118199702592,50221176342912,788062778916480,22094001465552,
     5523032366208,346212032976,2983016790288,87700768447104,
     49660848793728,3120000653952,14625606732480,397931543424,
     671743366272,66991302720,591673811328],
 18:[1403947306382688,87539121273789,88459289471232,39044210370606,
     87472214367480,9730699537860,87730832348784,1397519722900512],
 24:[1775962474926336,1774783112551680,1774920605847552],
 36:[3156428312083422,3151618650289152]}
assert sum(map(len,fi.values()))==43
for n,ks in fi.items():
    print("Fi23 order, #classes, min k_G(s^2), attaining profiles:",
          n,len(ks),min(ks),[i for i,k in enumerate(ks,1) if k==min(ks)])
zeros=Counter({6:4,18:1})
print("Nonidentity Fi23 powers tested, positive, zero:",
      sum((n-1)*len(ks) for n,ks in fi.items()),
      sum((n-1)*len(ks)-zeros[n] for n,ks in fi.items()),sum(zeros.values()))
```
