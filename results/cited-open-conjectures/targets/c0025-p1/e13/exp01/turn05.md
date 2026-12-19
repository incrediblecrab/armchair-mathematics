```python
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import product
from math import gcd, prod
import numpy as np

# Recover the folded representative for the order-15 row that stopped turn 4.
I = np.eye(6, dtype=np.int64)
A = 2*I
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    A[i,j] = A[j,i] = -1
gamma = I[[4,3,2,1,0,5]]
S = [I - np.outer(r,r@A) for r in I]
roots = set(map(tuple,I.tolist()))
todo = list(roots)
while todo:
    x = todo.pop()
    for s in S:
        y = tuple(map(int,s@x))
        if y not in roots:
            roots.add(y)
            todo.append(y)
theta = np.array(max(roots,key=sum))
def alcove(d,x):
    x = np.array(x)
    while True:
        p = A@x
        if np.any(p<0):
            i = np.flatnonzero(p<0)[0]
            x[i] -= p[i]
            continue
        excess = int(theta@p)-d
        if excess<=0:
            b = reduce(gcd,map(int,x),d)
            return d//b,tuple(int(t)//b for t in x)
        x -= excess*theta

z = np.array(next(x for x in product(range(3),repeat=6)
                  if any(x) and not any((A@x)%3)))
d = 15
x = np.array([9,17,25,18,10,13])
lifts = {alcove(3*d,3*x+j*d*z) for j in range(3)}
print("central lifts of the last order-15 row:",sorted(lifts))
d,y = next((e,t) for e,t in lifts if tuple(gamma@t)==t)
pos = [r for r in roots if sum(r)>0 and (r@(A@y))%d==0]
assert len(pos)==1 and tuple(gamma@pos[0])==pos[0]
print("folded lift:",d,y,"unique positive centralizer root fixed by graph:",pos[0])
# This A1 contributes just one nonidentity unipotent class. Its root
# subgroup is fixed by the graph and its rational A1(2) is in C_H(s).

# Which binary Jordan types actually preserve a nondegenerate alternating
# form? Solve u^t J u = J in alternating matrices, then test invertibility.
def partitions(n, top=None):
    if n==0:
        yield ()
    else:
        for i in range(min(n,n if top is None else top),0,-1):
            for rest in partitions(n-i,i):
                yield (i,)+rest

def symplectic_type(lam):
    n = sum(lam)
    E = np.eye(n,dtype=np.uint8)
    u = E.copy()
    offset = 0
    for b in lam:
        for j in range(offset,offset+b-1):
            u[j,j+1] = 1
        offset += b
    basis = []
    for j in range(n):
        for i in range(j):
            J = np.zeros_like(u)
            J[i,j] = J[j,i] = 1
            basis.append(J)
    basis = np.array(basis)
    D = ((u.T@basis@u)^basis)%2
    D = D.reshape(len(basis),-1)
    bits = np.arange(len(basis))
    V = np.array(list(product(range(2),repeat=n))[1:],dtype=np.uint8).T
    for lo in range(1,1<<len(basis),512):
        B = ((np.arange(lo,min(lo+512,1<<len(basis)))[:,None]>>bits)&1).astype(np.uint8)
        B = B[np.all((B@D)%2==0,axis=1)]
        if len(B):
            forms = ((B@basis.reshape(len(basis),-1))%2).reshape(-1,n,n)
            if np.any(~np.any(np.all((forms@V)%2==0,axis=1),axis=1)):
                return True
    return False

# Centralizer of a unipotent in GL_n(q) (eps=1) or GU_n(q) (eps=-1).
def uc(lam,q,eps):
    mult = Counter(lam)
    dim = sum(sum(i>=j for i in lam)**2 for j in range(1,max(lam)+1))
    js = [j for m in mult.values() for j in range(1,m+1)]
    return q**(dim-sum(js))*prod(q**j-eps**j for j in js)

missing = []
def record(oddpart,c_s,description,c,count=1):
    if count:
        missing.append((oddpart,c_s,description,c,count))

for o,c in [(11,66),(22,22),(19,19),(33,33),(35,35)]:
    record(o if o!=22 else 11,66 if o==22 else c,
           f"all classes of order {o}",c,2)

# A5 row: G-centralizer induces precisely PSU6(2) on the A5 factor.
# Indeed its order is |SU6(2)|, its kernel contains <s> of order 3,
# and the image contains PSU6(2). The folded subgroup induces Sp6(2).
# The GU class splits into gcd(3, parts) equal SU classes (determinants
# of block-centralizers). On a split triple, the graph inverts diagonal
# automorphisms, so fixes exactly one class. Every folded element is
# graph-fixed, and existence in the fixed group is tested by forms above.
cg = 27590492160
gu = uc((1,)*6,2,-1)
assert gu==3*cg
total_u = 0
for lam in partitions(6):
    size = gu//uc(lam,2,-1)
    total_u += size
    split = reduce(gcd,lam,3)
    assert size%split==0 and cg%(size//split)==0
    hit = int(symplectic_type(lam))
    c = cg//(size//split)
    record(3,cg,("A5 unitary Jordan",lam),c,split-hit)
assert total_u==2**30

# Split A3, natural Sp4(2) fold. For the other A2 x A2 row,
# C_G(s) = <s> x PSL3(4) since |C_G(s)|=7|PSL3(4)| and the rational
# derived group maps onto PSL3(4). The folded A2 is PSL3(2). All binary
# partitions occur; GL3(2)=SL3(2) has one class for each, so exactly
# one special-linear class per partition meets H.
for odd,cg,n,q in [(5,100800,4,2),(7,141120,3,4)]:
    gl = uc((1,)*n,q,1)
    total_u = 0
    for lam in partitions(n):
        size = gl//uc(lam,q,1)
        total_u += size
        split = reduce(gcd,lam,q-1)
        assert size%split==0 and cg%(size//split)==0
        hit = int(symplectic_type(lam)) if n==4 else 1
        record(odd,cg,("linear Jordan",lam),cg//(size//split),split-hit)
    assert total_u==q**(n*(n-1))

# Two rational A1 factors with diagonal fold: supports (1,0) and (0,1)
# are the two omitted classes, each containing three unipotents above s.
record(9,324,("A1 x A1","exactly one nonidentity factor"),108,2)

subtotals = Counter()
for o,cs,u,c,k in missing:
    subtotals[o,cs] += Q(k,c)
    print("s-order",o,"C_G(s)",cs,"class label",u,"C_G(g)",c,"multiplicity",k)
print("Missing mass by semisimple centralizer:")
for key,v in sorted(subtotals.items()):
    print(key,v)
lower = sum(subtotals.values())
prime = sum(Q(k,c) for o,cs,u,c,k in missing if o%11==0 or o%19==0)
assert prime==Q(60,209)
print("11/19 mass",prime,"additional certified mass",lower-prime)
print("certified subtotal",lower,"gap above threshold",lower-Q(89,325))

# All other covered semisimple labels apart from these three are now
# accounted for: root-free; C_G(s)=C_H(s); a single rational A1 (possibly
# over F4) with H containing an involution; or the classified folds above.
# At the unresolved labels the semisimple element itself does meet H.
unresolved = [(1,76532479683774853939200,72),
              (3,1567641600,24),(3,10077696,18)]
upper = lower+sum(Q(2**r-1,c) for _,c,r in unresolved)
print("Remaining labels (s-order, C_G(s), root count):",unresolved)
print("Interval for full delta:",lower,upper)
```
