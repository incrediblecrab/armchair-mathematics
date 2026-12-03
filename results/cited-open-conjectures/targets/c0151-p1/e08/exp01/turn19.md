```python
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
import networkx as nx
import numpy as np
import sympy as sp

# Moment-only neighborhood of EVERY balanced complete tripartite support,
# allowing all ten weights to vary independently. Normalize the three base
# part masses to 1 each. Let eta be the smallest positive base cell mass,
# and ell the total added mass (including additions to existing cells).
# Prove U(3,0)<=4/9 whenever ell<=eta/6000, without a deletion test.
codes=['I@UR|zeyW','IKNJlnYyW','IIe`}nj~?','I?LTMRo~w','I?LT]^u}W','IGL\\mrrzo','I@T|]ni{W','IKLT]Zr~?','IFHL]Zu}O','I@VfVe}vO','IHUuS~k{_','IB]leZRx_','I@R|uvi{W','I@VdUf|~_','I@Y]nfl}_','I@UmfZr~_','I@UmfVt~_','I@Um~Zr~?','I@UmfNx~_','I@UmfF|~_','I@U^F^u}_']

def gap(A,w,d):
    # d=A*b is held fixed as the added weights change.
    A=np.asarray(A,dtype=object); w=np.asarray(w,dtype=object)
    n=sum(w); M=A*w; y=n*d+3*(M@d); h=(w*y)@y
    V=M@M; v=V@y
    T2=V.trace(); T3=(V*M.T).sum(); T4=(V*V.T).sum()
    Q3=(w*v)@(M@y); Q4=(w*v)@v
    return 4*h*n**4-9*h*n*n*T2-54*n*(h*T3-Q3)-81*(h*T4-Q4)
# Q_k/h<=rho(M)^k, including even k, by weighted self-adjointness
# and Perron dominance. Thus nonnegative gap is sufficient.
T0=9*972*3**4
V=sp.Matrix([[i**j for j in range(8)] for i in range(8)]).inv()
def jet(A,b,z,k):
    A=np.asarray(A,dtype=object);b=np.asarray(b,dtype=object)
    d=A@b
    return sum(F(V[k,j])*int(gap(A,b+j*z,d)) for j in range(8))
def parts(colors):
    c=np.array(colors)
    return (c[:,None]!=c).astype(int).astype(object)

# A K4-free extra cell meets at most two base parts. Split those parts
# into neighbors of masses p,q and nonneighbors of masses 1-p,1-q.
# Its linear gap coefficient is polynomial of degree at most 9 in either
# variable: degree 7 in the weights and at most 2 in d. A 10x10 grid
# therefore proves the identity, even though some grid weights are signed.
A=np.zeros((6,6),dtype=object)
A[:5,:5]=parts([0,0,1,1,2])
A[5,[0,2]]=1; A[[0,2],5]=1
z=np.array([0,0,0,0,0,1],object)
for p,q in product(range(10),repeat=2):
    b=[p,1-p,q,1-q,1,0]
    c1=jet(A,b,z,1)
    assert c1==F(2*T0,27)*(4-(p+q)**2-3*(p+q-p*p-q*q))
# With a=1-p, b=1-q the bracket is a+b+2(a^2-ab+b^2).
# Hence each imperfect extra cell contributes >=2*T0*eta/27
# per unit mass in the first variation. The other cells are perfect
# clones relative to the base; those in the same class cannot be adjacent.
print("Linear defect identity certified at all 100 interpolation nodes; coefficient per unit deficit >=",F(2*T0,27))

# On the perfect-clone subgraph, compare to filling its missing cross
# edges. A second-order term that notices any difference must use the
# two extra endpoints of such an edge. All base cells in a given class
# are indistinguishable to those endpoints. Thus one polarization suffices.
B=parts([0,1,2,0,1]); C=B.copy();C[3,4]=C[4,3]=0
b=[1,1,1,0,0];z=np.array([0,0,0,1,1],object)
diff=[jet(C,b,z,k)-jet(B,b,z,k) for k in range(3)]
assert diff==[0,0,F(2*T0,27)]
print("Missing-edge second-order gain per unit ORDERED missing cross mass:",diff[2]/2)

# Certify the remaining complete tripartite comparison graph, with unequal
# enlarged parts. Polarize the integer homogeneous polynomial of degree 7
# in r,u,v for parts (r+g(u+v)+u+v, r+g(u+v)+v, r+g(u+v)).
# If the smallest part is >=g*(largest-smallest), all coefficients apply.
K=parts([0,1,2]); d=np.array([2,2,2],object)
for g in (0,1,2,4,8,16,32,64,128,256,512,1024,6000):
    ev={}
    for r in range(8):
        for u in range(8-r):
            for v in range(8-r-u):
                c=r+g*(u+v)
                ev[r,u,v]=int(gap(K,[c+u+v,c+v,c],d))
    co={}
    for i in range(8):
        for j in range(8-i):
            k=7-i-j
            s=sum((-1)**(7-r-u-v)*comb(i,r)*comb(j,u)*comb(k,v)*ev[r,u,v]
                  for r in range(i+1) for u in range(j+1) for v in range(k+1))
            den=factorial(i)*factorial(j)*factorial(k)
            assert s%den==0
            co[i,j,k]=s//den
    if min(co.values())>=0:break
assert min(co.values())>=0 and g<=6000
print("Complete tripartite polynomial: min part >=",g,"times spread; nonnegative coefficients",
      len(co),"positive",sum(x>0 for x in co.values()))

# Nonasymptotic error accounting. Each of the seven mass positions in
# gap(A,w,d) is assigned independently to base or extras. Its ordered
# coefficient is a signed sum of nonnegative terms: y contributes a kernel
# d_i+3*A_ij*d_j in [0,8], and all adjacency factors are <=1.
# C0 bounds both one such coefficient and its change on filling edges.
C0=64*(4+9+54+54+81+81)
def errors(L):
    # Terms with >=2 extras and a designated imperfect position.
    # Terms with >=3 extras and a designated unordered pair of positions
    # bearing an ordered missing cross edge. These are union bounds.
    return (7*C0*((3+L)**6-3**6),21*C0*((3+L)**5-3**5))
L=F(1,6000)
e1,e2=errors(L)
assert e1<F(2*T0,27) and e2<F(T0,27)
# At ell<=eta*L the first error is <=eta*e1, since its polynomial
# in ell has no constant term and eta<=1. The second error is <=e2.
print("Uniform cleared-gap lower bound above the filled tripartite gap:")
print(" eta * imperfect extra mass times",F(2*T0,27)-e1)
print(" + ordered missing cross mass of perfect extras times",F(T0,27)-e2)

counts=[]
for code in codes:
    G=nx.from_graph6_bytes(code.encode())
    A=nx.to_numpy_array(G,dtype=int)
    row=[sum(1<<int(j) for j in np.flatnonzero(r)) for r in A]
    count=0
    for s in range(1024):
        blocks={s&~row[i] for i in range(10) if s>>i&1}
        if len(blocks)==3 and sum(x.bit_count() for x in blocks)==s.bit_count():
            count+=1
    counts.append(count)
print("Covered neighborhoods of balanced equality supports by core:",counts,"total",sum(counts))
print("Unnormalized rule: take any induced complete tripartite weighted base with equal part totals;"
      " add arbitrary nonnegative cell weights of total <= smallest positive base cell weight / 6000.")
```
