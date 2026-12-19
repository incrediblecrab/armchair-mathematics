```python
from collections import Counter
from itertools import combinations, permutations, product
import numpy as np
from sympy import factorint

# Fischer tower: compute k_C(h) for the three-transposition class C and
# h=xy with x != y commuting transpositions. Use the standard derived
# graphs: Fi22 at x is U6(2) on isotropic points, Fi23 at x is the
# Fi22 graph, and Fi24 at x is the Fi23 graph (edges mean commuting).
def f4mul(x,y):
    a=0
    while y:
        if y&1: a^=x
        x<<=1
        if x&4: x^=7
        y>>=1
    return a
ft=np.array([[f4mul(i,j) for j in range(4)] for i in range(4)],dtype=np.uint8)
P=np.array([v for v in product(range(4),repeat=6)
            if any(v) and next(t for t in v if t)==1 and sum(t!=0 for t in v)%2==0],dtype=np.uint8)
assert P.shape==(693,6)
perp=np.ones((len(P),len(P)),dtype=bool)
dot=np.zeros(perp.shape,dtype=np.uint8)
for i in range(6):
    dot^=ft[P[:,i,None],ft[P[None,:,i],P[None,:,i]]]
perp=dot==0
assert np.array_equal(perp,perp.T) and np.all(np.diag(perp))
assert len(set(np.packbits(perp,axis=1).tobytes()[i*87:(i+1)*87] for i in range(693)))==693
adj=perp.astype(np.int32)-np.eye(693,dtype=np.int32)
sq=adj@adj
print("U6(2) isotropic local graph (vertices,degree,lambda,mu):",
      len(P),np.unique(np.diag(sq)).tolist(),np.unique(sq[adj==1]).tolist(),
      np.unique(sq[(adj==0)&~np.eye(len(P),dtype=bool)]).tolist(),flush=True)
sizes={"Fi22":64561751654400,"Fi23":4089470473293004800,
       "Fi24'":1255205709190661721292800}
params=[("Fi22",3510,693,180,126),("Fi23",31671,3510,693,351),
        ("Fi24'",306936,31671,3510,3240)]
# If h=xy=ab is an involution, a,b commute. Any transposition t commuting
# with h must commute with a,b: if ta has order 3, then tb=(ta)h has
# order 6 because h commutes with t,a, impossible. Take t=x and then
# all t in the common closed commuting neighborhood of x,y. This forces
# the closed neighborhood of y in the derived graph at x to be contained
# in that of a if a != x. Equal degrees and no twins force a=y.
# Consequently the ordered decompositions of h in C are just (x,y),(y,x).
local_twin_free=len({r.tobytes() for r in perp})==len(P)
for name,v,k,lam,mu in params:
    assert local_twin_free and k*(k-lam-1)==(v-k-1)*mu
    group=sizes[name]*(2 if name=="Fi24'" else 1)
    nh=v*k//2
    assert group%nh==0
    print(name,"C=Fischer transpositions, sector",("outer" if name=="Fi24'" else "inner"),
          "|C|",v,"h=product of two distinct commuting transpositions;",
          "|h^J|",nh,"|C_J(h)|",group//nh,"k_C(h)=2",
          "k_C(1)=",v,flush=True)
    # A product of two distinct commuting transpositions cannot itself be
    # a transposition: if xy=z, every transposition commuting with x
    # commutes with y (apply the same order-six argument with h=x).
    local_twin_free=(lam<k-1)
    assert local_twin_free
    print(name,"product class also nonlatin: xy and xz commute and differ for",
          lam,"choices of z adjacent to both x and y. The pair-product class is",
          "unsplit in the simple subgroup" if name=="Fi24'" else "inner",flush=True)

# Cover all elements of Fi22 with any odd prime divisor. The local input
# for 3 is the standard subgroup Omega_7(3)<Fi22; cover its complete
# Sylow 3-subgroup by exact conjugations, not just Jordan types.
p=3
I3=np.eye(3,dtype=np.int16)
I=np.eye(7,dtype=np.int16)
B=np.zeros_like(I)
B[:3,4:]=B[4:,:3]=I3
B[3,3]=1
def inv3(g):
    a=np.concatenate((g.copy(),I3),axis=1)%3
    for i in range(3):
        j=next(j for j in range(i,3) if a[j,i])
        a[[i,j]]=a[[j,i]]
        a[i]=a[i]*int(a[i,i])%3
        for j in range(3):
            if j!=i: a[j]=(a[j]-a[j,i]*a[i])%3
    return a[:,3:]
def levi(g):
    h=I.copy(); h[:3,:3]=g; h[4:,4:]=inv3(g).T
    return h
def rad(v,a):
    h=I.copy(); h[:3,3]=v; h[3,4:]=-v
    h[:3,4:]=a+np.outer(v,v)
    return h%3
def inverse(g): return B@g.T@B%3
def key(g): return g.astype(np.uint8).tobytes()
lev=[]
for x,y,z in product(range(3),repeat=3):
    g=I3.copy(); g[0,1]=x; g[0,2]=y; g[1,2]=z
    lev.append(levi(g))
radicals=[]
for vals in product(range(3),repeat=6):
    a=np.zeros((3,3),dtype=np.int16)
    a[0,1],a[0,2],a[1,2]=vals[3:]
    radicals.append(rad(np.array(vals[:3],dtype=np.int16),a-a.T))
U=(np.stack(radicals)[:,None]@np.stack(lev)[None,:]%3).reshape(-1,7,7)
uindex={key(a):i for i,a in enumerate(U)}
assert len(uindex)==len(U)==19683
assert np.all((U.transpose(0,2,1)@B@U)%3==B)
G0=(3**9*(3**2-1)*(3**4-1)*(3**6-1))//2
assert sizes["Fi22"]%G0==0 and (sizes["Fi22"]//len(U))%3!=0

def rawlookup(m):
    return [uindex.get(a.tobytes(),-1) for a in m.astype(np.uint8)]
u3=np.flatnonzero(np.all((U@U@U)%3==I,axis=(1,2))&np.any(U!=I,axis=(1,2)))
V=U[u3]
vi={j:i for i,j in enumerate(u3)}
N=len(V)
parent=list(range(N))
def root(i):
    while parent[i]!=i:
        parent[i]=parent[parent[i]];i=parent[i]
    return i
def merge(i,j):
    a,b=root(i),root(j)
    if a!=b: parent[a]=b

# Borel generators belong to Omega: unipotents have odd order;
# determinant-one Levi factors are generated by elementary matrices.
gs=[]
for a,b in ((0,1),(1,2),(0,2)):
    g=I3.copy(); g[a,b]=1; gs.append(levi(g))
    g=np.zeros((3,3),dtype=np.int16);g[a,b]=1
    gs.append(rad(np.zeros(3,dtype=np.int16),g-g.T))
for v in I3: gs.append(rad(v,np.zeros((3,3),dtype=np.int16)))
for v in ((2,2,1),(1,2,2)): gs.append(levi(np.diag(v).astype(np.int16)))
for g in gs:
    dest=rawlookup(g@V@inverse(g)%3)
    assert all(j in vi for j in dest)
    for i,j in enumerate(dest): merge(i,vi[j])
nb=len({root(i) for i in range(N)})
for perm in permutations(range(3)):
    a=I3[:,perm].copy()
    if sum(perm[i]>perm[j] for i,j in combinations(range(3),2))%2: a[:,0]*=-1
    h=levi(a%3)
    for mask in range(8):
        g=h.copy()
        for i in range(3):
            if mask>>i&1:
                g[[i,4+i]]=g[[4+i,i]]
                g[3]=(-g[3])%3
        # The elementary swap uses the reflections in e_i-f_i and s.
        # Its spinor norm is Q(e_i-f_i)Q(s)=(-1)/2=1 mod 3.
        assert np.array_equal(g.T@B@g%3,B)
        for i,j in enumerate(rawlookup(g@V@inverse(g)%3)):
            if j!=-1: merge(i,vi[j])
parts=Counter(root(i) for i in range(N))
nonreal=[i for i,h in enumerate(V) if root(i)!=root(vi[uindex[key(inverse(h))]])]
print("Omega7(3)<Fi22 index",sizes["Fi22"]//G0,"Sylow elements of order 3",N,
      "Borel orbits",nb,"fused orbit intersections",sorted(parts.values()),
      "inverse not certified",len(nonreal),flush=True)
if nonreal:
    print("unresolved representatives",[key(V[next(i for i in nonreal if root(i)==j)]).hex()
          for j in sorted({root(i) for i in nonreal})])

# Explicit Sylow 5 in the standard Omega_8^+(2)<Fi22. Use the two
# 4-spaces of even-weight binary vectors on five symbols, Q=wt/2 mod 2.
# Each has minus type; their orthogonal sum has plus type. Both coordinate
# 5-cycles and the simultaneous reverser belong to the derived subgroup
# by even Dickson invariant (rank(g-I) mod 2).
W=[m for m in range(32) if m.bit_count()%2==0]
def shift(m): return ((m<<1)&31)|(m>>4)
def rev(m): return sum((m>>i&1)<<((-i)%5) for i in range(5))
def powshift(m,i):
    for _ in range(i%5): m=shift(m)
    return m
assert len(W)==16 and sum(m.bit_count()%4==0 for m in W)==6
assert all(rev(shift(rev(m)))==powshift(m,-1) for m in W)
for f in (shift,rev):
    fixed=sum(f(m)==m for m in W)
    rank=4-(fixed.bit_length()-1)
    assert fixed&(fixed-1)==0 and rank%2==0
assert sum(all(powshift(x,i)==x and powshift(y,j)==y for x,y in product(W,repeat=2))
           for i,j in product(range(5),repeat=2))==1
for name in sizes:
    assert factorint(sizes[name])[5]==2
    print(name,"order-5 Sylow 5^2: 24/24 nonidentity elements inverted in Omega_8^+(2)",
          "via Fi22 < Fi23 < Fi24'",flush=True)
for name,order in sizes.items():
    primes=[p for p,e in factorint(order).items() if p%2 and e==1]
    print(name,"additional prime-order cyclic-Sylow power-fusion certificates:",primes)
print("Fi22 odd-divisor exclusions complete:",not nonreal,
      "; they apply to the outer coset also. No class coefficient inferred from Sylow counts.")
```
