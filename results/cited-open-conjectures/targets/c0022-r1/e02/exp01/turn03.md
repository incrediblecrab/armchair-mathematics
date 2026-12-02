```python
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

# Look for additional sporadic parents: a bipartite double can have diameter
# >=5 even when its named base has diameter 2, 3 or 4. Allow the cross-sheet
# adjacency to be any nonempty union of base distance relations. Only use
# confirmed connected DR doubles as parents for the requested fusion scan.
# Named base arrays: Brouwer-Cohen-Neumaier, Distance-Regular Graphs;
# Soicher graphs: L. H. Soicher, "Three new distance-regular graphs".
seeds = [
    ("Biggs-Smith",(3,2,2,2,1,1,1),(1,1,1,1,1,1,3)),
    ("Foster",(3,2,2,2,2,1,1,1),(1,1,1,1,2,2,2,3)),
    ("Ivanov-Ivanov-Faradjev",(7,6,4,4,4,1,1,1),(1,1,1,2,4,4,6,7)),
    ("Dodecahedron",(3,2,1,1,1),(1,1,1,2,3)),
    ("Coxeter",(3,2,2,1),(1,1,1,2)),
    ("Tutte 12-cage",(3,2,2,2,2,2),(1,1,1,1,1,3)),
    ("Line of Tutte 12-cage",(4,2,2,2,2,2),(1,1,1,1,1,2)),
    ("Icosahedron",(5,2,1),(1,2,5)),
    ("Klein",(7,4,1),(1,2,7)),
    ("Gosset",(27,10,1),(1,10,27)),
    ("Wells",(5,4,1,1),(1,1,4,5)),
    ("Sylvester",(5,4,2),(1,1,4)),
    ("Perkel",(6,5,2),(1,1,3)),
    ("Conway-Smith",(10,6,4,1),(1,2,6,10)),
    ("Doro",(10,6,4),(1,2,5)),
    ("Livingstone",(11,10,6,1),(1,1,5,11)),
    ("Hall-Janko near octagon",(10,8,8,2),(1,1,4,5)),
    ("Patterson",(280,243,144,10),(1,8,90,280)),
    ("Soicher 486",(56,45,16,1),(1,8,45,56)),
    ("Soicher 5346",(416,315,64,1),(1,32,315,416)),
    ("Large Witt",(30,28,24),(1,3,15)),
    ("Truncated Witt",(15,14,12),(1,1,9)),
    ("Doubly truncated Witt",(7,6,4,4),(1,1,1,6)),
    ("Shortened binary Golay",(23,22,21,20,3,2,1),(1,2,3,20,21,22,23)),
    ("Punctured-shortened binary Golay",(22,21,20,3,2,1),(1,2,3,20,21,22)),
    ("Shortened ternary Golay",(22,20,18,2,1),(1,2,9,20,22)),
]
for name,k,mu in [("Petersen",3,1),("Clebsch",5,2),
                   ("Hoffman-Singleton",7,1),("Gewirtz",10,2),
                   ("M22",16,4),("Higman-Sims",22,6)]:
    seeds.append((name,(k,k-1),(1,mu)))

def matrices(ia):
    bb,cc=ia
    d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[t]-c[t] for t in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        Z=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert not np.any(Z%c[j+1])
        M.append(Z//c[j+1])
    assert np.array_equal(T@M[-1],a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(Z>=0) and np.all(Z.sum(axis=1)==sum(Z[0])) for Z in M)
    assert np.all(sum(M)==sum(M)[0,:])
    return M

def sets(d):
    for k in range(1,(d if d<=12 else 2)+1):
        yield from combinations(range(1,d+1),k)

def recognize(B):
    n=len(B); layers=[[0]]; unseen=set(range(1,n))
    while True:
        t=B[:,layers[-1]].sum(axis=1)
        L=sorted(h for h in unseen if t[h]>0)
        if not L: break
        unseen.difference_update(L); layers.append(L)
    if unseen: return "disconnected",None
    if len(layers)<6: return "small",None
    counts=np.stack([B[:,L].sum(axis=1) for L in layers],axis=1)
    if any(np.any(counts[L]!=counts[L[0]]) for L in layers):
        return "unequal",None
    Q=counts[[L[0] for L in layers]]
    assert all(not Q[i,j] or abs(i-j)<=1 for i,j in np.ndindex(Q.shape))
    return "DR",(tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1))))

doubles=defaultdict(list)
direct={}
tally=Counter()
for name,bb,cc in seeds:
    ia=(bb,cc); M=matrices(ia)
    if len(bb)>=5: direct[ia]=name
    # Block order (old relation, sheet) with all sheet-0 cells first.
    # A row still counts neighbors per vertex, not neighboring cells.
    O=np.zeros_like(M[0])
    for S in sets(len(bb)):
        H=sum(M[j] for j in S)
        status,new=recognize(np.block([[O,H],[H,O]]))
        tally[status]+=1
        if new: doubles[new].append((name,S))
print("DOUBLE SCREEN",len(seeds),"named bases",dict(tally),sum(tally.values()))
for ia,orig in doubles.items():
    print("DR DOUBLE",orig,"IA",ia)

fused=defaultdict(list); tally2=Counter()
for ia in doubles:
    M=matrices(ia)
    for S in sets(len(ia[0])):
        status,new=recognize(sum(M[j] for j in S))
        tally2[status]+=1
        if new: fused[new].append((doubles[ia][0],S))
print("FUSIONS OF DISTINCT DR DOUBLES",dict(tally2),sum(tally2.values()))

# Order theta_1 among all roots, then keep every comparison as a reduced
# polynomial over Q in that isolated root. Include the three priority
# parents separately so their exact near-miss certificates are available.
x=sp.Symbol("x")
def spectral(ia):
    bb,cc=ia; d=len(bb); k=bb[0]; b=bb+(0,); c=(0,)+cc
    a=[k-b[t]-c[t] for t in range(d+1)]
    p,q=1,x-a[0]
    for t in range(1,d+1): p,q=q,sp.expand((x-a[t])*q-b[t-1]*c[t]*p)
    roots=[]
    for f,m in sp.factor_list(q)[1]:
        assert m==1
        for I,e in sp.Poly(f,x).intervals(eps=sp.Rational(1,10**40)):
            assert e==1
            roots.append((I,f))
    roots.sort(key=lambda t:t[0])
    assert len(roots)==d+1 and roots[-1][0]==(k,k)
    assert all(roots[t][0][1]<roots[t+1][0][0] for t in range(d))
    (l,r),f=roots[-2]
    def rem(z): return sp.rem(z,f,x,domain=sp.QQ)
    u=[sp.Integer(1),rem(x/k)]
    for t in range(1,d): u.append(rem(((x-a[t])*u[-1]-c[t]*u[-2])/b[t]))
    assert rem((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j): return rem(i*i*(1-u[j])-j*j*(1-u[i]))
    def sign(z):
        if z==0:return 0
        low=high=0
        for y in sp.Poly(z,x).all_coeffs():
            vals=(l*low,l*high,r*low,r*high)
            low=min(vals)+y; high=max(vals)+y
        assert low>0 or high<0
        return 1 if low>0 else -1
    I=(l,r) if l==r else (sp.floor(1000*l)/1000,sp.ceiling(1000*r)/1000)
    if l!=r: assert sp.Poly(q,x).count_roots(*I)==1
    comp=[]
    for i in range(d//2+1,d-1):
        z,w=D(i,d-1),D(i,d)
        comp.append((i,z,w,sign(z),sign(w)))
    return f,I,comp,sign(D(d-1,d))

for ia in dict.fromkeys(list(direct)+list(fused)):
    f,I,comp,en=spectral(ia)
    print("EXACT",direct.get(ia) or fused[ia],"theta1",f,I,
          "interior (i,D1,D2,sgn1,sgn2)",comp,"endpoint sign",en)
```
