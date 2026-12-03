```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, prod
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

N = 3265920

# Check the simple-socle completeness step. For classical groups the
# defining-characteristic part bounds the ranks and field exponents.
def candidate(name,n):
    if n < N and N % n == 0:
        print("proper simple order divisor:",name,n,flush=True)
for d in range(5,12):
    candidate(f"A{d}",factorial(d)//2)
for ell,e in ((2,7),(3,6),(5,1),(7,1)):
    for f in range(1,e+1):
        q = ell**f
        for d in range(2,7):
            u = d*(d-1)//2
            if f*u>e:
                continue
            if d>2 or q>3:
                candidate(f"PSL({d},{q})",
                          q**u*prod(q**i-1 for i in range(2,d+1))//gcd(d,q-1))
            if d>=3 and (d,q)!=(3,2):
                candidate(f"PSU({d},{q})",
                          q**u*prod(q**i-(-1)**i for i in range(2,d+1))//gcd(d,q+1))
        for m in range(2,5):
            if f*m*m<=e and (m,q)!=(2,2):
                candidate(f"PSp/O-odd rank {m} q={q}",
                          q**(m*m)*prod(q**(2*i)-1 for i in range(1,m+1))//gcd(2,q-1))
        # Type D in nonexceptional rank has defining p-exponent at least 12.
        if f*6<=e:
            n=q**6*(q**6-1)*(q**2-1)
            candidate(f"G2({q}) derived",n//(2 if q==2 else 1))
        if ell==2 and f%2 and f>=3 and 2*f<=e:
            candidate(f"Sz({q})",q*q*(q*q+1)*(q-1))
        if ell==3 and f%2 and 3*f<=e:
            n=q**3*(q**3+1)*(q-1)
            candidate(f"Ree({q}) derived",n//(3 if q==3 else 1))
for name,n in (("M11",7920),("M12",95040),("J1",175560),
               ("M22",443520),("J2",604800)):
    candidate(name,n)

# Show that PSL2(8) would appear in the (7,2) scan. The field is
# F2[X]/(X^3+X+1); the ninth projective point is infinity.
def mul(x,y):
    z=0
    while y:
        if y&1:
            z^=x
        x<<=1
        if x&8:
            x^=11
        y>>=1
    return z
recip={x:next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8)}
def mob(a,b,c,d):
    assert mul(a,d)^mul(b,c)==1
    v=[]
    for x in range(9):
        n,h=(a,c) if x==8 else (mul(a,x)^b,mul(c,x)^d)
        v.append(mul(n,recip[h]) if h else 8)
    return Permutation(v)
g7=mob(2,0,0,recip[2])
for s in range(2,8):
    t=mob(s,1,1^mul(s,s),s)
    if t.order()==2 and PermutationGroup([t,g7]).order()==504:
        print("PSL2(8) (7,2) generators",g7.array_form,t.array_form,flush=True)
        break
else:
    raise AssertionError("PSL2(8) generation not verified")

for d,h in ((5,60),(6,360),(7,2520)):
    r=7 if d==7 else 5
    a=Permutation(list(range(1,r))+[0]+list(range(r,d)))
    found=False
    for i,j,k,l in combinations(range(d),4):
        for v,w in ((j,k),(k,j),(l,j)):
            z=({j,k,l}-{v,w}).pop()
            tr=list(range(d))
            tr[i],tr[v],tr[w],tr[z]=v,i,z,w
            t=Permutation(tr)
            if PermutationGroup([a,t]).order()==h:
                print(f"A{d} ({r},2) generators",a.array_form,tr,flush=True)
                found=True
                break
        if found:
            break
    assert found
# GL3(2)=PSL2(7) on its seven nonzero vectors.
a=Permutation([((i<<1) ^ (11 if i&4 else 0))-1 for i in range(1,8)])
assert a.order()==7
for i in range(3):
    for j in range(3):
        if i!=j:
            t=Permutation([(v^(((v>>i)&1)<<j))-1 for v in range(1,8)])
            if PermutationGroup([a,t]).order()==168:
                break
    else:
        continue
    break
assert PermutationGroup([a,t]).order()==168
print("PSL2(7) (7,2) generators",a.array_form,t.array_form,flush=True)

p=3**np.arange(6,dtype=np.int64)
b=729**np.arange(6,dtype=np.int64)
V=(np.arange(729)[:,None]//p%3).astype(np.int16)
neg=((-V%3)@p).astype(np.int16)
I=np.eye(6,dtype=np.int16)
J=I+np.ones_like(I)
Ji=(2*I-J)%3
B=np.column_stack((I,-np.ones(6,dtype=np.int16)))%3
def pack(R):
    return np.where((R[...,0]>neg[R[...,0]])[...,None],neg[R],R)@b
def mat(K):
    return V[np.asarray(K)[...,None]//b%729]
def key(M):
    return pack((M%3)@p)
def inv(M):
    return J@M.T@Ji%3
def close_maps(seed,perms):
    front=seen=np.array([seed],dtype=int)
    while len(front):
        u=np.unique(np.concatenate([g[front] for g in perms]))
        front=np.setdiff1d(u,seen,assume_unique=True)
        seen=np.union1d(seen,front)
    return seen
idkey=int(key(I))
for tag,r,ak,tk,h in (
    ("PSp4(3)",5,50039174184864228,1195454067862651,25920),
    ("PSU3(3)",7,83469891319922988,725773950571519,6048),
    ("PSL3(4)",7,83469891319922988,302027981914503,20160)
):
    gens=[mat(ak),mat(tk)]
    front=S=np.array([idkey],dtype=np.int64)
    while len(front):
        M=mat(front)
        u=np.unique(np.concatenate([key(M@g) for g in gens]))
        front=np.setdiff1d(u,S,assume_unique=True)
        S=np.union1d(S,front)
    assert len(S)==h
    M=mat(S)
    def loc(K):
        ind=np.searchsorted(S,K)
        assert np.array_equal(S[ind],K)
        return ind
    ix=np.arange(h)
    perms=[loc(key(inv(g)@M%3@g)) for g in gens]
    graph=coo_matrix((np.ones(2*h,dtype=bool),(np.tile(ix,2),np.concatenate(perms))),shape=(h,h))
    nc,lab=connected_components(graph,directed=False)
    ident=int(loc(np.array(idkey)))
    # Every nonidentity conjugacy class generates the entire group.
    for cl in range(nc):
        if cl==lab[ident]:
            continue
        members=ix[lab==cl]
        span=np.array([ident])
        actions=[]
        while len(span)<h:
            avail=np.setdiff1d(members,span,assume_unique=True)
            assert len(avail)>0,(tag,cl,len(span))
            actions.append(loc(key(M@M[avail[0]])))
            span=close_maps(ident,actions)
    print(tag,"simple (r,2)-generated copy, order",h,"classes",nc,flush=True)

# Independent minimum certificate: G-orbit of the unordered seven
# projective points <e_i-1> in the orthogonal deleted module.
def refl(Y,v):
    return (Y+((Y@v)*int(v@v)%3)[:,None]*v)%3
w,z=(np.array(r,dtype=np.int16) for r in ([1,2,0,0,0,0,0],[1,1,1,1,2,0,0]))
G=[B[:,[1,2,3,4,5,6]],B[:,[1,2,0,3,4,5]],refl(refl(B,w),z)[:,:6]]
X=np.column_stack((V,-V.sum(axis=1)%3))
pts=np.flatnonzero((np.arange(729)<neg)&((X*X).sum(axis=1)%3==0))
lookup=np.full(729,-1,dtype=np.int16)
lookup[pts]=lookup[neg[pts]]=np.arange(len(pts))
def pointperm(M):
    s=lookup[((V[pts]@M)%3)@p]
    assert np.array_equal(np.sort(s),np.arange(112))
    return s
pi=[pointperm(g) for g in G]
seed=tuple(sorted(map(int,lookup[((np.eye(7,dtype=np.int16)-1)[:,:6]%3)@p])))
assert len(set(seed))==7 and min(seed)>=0
queue=deque([seed])
omega={seed}
while queue:
    s=queue.popleft()
    for g in pi:
        u=tuple(sorted(map(int,g[list(s)])))
        if u not in omega:
            omega.add(u)
            queue.append(u)
assert len(omega)==1296
O=np.array(sorted(omega))
reps=[50054432356593028,2467351071268362,16630614584489070,33384770672472837,
      22102791104213734,98709214496552184,10125211798124413,32018312096308481,
      105307919560018391,76628063097758057,84250498627310325,108400530370453084,
      145015637888969404,56686793024801152,78692213312918407,63350767412318317,
      4066679737675779,56654808420506194,76027104760828786,116202226162977189]
sizes=[1,653184,408240,34020,2835,466560,466560,90720,3360,120960,120960,560,
       40320,120960,120960,272160,45360,204120,90720,3360]
fix=[int(np.all(np.sort(pointperm(mat(k))[O],axis=1)==O,axis=1).sum()) for k in reps]
D=sum(s for f,s in zip(fix,sizes) if not f)
assert sum(sizes)==N and sum(f*s for f,s in zip(fix,sizes))==N and D==1338260
print("coordinate A7 degree",len(O),"class fixed point counts",fix,
      "missed class sizes",[s for f,s in zip(fix,sizes) if not f],
      "D",D,"delta",Fraction(D,N),"gap",Fraction(D,N)-Fraction(89,325),
      "325D-89N",325*D-89*N,flush=True)
```
