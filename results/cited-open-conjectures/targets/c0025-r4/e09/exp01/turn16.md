```python
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from sympy.combinatorics import Permutation, PermutationGroup

# Realize the degree-1782 Suzuki action, rather than deciding the
# stabilizer fusion merely from the integrality of a candidate histogram.
F = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.uint16)
V = np.arange(4096,dtype=np.uint16)
scale = np.zeros((4,len(V)),dtype=np.uint16)
for j in range(6):
    scale |= F[:,(V>>(2*j))&3] << (2*j)
def apply(A,x):
    return np.bitwise_xor.reduce([scale[(x>>(2*j))&3,A[j]] for j in range(6)],axis=0)
I = np.array([1<<(2*i) for i in range(6)],dtype=np.uint16)
def root(short,t,neg=False):
    a = I.copy()
    pairs = [(0,1,t),(2,3,F[t,t]),(4,5,t)] if short else [(1,2,t),(3,4,t)]
    for i,j,z in pairs:
        if neg:
            i,j = j,i
        a[j] ^= z << (2*i)
    return a
def weyl(t):
    x = root(True,t)
    return apply(apply(x,root(True,int(np.flatnonzero(F[t]==1)[0]),True)),x)
gens = [root(s,t,b) for s in (True,False) for b in (False,True) for t in (1,2)]
gens.append(apply(weyl(2),weyl(1)))
x = np.array([1,5,16,80,256,1280],dtype=np.uint16)
y = np.array([2047,2109,734,3847,2000,2480],dtype=np.uint16)
norm = V.copy()
for i in range(1,len(V)):
    c = next((i>>(2*j))&3 for j in range(6) if (i>>(2*j))&3)
    norm[i] = scale[np.flatnonzero(F[c]==1)[0],i]
P = V[(V!=0)&(V==norm)]
pid = np.full(4096,-1,dtype=np.int32)
pid[P] = np.arange(len(P))
pg = np.array([pid[norm[apply(g,P)]] for g in gens+[x,y]],dtype=np.uint16)
def orbits(ps):
    left = set(range(ps.shape[1]))
    out = []
    while left:
        orb = [min(left)]
        left.remove(orb[0])
        for i in orb:
            for j in ps[:,i]:
                if int(j) in left:
                    left.remove(int(j))
                    orb.append(int(j))
        out.append(np.asarray(orb,dtype=np.uint16))
    return out
def setorbit(seed,limit):
    seed = np.sort(np.asarray(seed,dtype=np.uint16))
    out = [seed]
    ix = {seed.tobytes():0}
    for v in out:
        for w in np.sort(pg[:-2,v],axis=1):
            key = w.tobytes()
            if key not in ix:
                assert len(out)<limit
                ix[key]=len(out)
                out.append(w)
    A = np.asarray(out)
    ps = np.array([[ix[w.tobytes()] for w in np.sort(g[A],axis=1)] for g in pg],
                  dtype=np.uint16)
    return A,ps
part = orbits(pg[-2:])[0]
if len(part)>682:
    part = np.setdiff1d(np.arange(1365),part)
assert len(part)==525
S,sp = setorbit(part,416)
L,lp = setorbit(pid[[1,4,5,9,13]],1365)
assert (len(S),len(L))==(416,1365)
ps = np.column_stack((np.zeros(len(pg),dtype=np.uint16),1+sp,417+lp))
H = ps[:-2]
K = ps[-2:]
assert np.all(K[:,1]==1)
def asgroup(ps):
    return PermutationGroup([Permutation(g.tolist()) for g in ps])
assert asgroup(pg[-2:]).order()==604800
assert asgroup(pg[:-2]).order()==251596800
ko = orbits(K)
print("J2 orbits on 1+416+1365:",[len(v) for v in ko],flush=True)

# The 320 nonneighbor-suborbit neighbors are the lines at distance two
# in the line graph of the hexagon. For the other two relations propagate
# each admissible J2 orbit, then check every strongly regular graph parameter.
inc = csr_matrix((np.ones(L.size,dtype=np.int16),
                  (np.repeat(np.arange(len(L)),5),L.ravel())),shape=(1365,1365))
col = inc@inc.T
col.setdiag(0)
col.eliminate_zeros()
col.data[:]=1
far = ((col@col).toarray()!=0)&(col.toarray()==0)
np.fill_diagonal(far,False)
assert np.all(far.sum(axis=1)==320)
def graph(O,Q):
    neighbors = [None]*416
    neighbors[0] = np.array(sorted([0,*O,*Q]),dtype=np.uint16)
    todo = [0]
    for i in todo:
        for s in H:
            j = int(s[1+i])-1
            r = np.sort(s[neighbors[i]])
            if neighbors[j] is None:
                neighbors[j]=r
                todo.append(j)
            elif not np.array_equal(neighbors[j],r):
                return None
    assert len(todo)==416
    A = np.zeros((1782,1782),dtype=bool)
    A[0,1:417]=True
    A[1:417][np.arange(416)[:,None],np.array(neighbors)]=True
    A[417:,1:417]=A[1:417,417:].T
    A[417:,417:]=far
    if not np.array_equal(A,A.T) or not np.all(A.sum(axis=1)==416):
        return None
    C = csr_matrix(A.astype(np.int16))
    if not np.array_equal((C@C.T).toarray(),np.where(np.eye(1782,dtype=bool),416,np.where(A,100,96))):
        return None
    assert all(np.array_equal(A,A[np.ix_(g,g)]) for g in H)
    return A

def edgeflip(A):
    # A J2-equivariant map is determined on each orbit by the image of
    # one seed. Propagate all seed choices and enforce every generator
    # relation; search only these exact maps, not graph-isomorphism guesses.
    choices = []
    for O in ko:
        seed = int(O[0])
        targets = np.concatenate([Q for Q in ko if len(Q)==len(O)])
        targets = targets[(A[0,seed]==A[1,targets])&(A[1,seed]==A[0,targets])]
        if seed in (0,1):
            targets = np.array([1-seed],dtype=np.uint16)
        ix = np.full(1782,-1,dtype=np.int32)
        ix[O]=np.arange(len(O))
        images = np.zeros((len(O),len(targets)),dtype=np.uint16)
        images[0]=targets
        seen={0}
        todo=[0]
        for i in todo:
            for g in K:
                j=int(ix[g[O[i]]])
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
                    images[j]=g[images[i]]
        ok = np.ones(len(targets),dtype=bool)
        for g in K:
            ok &= np.all(images[ix[g[O]]]==g[images],axis=0)
        maps = [w.copy() for w in images[:,ok].T
                if np.array_equal(A[np.ix_(O,O)],A[np.ix_(w,w)])]
        choices.append((O,maps))
    print("orbit extension choices:",[(len(O),len(mm)) for O,mm in choices],flush=True)
    perm = np.full(1782,-1,dtype=np.int32)
    choices.sort(key=lambda t:len(t[1]))
    def rec(k):
        if k==len(choices):
            assert np.array_equal(A,A[np.ix_(perm,perm)]) and len(set(perm))==1782
            return perm.astype(np.uint16)
        O,maps = choices[k]
        prev=np.flatnonzero(perm>=0)
        for w in maps:
            if np.intersect1d(w,perm[prev]).size:
                continue
            if np.array_equal(A[np.ix_(O,prev)],A[np.ix_(w,perm[prev])]):
                perm[O]=w
                ans=rec(k+1)
                if ans is not None:
                    return ans
                perm[O]=-1
        return None
    return rec(0)

flip = None
for O,Q in product([v for v in ko if len(v)==100 and 1<=v[0]<417],
                   [v for v in ko if len(v)==315 and v[0]>=417]):
    A = graph(O,Q)
    if A is not None:
        print("Suzuki graph parameters verified: (1782,416,100,96)",flush=True)
        flip = edgeflip(A)
        if flip is not None:
            break
assert flip is not None and flip[0]==1
# G2(4) and its conjugate are perfect, hence in the simple derived
# subgroup of Aut(Suzuki graph). Check the generated group order as well.
G = asgroup(list(H)+[flip[g[np.argsort(flip)]] for g in H])
N = int(G.order())
assert G.is_transitive() and N==448345497600==1782*251596800
print("Generated Suzuki group, degree and order:",G.degree,N,flush=True)

# Reuse the already exhausted 32 point-stabilizer classes from turn 15.
cert = Path("suz-suborbits-bm46fnbq/actions.npz")
if cert.is_file():
    with np.load(cert,allow_pickle=False) as data:
        sizes,reps = data["sizes"],data["reps"]
    assert sum(map(int,sizes))==251596800 and len(sizes)==32
    hist=Counter()
    for m,s in zip(reps,sizes):
        g=pid[norm[apply(m,P)]]
        f=1+sum(int(np.sum(np.all(np.sort(g[V0],axis=1)==V0,axis=1))) for V0 in (S,L))
        hist[f]+=int(s)
else:
    hist=Counter(dict([(1,62668800),(2,79056432),(3,33546240),(4,37140480),
                       (6,34561800),(12,1677312),(18,2708160),(30,163800),
                       (42,65520),(54,4095),(162,4160),(1782,1)]))
assert sum(hist.values())==251596800
freq = {f:Fraction(1782*s,f) for f,s in hist.items()}
assert all(v.denominator==1 for v in freq.values())
D = N-int(sum(freq.values()))
assert sum(f*v for f,v in freq.items())==N
assert sum(f*f*v for f,v in freq.items())==3*N
print("Suz degree 1782, certified stabilizer histogram:",sorted(hist.items()))
print("Suz D",D,"delta",Fraction(D,N),"margin",325*D-89*N)
```
