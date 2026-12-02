```python
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
from math import isqrt
import numpy as np
import sympy as s
from sympy.combinatorics import Permutation, PermutationGroup
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

# Reconstruct Mathieu coset actions, without relying on an ATLAS installation.
N = 24
E = tuple(range(N))
FULL = (1 << N) - 1
def cycles(*cc):
    p = list(E)
    for c in cc:
        for i,j in zip(c,c[1:]+c[:1]): p[i-1] = j-1
    return tuple(p)
def mul(p,q): return tuple(p[i] for i in q)
def inv(p): return tuple(p.index(i) for i in E)
def PG(gg): return PermutationGroup([Permutation(list(g)) for g in gg])
g = cycles(list(range(1,24)))
h = cycles([3,17,10,7,9],[4,13,14,19,5],[8,18,11,12,23],[15,20,22,21,16])
z = cycles([1,24],[2,23],[3,12],[4,16],[5,18],[6,10],[7,20],[8,14],
           [9,21],[11,17],[13,22],[15,19])
def smallgens(H):
    R = None
    out = []
    order = H.order()
    for p in H.generators:
        if p.is_identity or (R is not None and R.contains(p)): continue
        out.append(tuple(p.array_form))
        R = PG(out)
        if R.order() == order: break
    return out
M = PG([g,h,z])
assert M.order() == 244823040 and PG([g,h]).order() == 10200960
J = PG([g,h]).stabilizer(22)
assert J.order() == 443520
groups = [("M22",443520,smallgens(J)),("M23",10200960,[g,h]),("M24",244823040,[g,h,z])]

@lru_cache(maxsize=256)
def action(p):
    t = []
    for j in (0,8,16):
        a = [0]*256
        for i in range(1,256):
            v = i & -i
            a[i] = a[i-v] | 1<<p[j+v.bit_length()-1]
        t.append(a)
    A,B,C = t
    def move(x):
        if len(x)==1:
            v=x[0]
            return (A[v&255]|B[(v>>8)&255]|C[v>>16],)
        return tuple(sorted(A[v&255]|B[(v>>8)&255]|C[v>>16] for v in x))
    return move

def components(qq,n):
    if not qq: return np.arange(n)
    q = np.stack(qq,axis=1).astype(np.int32)
    ptr = np.arange(0,q.size+1,q.shape[1],dtype=np.int32)
    mat = csr_matrix((np.ones(q.size,np.int8),q.ravel(),ptr),shape=(n,n))
    return connected_components(mat,directed=False)[1]

def mask(c): return sum(1<<i for i in c)
def bits(v): return [i for i in E if v>>i&1]
# Choose the cyclic orientation of the extended Golay code invariant under h.
for poly in (0xae3,0xc75):
    code = [0]
    for j in range(12): code += [w^(poly<<j) for w in code]
    code = {w|((w.bit_count()&1)<<23) for w in code}
    O = {w for w in code if w.bit_count()==8}
    if len(O)==759 and all(action(p)((w,))[0] in O for w in O for p in (g,h,z)): break
else:
    raise ValueError("No invariant Golay orientation")
D = {w for w in code if w.bit_count()==12}
assert len(D)==2576
trios = {tuple(sorted((a,b,FULL^a^b))) for a,b in combinations(O,2) if not a&b}
sext = defaultdict(list)
for a in O:
    for c in combinations(bits(a),4):
        t = mask(c)
        sext[t].append(t^a)
sextets = {tuple(sorted([t]+v)) for t,v in sext.items()}
assert len(trios)==3795 and len(sextets)==1771 and all(len(v)==6 for v in sextets)
print("code polynomial",hex(poly),"octads, dodecads, trios, sextets",len(O),len(D),len(trios),len(sextets),flush=True)

tot = defaultdict(Counter)
ranks = defaultdict(Counter)
answers = defaultdict(list)
def unions(P,tr,name,tag,X,reps):
    r = len(tr)
    atoms = [tuple(sorted({i,tr[i]})) for i in range(1,r) if i<=tr[i]]
    C = tot[name]
    C["schemes"] += 1
    for m in range(1,min(r-5,len(atoms))+1):
        for aa in combinations(atoms,m):
            I = tuple(j for a in aa for j in a)
            if len(I)>r-5: continue
            C["unions"] += 1
            T = P[list(I)].sum(axis=0)
            L = np.full(r,-1,np.int32)
            L[0]=0
            front = L==0
            d=0
            while True:
                front = T[front].any(axis=0) & (L<0)
                if not front.any(): break
                d+=1
                L[front]=d
            if (L<0).any(): C["disconnected"]+=1; continue
            if d<5: C["short"]+=1; continue
            M = np.stack([T[:,L==j].sum(axis=1) for j in range(d+1)],axis=1)
            B = [M[L==j][0] for j in range(d+1)]
            if any(not (M[L==j]==B[j]).all() for j in range(d+1)):
                C["nonDR"]+=1
                continue
            b = tuple(int(B[j][j+1]) for j in range(d))
            c = tuple(int(B[j][j-1]) for j in range(1,d+1))
            C["DR"]+=1
            answers[b,c].append((name,tag,len(X),r,X[0],tuple(X[reps[i]] for i in I)))

def screen(universe,tag):
    Y=sorted(set(universe))
    idx={x:i for i,x in enumerate(Y)}
    def images(f,Z,index):
        return np.fromiter((index[f(x)] for x in Z),dtype=np.int32,count=len(Z))
    for name,order,gg in groups:
        qq=[images(action(p),Y,idx) for p in gg]
        labels=components(qq,len(Y))
        for orb in np.unique(labels):
            ids=np.flatnonzero(labels==orb)
            n=len(ids)
            if n<6 or n>isqrt(12*order): continue
            assert order%n==0
            X=[Y[j] for j in ids]
            index={x:i for i,x in enumerate(X)}
            q=[np.searchsorted(ids,v[ids]) for v in qq]
            # Schreier transporters and a certified generating set for the base stabilizer.
            U=[None]*n
            U[0]=E
            bfs=[0]
            for i in bfs:
                for p,v in zip(gg,q):
                    j=v[i]
                    if U[j] is None: U[j]=mul(p,U[i]); bfs.append(j)
            assert len(bfs)==n
            target=order//n
            stab=[]
            H=None
            cur=1
            Ui={}
            for i in bfs:
                if cur==target: break
                for p,v in zip(gg,q):
                    j=int(v[i])
                    w=mul(p,U[i])
                    if w==U[j]: continue
                    if j not in Ui: Ui[j]=inv(U[j])
                    w=mul(Ui[j],w)
                    if H is not None and H.contains(Permutation(list(w))): continue
                    stab.append(w)
                    H=PG(stab)
                    cur=int(H.order())
                    assert target%cur==0
                    if cur==target: break
            assert cur==target
            raw=components([images(action(p),X,index) for p in stab],n)
            _,first,row=np.unique(raw,return_index=True,return_inverse=True)
            ordidx=np.argsort(first)
            reps=first[ordidx]
            row=np.argsort(ordidx)[row]
            r=len(reps)
            ranks[name][r]+=1
            if not 6<=r<=12: continue
            assert reps[0]==0 and np.count_nonzero(row==0)==1
            tr=[]
            P=np.zeros((r,r,r),dtype=np.int32)
            for a,j in enumerate(reps):
                p=U[j]
                assert action(p)(X[0])==X[j]
                tr.append(int(row[index[action(inv(p))(X[0])]]))
                dest=row[images(action(p),X,index)]
                P[:,a,:]=np.bincount(r*row+dest,minlength=r*r).reshape(r,r)
            assert all(tr[tr[i]]==i for i in range(r))
            unions(P,tr,name,tag,X,reps)
    print(tag,"completed; cumulative unions",tuple(tot[n]["unions"] for n,_,_ in groups),
          "distinct survivors",len(answers),flush=True)

for k in range(2,6):
    screen(((mask(c),) for c in combinations(E,k)),("subsets",k))
for tag,S in [("octads",O),("dodecads",D)]:
    screen(((w,) for w in S),tag)
    for inside in (True,False):
        screen((tuple(sorted((1<<p,w))) for w in S for p in bits(w if inside else FULL^w)),
               (tag,"marked point",inside))
screen((tuple(sorted((v,FULL^v))) for v in D),"complementary dodecad pairs")
screen(trios,"trios")
screen(sextets,"sextets")
screen((tuple(sorted((a,b))) for a,b in combinations(O,2) if not a&b),"disjoint octad pairs")

def cert(b,c):
    x=s.Symbol("x")
    d,k=len(b),b[0]
    b,c=b+(0,),(0,)+c
    one=s.Poly(1,x,domain=s.QQ)
    lin=lambda v:s.Poly(x-v,x,domain=s.QQ)
    u=[one,lin(0).mul_ground(s.Rational(1,k))]
    prev,chi=one,lin(0)
    for j in range(1,d+1):
        t=lin(k-b[j]-c[j])
        prev,chi=chi,t*chi-b[j-1]*c[j]*prev
        if j<d: u.append((t*u[-1]-c[j]*u[-2]).mul_ground(s.Rational(1,b[j])))
    roots=chi.intervals(eps=s.Rational(1,10**18))
    assert len(roots)==d+1 and all(m==1 for _,m in roots)
    box=roots[-2][0]
    def delta(i,j): return i*i*(one-u[j])-j*j*(one-u[i])
    def value(F):
        l,h=box
        if l==h: return F.eval(l)
        if F.is_zero or F.gcd(chi).count_roots(l,h): return 0
        while True:
            a=b=0
            for v in F.all_coeffs():
                w=(a*l,a*h,b*l,b*h)
                a,b=min(w)+v,max(w)+v
            if a>0 or b<0: return (a,b)
            l,h=chi.refine_root(l,h,eps=(h-l)/8)
    return (s.factor(chi.as_expr()),box,
            [(i,value(delta(i,d-1)),value(delta(i,d))) for i in range(d//2+1,d-1)],
            value(delta(d-1,d)))
for name,_,_ in groups: print(name,"ranks",sorted(ranks[name].items()),"screen",dict(tot[name]))
for (b,c),sources in answers.items():
    print("array",b,c,"number",len(sources),"first coset/relations",sources[0],"certificate",cert(b,c))
```
