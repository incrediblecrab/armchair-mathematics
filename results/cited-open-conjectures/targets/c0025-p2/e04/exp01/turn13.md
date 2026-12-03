```python
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from random import Random
import numpy as np

def add(a,b,k=1): return tuple(x+k*y for x,y in zip(a,b))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
roots = set(product((-1,1), repeat=4))
for k in (1,2):
    for js in combinations(range(4),k):
        for signs in product((-2,2),repeat=k):
            v = [0]*4
            for j,s in zip(js,signs): v[j] = s
            roots.add(tuple(v))
R = sorted(roots)
ix = {r:i for i,r in enumerate(R)}
simple = [(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
def coords(r):
    d = r[0]
    a = (r[1]+d)//2
    b = (r[2]+2*a+d)//2
    return a,b,(r[3]+2*b+d)//2,d
def coroot(r):
    return tuple(c*dot(s,s)//dot(r,r) for c,s in zip(coords(r),simple))
def sigma(r):
    return tuple(sum(c*s[j] for c,s in zip(coroot(r)[::-1],simple)) for j in range(4))
one = tuple(1<<j for j in range(52))
def lin(a,v):
    ans = 0
    while v:
        t = v&-v
        ans ^= a[t.bit_length()-1]
        v ^= t
    return ans
def times(a,b): return tuple(lin(a,v) for v in b)
def xroot(r):
    col = list(one)
    for i,s in enumerate(R):
        if s==tuple(-t for t in r):
            col[i] ^= 1<<ix[r]
            for j,v in enumerate(coroot(r)):
                if v%2: col[i] ^= 1<<(48+j)
        elif s!=r:
            p = 0
            while add(s,r,-p-1) in roots: p+=1
            j = 1
            while (v:=add(s,r,j)) in roots:
                if comb(p+j,j)%2: col[i] ^= 1<<ix[v]
                j+=1
    for j,s in enumerate(simple):
        if (2*dot(r,s)//dot(s,s))%2: col[48+j] ^= 1<<ix[r]
    return tuple(col)
X = {r:xroot(r) for r in R}
def weyl(r): return times(X[r],times(X[tuple(-v for v in r)],X[r]))
def orbit(seed,gens,act):
    todo,seen = [seed],{seed:0}
    for v in todo:
        for s in gens:
            w = act(s,v)
            if w not in seen:
                seen[w] = len(todo)
                todo.append(w)
    return todo,seen
a,b,c,d = simple
bc = times(weyl(b),weyl(c))
pairs,_ = orbit((one,one),[(X[r],X[sigma(r)]) for r in (b,c,add(b,c),add(b,c,2))],
                lambda s,v:(times(s[0],v[0]),times(s[1],v[1])))
u23 = next(s for s,t in pairs if s==t and times(s,s)!=one)
gens = [times(X[a],X[d]),u23,times(weyl(a),weyl(d)),times(bc,bc)]
pts,idx = orbit(1<<ix[max(R,key=lambda r:sum(coords(r)))],gens,lin)
G = [np.array([idx[lin(s,v)] for v in pts],dtype=np.uint16) for s in gens]
move, = (i for i in [2,3] if G[i][0]!=0)
panel,_ = orbit(0,[G[0],G[1],G[move]],lambda s,v:int(s[v]))
blocks,_ = orbit(tuple(sorted(panel)),G,lambda s,v:tuple(sorted(int(s[j]) for j in v)))
blocks = np.array(blocks,dtype=np.uint16)
n,N = len(pts),17971200
assert (n,len(blocks))==(1755,2925)
I = np.arange(n,dtype=np.uint16)
def inv(g):
    v = np.empty_like(g)
    v[g] = I
    return v
rng = Random(2925)
alpha = G+[inv(g) for g in G]
def word():
    v = I
    for _ in range(24): v = rng.choice(alpha)[v]
    return v
S = []
for _ in range(6):
    u,v = word(),word()
    S.append(inv(u)[inv(v)[u[v]]])

T = np.empty((n,n),dtype=np.uint16)
T[0] = I
todo, seen = [0],{0}
for i in todo:
    for s in S:
        j = int(s[i])
        if j not in seen:
            seen.add(j)
            todo.append(j)
            T[j] = s[T[i]]
assert len(todo)==n
back = np.empty_like(T)
back[np.arange(n)[:,None],T] = I
HH,known,hgens = [I.tobytes()],{I.tobytes()},[]
for i in todo:
    for s in S:
        h = back[s[i]][s[T[i]]]
        if h.tobytes() in known: continue
        hgens.append(h)
        for raw in HH:
            p = np.frombuffer(raw,dtype=np.uint16)
            for z in hgens:
                w = z[p].tobytes()
                if w not in known:
                    HH.append(w)
                    known.add(w)
        assert (N//n)%len(HH)==0
        if n*len(HH)==N: break
    if n*len(HH)==N: break
assert n*len(HH)==N
H = np.frombuffer(b''.join(HH),dtype=np.uint16).reshape(-1,n)
del HH,known
base = [0]
stab = np.arange(len(H))
while len(stab)>1:
    j = int((H[stab]==I).sum(axis=0).argmin())
    base.append(j)
    stab = stab[H[stab,j]==j]
print("Tits group: exact decomposition x=T[j]h, factors",n,len(H),"base",base,flush=True)

def transport(g,t):
    # Count x with xg=tx. On 0 this means h(g(0))=T[j]^{-1}(t(j)).
    # Testing the remaining base points suffices for equality in the group.
    lhs = H[:,g[0]]
    rhs = back[I,t]
    ix = np.argsort(lhs)
    cut = np.searchsorted(lhs[ix],np.arange(n+1))
    count = 0
    for v in np.intersect1d(lhs,rhs):
        js = np.flatnonzero(rhs==v)
        hs = ix[cut[v]:cut[int(v)+1]]
        j,h = np.repeat(js,len(hs)),np.tile(hs,len(js))
        for b in base[1:]:
            keep = T[j,H[h,g[b]]]==t[T[j,H[h,b]]]
            j,h = j[keep],h[keep]
            if not len(j): break
        count += len(h)
    return count

def powers(g):
    pw = [I]
    v = g
    while not np.array_equal(v,I):
        pw.append(v)
        v = g[v]
    return pw

def marks(g):
    return (int(np.count_nonzero(g==I)),
            int(np.all(np.sort(g[blocks],axis=1)==blocks,axis=1).sum()))

cols = []
sigs = defaultdict(list)
def signature(pw):
    return (len(pw),tuple(marks(pw[j%len(pw)]) for j in range(1,len(pw)+1) if len(pw)%j==0))
def identify(pw,sig):
    for i in sigs[sig]:
        if any(transport(pw[len(pw)>1],t) for t in cols[i][1]):
            return i
    return None

sigs[signature([I])].append(0)
cols.append(([I],[I],N,1,marks(I)))
total = 1
for trial in range(3000):
    if total==N: break
    g = H[rng.randrange(len(H))]
    if trial%3: g = T[rng.randrange(n)][g]
    pp = powers(g)
    for k in range(2,len(pp)+1):
        if len(pp)%k: continue
        pw = pp[::len(pp)//k]
        sig = signature(pw)
        if sigs[sig] and trial<60: continue
        if identify(pw,sig) is not None: continue
        prim = [t for j,t in enumerate(pw) if gcd(j,k)==1]
        normal = sum(transport(pw[1],t) for t in prim)
        assert normal%k==0 and N%normal==0
        weight = (N//normal)*len(prim)
        total += weight
        assert total<=N
        sigs[sig].append(len(cols))
        cols.append((pw,prim,normal,weight,marks(pw[1])))
assert total==N,(total,N)
perm = sorted(range(len(cols)),key=lambda i:(len(cols[i][0]),cols[i][-1],i))
renum = {i:j for j,i in enumerate(perm)}
x = []
table = []
for j,i in enumerate(perm):
    pw,prim,norm,weight,marks2 = cols[i]
    k = len(pw)
    divclasses = {}
    row = [0]*len(cols)
    for h in range(1,k+1):
        if k%h: continue
        subpw = pw[::k//h]
        sig = signature(subpw)
        found = sigs[sig][0] if len(sigs[sig])==1 else identify(subpw,sig)
        assert found is not None
        a = renum[found]
        divclasses[h] = a
        row[a],r = divmod(cols[found][2],k)
        assert not r
    assert not any(row[j+1:])
    w,r = divmod(N-sum(z*t for z,t in zip(row,x)),row[j])
    assert not r and w==weight
    x.append(w)
    table.append((k,norm,w,*marks2,tuple(divclasses.values())))
assert sum(x)==N
print("Complete Tits cyclic columns, zero-based; (order, normalizer, weight, mark1755, mark2925, divisor columns in increasing order):")
for j,r in enumerate(table): print(j,r)
for k in (3,4):
    assert sum(r[2]*r[k] for r in table)==N
    D = sum(r[2] for r in table if not r[k])
    print("Coset index",table[0][k],"D",D,"delta",Fraction(D,N),"margin",89*N-325*D)
# These are lower bounds only, requiring no assumption about fusion of
# cyclic classes of the same order. The spectra are from the abstract
# maximal subgroups; for the 5-local subgroup use even its order alone.
for label,possible in [
    ("L3(3):2", {1,2,3,4,6,8,12,13}), ("L2(25)",{1,2,3,4,5,6,12,13}),
    ("Aut(A6)",{1,2,3,4,5,6,8,10}), ("5^2:4A4",{r[0] for r in table if 1200%r[0]==0})]:
    omitted = [(j,r[2]) for j,r in enumerate(table) if r[0] not in possible]
    print(label,"order-only omitted columns",omitted,
          "lower bound",Fraction(sum(w for _,w in omitted),N))
```
