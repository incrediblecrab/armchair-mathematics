```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

# Higman-Sims graph: infinity, 22 letters, 77 hexads of S(3,6,22).
shift = list(range(1,23)) + [0,23]
inv = [23] + [(-pow(j,-1,23)) % 23 for j in range(1,23)] + [0]
tr = [0,3,2,1,19,5,13,18,8,9,10,11,12,6,17,22,20,14,7,4,16,23,15,21]
M24 = PermutationGroup([Permutation(g) for g in (shift,inv,tr)])
M22 = M24.stabilizer(23).stabilizer(22)
poly = sum(1 << i for i in [11,9,7,6,5,1,0])
ws = [0]
for j in range(12):
    ws += [w ^ (poly << j) for w in ws]
ws = [w | ((w.bit_count() & 1) << 23) for w in ws]
blocks = sorted(w & ((1<<22)-1) for w in ws if w.bit_count()==8 and w>>22==3)
assert len(blocks)==77 and M22.order()==443520
n = 100
ALL = (1<<n)-1
I = bytes(range(n))
adj = [0]*n
def join(i,j):
    adj[i] |= 1<<j
    adj[j] |= 1<<i
def bits(w):
    while w:
        b = w & -w
        yield b.bit_length()-1
        w ^= b
for i in range(22):
    join(0,i+1)
for j,w in enumerate(blocks,23):
    for i in bits(w):
        join(i+1,j)
    for k in range(23,j):
        if not (w & blocks[k-23]):
            join(k,j)
assert all(a.bit_count()==22 for a in adj)
assert all((adj[i]&adj[j]).bit_count()==(0 if adj[i]>>j&1 else 6)
           for i,j in combinations(range(n),2))
def image(p,w):
    return sum(1<<p[i] for i in bits(w))
def tab(p):
    return p+bytes(range(len(p),256))
def inverse(p):
    q = bytearray(len(p))
    for j,k in enumerate(p):
        q[k]=j
    return bytes(q)
def lift(g):
    g = g.array_form
    return bytes([0]+[1+g[j] for j in range(22)]+
                 [23+blocks.index(image(g,w)) for w in blocks])
def isaut(p):
    return all(image(p,w)==adj[p[i]] for i,w in enumerate(adj))

# Find just one graph automorphism that moves infinity. Paired equitable
# partitions prune the search; its returned bijection is checked directly.
def mover(cells):
    while True:
        oldlen = len(cells)
        for A,B in cells[:]:
            if len(cells)==n:
                break
            nxt = []
            for X,Y in cells:
                if X.bit_count()==1:
                    if (adj[X.bit_length()-1]&A).bit_count() != (adj[Y.bit_length()-1]&B).bit_count():
                        return None
                    nxt.append((X,Y))
                    continue
                left,right = defaultdict(int),defaultdict(int)
                for x in bits(X):
                    left[(adj[x]&A).bit_count()] |= 1<<x
                for y in bits(Y):
                    right[(adj[y]&B).bit_count()] |= 1<<y
                if left.keys()!=right.keys() or any(v.bit_count()!=right[k].bit_count() for k,v in left.items()):
                    return None
                nxt.extend((v,right[k]) for k,v in left.items())
            cells=nxt
        if len(cells)==oldlen:
            break
    if len(cells)==n:
        p = bytearray(n)
        for x,y in cells:
            p[x.bit_length()-1]=y.bit_length()-1
        return bytes(p) if isaut(p) else None
    _,j = min((X.bit_count(),j) for j,(X,Y) in enumerate(cells) if X.bit_count()>1)
    X,Y=cells[j]
    b=X & -X
    for y in bits(Y):
        c=1<<y
        ans=mover(cells[:j]+[(b,c),(X^b,Y^c)]+cells[j+1:])
        if ans is not None:
            return ans
    return None

s=mover([(1,2),(ALL^1,ALL^2)])
assert s is not None and s[0]==1
mg=[lift(g) for g in M22.generators]
gens=mg+[inverse(s).translate(tab(g)).translate(tab(s)) for g in mg]
assert all(isaut(g) for g in gens)
K=PermutationGroup([Permutation(list(g)) for g in gens])
N=int(K.order())
assert N==44352000 and K.is_transitive()
print("HS order",N,"graph mover",s.hex(),flush=True)
# Greedily shorten the generating set for reuse in subsequent runs.
gs=[]
P=PermutationGroup([Permutation(list(I))])
for g in gens:
    h=Permutation(list(g))
    if not P.contains(h):
        gs.append(h)
        P=PermutationGroup(gs)
assert P.order()==N
print("HS degree-100 generators, bytes.fromhex:",[bytes(g.array_form).hex() for g in gs],flush=True)

def cycles(x):
    seen=bytearray(n)
    out=[]
    for a in range(n):
        if seen[a]:
            continue
        c=[]
        while not seen[a]:
            seen[a]=1
            c.append(a)
            a=x[a]
        out.append(c)
    return sorted(out,key=lambda c:-len(c))
def powcycles(cs,e):
    y=bytearray(n)
    for c in cs:
        d=len(c)
        for j,i in enumerate(c):
            y[i]=c[(j+e)%d]
    return bytes(y)
def signature(cs):
    # This invariant is independent of the choice of cyclic generator.
    masks=[sum(1<<i for i in c) for c in cs]
    return tuple(sorted((len(c),tuple(sorted((len(t),(adj[c[0]]&w).bit_count())
                                            for t,w in zip(cs,masks))))
                        for c in cs))
def chain(x,cs):
    seq=[(u,c[j-1] if j else -1) for c in cs for j,u in enumerate(c)]
    # Only a base is needed, not all 100 redundant base points.
    _, sg=P.schreier_sims_incremental(base=[u for u,_ in seq[:20]])
    strong=[bytes(g.array_form) for g in sg]
    stages=[]
    prod=1
    for u,prev in seq:
        if all(g==I for g in strong):
            break
        T={u:I}
        q=deque([u])
        tables=[tab(g) for g in strong]
        while q:
            k=q.popleft()
            for g,t in zip(strong,tables):
                v=g[k]
                if v not in T:
                    T[v]=T[k].translate(t)
                    q.append(v)
        stages.append((u,prev,T))
        prod*=len(T)
        strong=[g for g in strong if g[u]==u]
    assert prod==N
    return stages
def transport(x,S,y,first):
    ty=tab(y)
    def rec(j,t):
        tt=tab(t)
        if j==len(S):
            return int(x.translate(tt)==t.translate(ty))
        u,prev,T=S[j]
        if prev<0:
            hs=T.values()
        else:
            h=T.get(t.index(y[t[prev]]))
            if h is None:
                return 0
            hs=(h,)
        ans=0
        for h in hs:
            ans+=rec(j+1,h.translate(tt))
            if first and ans:
                return 1
        return ans
    return rec(0,I)

rng=Random(87)
candidates=defaultdict(list)
rawshapes=Counter()
for j in range(5500):
    x=bytes(P.coset_unrank(rng.randrange(N)).array_form)
    cs=cycles(x)
    sig=signature(cs)
    rawshapes[sig]+=1
    if len(candidates[sig])<6:
        candidates[sig].append(x)
        d=lcm(*(len(c) for c in cs))
        if rawshapes[sig]==1:
            for e in range(2,d):
                if d%e==0:
                    y=powcycles(cs,e)
                    candidates[signature(cycles(y))].append(y)
rows=[(I,1,N,N,1,1)]
known=defaultdict(list)
def consider(x,check):
    cs=cycles(x)
    d=lcm(*(len(c) for c in cs))
    if d==1:
        return
    sig=signature(cs)
    units=[e for e in range(1,d) if gcd(e,d)==1]
    ys=[powcycles(cs,e) for e in units]
    if check and any(any(transport(z,S,y,True) for y in ys) for z,S in known[sig]):
        return
    S=chain(x,cs)
    cent=transport(x,S,x,False)
    aut=1+sum(transport(x,S,y,True) for y in ys[1:])
    norm=cent*aut
    assert cent and N%norm==0 and len(units)%aut==0
    mass=N//norm*len(units)
    rows.append((x,d,cent,norm,len(units)//aut,mass))
    known[sig].append((x,S))
for sig,v in candidates.items():
    consider(v[0],False)
if sum(r[-1] for r in rows)!=N:
    for sig,v in candidates.items():
        for x in v[1:]:
            consider(x,True)
            if sum(r[-1] for r in rows)==N:
                break
        if sum(r[-1] for r in rows)==N:
            break
rows.sort(key=lambda r:(r[1],r[2],r[0]))
print("HS rational classes: id, order, centralizer, cyclic normalizer, number of ordinary classes, generator count, natural cycle shape",flush=True)
for j,(x,d,c,no,sp,mass) in enumerate(rows):
    print(j,d,c,no,sp,mass,sorted(Counter(map(len,cycles(x))).items()))
print("mass deficit",N-sum(r[-1] for r in rows),flush=True)
assert sum(r[-1] for r in rows)==N
def report(label,miss,exact):
    D=sum(rows[i][-1] for i in miss)
    print(label,"exact" if exact else "lower bound","missed",miss,"D",D,
          "delta",Fraction(D,N),"325D-89|G|",325*D-89*N,flush=True)
for label,objs in [("point",[(i,) for i in range(n)]),
                   ("edge",[(i,j) for i,j in combinations(range(n),2) if adj[i]>>j&1]),
                   ("nonedge",[(i,j) for i,j in combinations(range(n),2) if not adj[i]>>j&1])]:
    fs=[sum(tuple(sorted(x[i] for i in o))==o for o in objs) for x,*_ in rows]
    assert sum(f*r[-1] for f,r in zip(fs,rows))==N
    report((label,len(objs)),[i for i,f in enumerate(fs) if not f],True)

def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for t in partitions(n-i,i):
            yield (i,)+t
spectra={
    "S8":{lcm(*p) for p in partitions(8)},
    "M11":{1,2,3,4,5,6,8,11},
    "4^3:L3(2), exponent-of-kernel relaxation":
        {e for d in (1,2,3,4,7) for e in range(1,4*d+1) if 4*d%e==0},
}
for label,orders in spectra.items():
    report(label,[j for j,r in enumerate(rows) if r[1] not in orders],False)
for h in (252000,40320,11520,10752,7920,2880,1920,720):
    report(("order-divisibility only",h),[j for j,r in enumerate(rows) if h%r[1]],False)
```
