```python
from collections import Counter
from functools import lru_cache
from itertools import product

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
vs=((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
N=roots+tuple((-a,-b) for a,b in roots)
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def tr(a,b): return (1,0,0,1,a,b)
def elem(word):
    g=E
    for j in word: g=mul(g,S[int(j)])
    return g
@lru_cache(None)
def length(g):
    a,b,c,d,p,q=g
    return sum(abs((i*(a+b+12*p)+j*(c+d+12*q))//12) for i,j in roots)
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
def valid(A,B,g): return min(12*A+sum(g[:2]),12*B+sum(g[2:4]))>0
fi={f[:4]:k for k,f in enumerate(F)}
rm=[(1-p*a,-p*b,-q*a,1-q*b,0,0) for (a,b),(p,q) in zip(roots,vs)]
dest=[[fi[mul(r,f)[:4]] for r in rm] for f in F]

# Check the reduced factorization used to transfer the two pure-block
# interval recurrences through every finite prefix and residual suffix.
P,Q="0212012121","021212"
assert elem(P)==tr(1,0) and elem(Q)==tr(0,1)
def subs(word):
    I={E}
    for j in word: I|={mul(x,S[int(j)]) for x in I}
    return I
for j,block in enumerate((P,Q)):
    V={(f[j],f[j+2]) for f in F}
    U=subs(block*2); VU={mul(tr(p,q),x) for p,q in V for x in U}
    assert VU==subs(block*3)
    print("orbit extension certificate",block,len(U),len(VU))
finite=set(); clipped=set(); checked=0
for A,B in product(range(6),repeat=2):
    a,b=min(A,1),min(B,1)
    for f,g in product(F,repeat=2):
        if not valid(A,B,g): continue
        w=mul(f,mul(tr(A,B),g))
        r=mul(tr(a,b),g)
        assert length(w)==length(f)+10*(A-a)+6*(B-b)+length(r)
        assert length(w)==10*A+6*B+length(f)-length(g)
        assert valid(a,b,g)
        checked+=1
        if max(A,B)<3: finite.add(w)
        if max(A,B)<=3: clipped.add(w)
print("factorization checks",checked,"clipped seeds",len(clipped),
      "finite tops",len(finite),"maximum finite-top length",max(map(length,finite)))

# Use arbitrary subwords of a BFS reduced word for membership, and
# single-letter deletions for all reflection incidences, independently
# of the support polygons and the symbolic upward-inequality test.
G=[E]; ids={E:0}; ll=[0]; parents=[None]
for u,g in enumerate(G):
    if ll[u]==46: break
    for j,s in enumerate(S):
        h=mul(g,s)
        if h not in ids:
            ids[h]=len(G); G.append(h); ll.append(ll[u]+1); parents.append((u,j))
R=[[ids.get(mul(g,s),-1) for s in S] for g in G]
def members(mask):
    while mask:
        b=mask&-mask
        yield b.bit_length()-1
        mask^=b
bits=[1]; down=[()]
for v,(u,j) in enumerate(parents[1:],1):
    B=bits[u]
    for k in members(bits[u]): B|=1<<R[k][j]
    D=(u,)+tuple(R[k][j] for k in down[u])
    assert len(set(D))==ll[v] and all(ll[k]<ll[v] for k in D)
    bits.append(B);down.append(D)
def direct(w):
    I=list(members(bits[w])); degree={x:ll[x] for x in I}
    for y in I:
        for x in down[y]: degree[x]+=1
    assert min(degree.values())==ll[w]
    reach=0; detectors=set()
    for y in I:
        if degree[y]>ll[w]:
            reach|=bits[y]; detectors.update(down[y])
    zero={x for x in I if degree[x]==ll[w]}
    exposed=zero & detectors
    failure=sum(1 for x in zero-exposed if reach>>x&1)
    return I,degree,len(zero),len(exposed),failure
tot=Counter()
for g in finite:
    I,deg,z,d,fail=direct(ids[g])
    tot.update(tops=1,incidences=len(I),zero=z,zero_below_positive=d+fail,
               failure=fail,tops_with_detectors=int(d>0))
print("finite sector:",dict(tot),flush=True)

# Evaluate the parametric interval, degree and upward predicates at t=1
# on EVERY vertex and compare the actual directed neighbor sets.
seed=ids[mul(S[1],mul(tr(3,1),S[2]))]
w=ids[elem("01212"*9+"1")]
assert G[w]==mul(S[1],mul(tr(4,1),S[2]))
V={(f[0],f[2]) for f in F}
slope=[max(a*p+b*q for p,q in V) for a,b in N]
H=[]
for f in F:
    D=[G[k][4:] for k in members(bits[seed]) if G[k][:4]==f[:4]]
    H.append([s+max(a*p+b*q for p,q in D) for (a,b),s in zip(N,slope)])
pred=set()
for f,row in zip(F,H):
    for p in range(-row[6],row[0]+1):
        for q in range(-row[7],row[1]+1):
            if all(a*p+b*q<=h for (a,b),h in zip(N,row)):
                pred.add(ids[f[:4]+(p,q)])
I,degree,z,d,fail=direct(w)
assert pred==set(I)
up={y:set() for y in I}
for y in I:
    for x in down[y]: up[x].add(y)
def polygon_neighbors(x):
    a0,b0,c0,d0,p,q=G[x]; m=fi[G[x][:4]]
    for i,((a,b),(u,v)) in enumerate(zip(roots,vs)):
        n=dest[m][i]; row=H[n]
        lo=hi=None
        for (c,d),h in zip(N,row):
            dK=c*u+d*v; rhs=h-c*p-d*q
            if dK>0: hi=rhs//dK if hi is None else min(hi,rhs//dK)
            elif dK<0: lo=-(rhs//(-dK)) if lo is None else max(lo,-(rhs//(-dK)))
            elif rhs<0: break
        else:
            delta=a*(a0+b0)+b*(c0+d0)
            for k in range(lo,hi+1):
                K=a*p+b*q+k
                higher=(K>=1 and 12*k>delta) or (K<=0 and 12*k<delta)
                yield ids[F[n][:4]+(p+k*u,q+k*v)],i,K,higher
for x in I:
    R0=list(polygon_neighbors(x))
    assert {y for y,_,_,h in R0 if h}==up[x]
    assert {y for y,_,_,h in R0 if not h}==set(down[x])
    assert len(R0)==degree[x]
x=ids[elem("212"+"012"*11)]
print("near-miss full interval audit:",
      {"vertices":len(I),"undirected_edges":sum(degree.values())//2,
       "zeros":z,"detected_zeros":d,"failures":fail})
print("base length, degree; all (rise,mirror,level,defect):", ll[x],degree[x],
      sorted((ll[y]-ll[x],roots[i],k,degree[y]-ll[w])
             for y,i,k,h in polygon_neighbors(x) if h))
```
