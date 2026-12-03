```python
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
from time import monotonic
import numpy as np

start = monotonic()
N, n = 42305421312000, 2300
pg = [[8,2,1,6,14,13,3,9,0,7,21,11,12,5,4,19,16,17,18,15,20,10,22,23],
      [6,1,3,2,10,5,0,7,8,11,4,9,16,13,18,15,12,21,14,20,19,17,22,23],
      [13,16,9,0,10,1,2,19,4,21,3,8,15,11,18,5,14,6,12,17,20,7,22,23],
      [21,10,14,16,8,18,12,19,4,15,1,20,6,17,2,9,3,13,5,7,11,0,23,22]]
def bits(w):
    while w:
        b=w&-w
        yield b.bit_length()-1
        w^=b
pol=sum(1<<j for j in (11,9,7,6,5,1,0))
basis=[(pol<<j)|(((pol<<j).bit_count()%2)<<23) for j in range(12)]
code={0}
for w in basis:
    code |= {x^w for x in code}
octads=sorted(w for w in code if w.bit_count()==8)
I24=np.eye(24,dtype=np.int16)
v=4*(I24[22]-I24[23])
sxt=[0xc00003,0xc210,0x13040,0x60028,0x100904,0x280480]
A=-2*I24
for s in sxt:
    ii=list(bits(s))
    A[np.ix_(ii,ii)]+=1
A[list(bits(sxt[0])),:]*=-1
mats=[2*I24[:,p].T for p in pg]+[
    2*np.diag([-1 if (0xc00571>>i)&1 else 1 for i in range(24)]).astype(np.int16),A]
# Check the entire Leech lattice, not just the 2300-point configuration.
def in_lattice(w):
    m=int(w[0])%2
    word=sum((int(a-m)//2%2)<<i for i,a in enumerate(w))
    return np.all(w%2==m) and sum(map(int,w))%8==4*m and word in code
L=[8*I24[0]]+[4*(I24[j]-I24[0]) for j in range(1,24)]
L += [np.array([2*((w>>j)&1) for j in range(24)]) for w in basis]
L += [np.ones(24,dtype=np.int16)-4*I24[0]]
assert all(in_lattice(w) for w in L)
for i,M in enumerate(mats):
    if np.array_equal(M@v,-2*v):
        mats[i]=-M
    M=mats[i]
    assert np.array_equal(M@M.T,4*I24) and np.array_equal(M@v,2*v)
    assert all(not np.any((M@w)%2) and in_lattice((M@w)//2) for w in L)
neighbors=set()
def save(w):
    if w[22]-w[23]==4:
        neighbors.add(tuple(map(int,w)))
for i,j in combinations(range(24),2):
    if j<22:
        continue
    for a in (4,-4):
        for b in (4,-4):
            save(a*I24[i]+b*I24[j])
for o in octads:
    if o>>22!=3:
        continue
    ii=list(bits(o))
    for a in range(256):
        if not a.bit_count()%2:
            w=np.zeros(24,dtype=np.int16)
            w[ii]=[-2 if a>>j&1 else 2 for j in range(8)]
            save(w)
for a in sorted(code):
    w=np.array([-1 if a>>i&1 else 1 for i in range(24)],dtype=np.int16)
    for k in (22,23):
        u=w.copy()
        u[k]*=-3
        save(u)
def partner(w):
    return tuple(map(int,v-w))
R=np.array(sorted(w for w in neighbors if w<partner(w)),dtype=np.int16)
assert R.shape==(n,24) and len(neighbors)==2*n
ix={w:i for i,u in enumerate(R) for w in (tuple(map(int,u)),partner(u))}
gs=[]
for M in mats:
    W=R@M.T
    assert not (W%2).any()
    gs.append(np.array([ix[tuple(map(int,w))] for w in W//2],dtype=np.uint16))
I=np.arange(n,dtype=np.uint16)
U=2*R-v
adj=(U@U.T==0)
assert all(np.array_equal(adj,adj[np.ix_(g,g)]) for g in gs)

def inverse(p):
    t=np.empty_like(p)
    t[p]=I
    return t
def transversal(gs,u):
    V={u:(I,I)}
    q=deque([u])
    while q:
        i=q.popleft()
        t=V[i][0]
        for g in gs:
            j=int(g[i])
            if j not in V:
                y=g[t]
                V[j]=y,inverse(y)
                q.append(j)
    return V
rng=Random(423)
pool=((gs+[inverse(g) for g in gs])*3)[:24]
def walk():
    i,j=rng.sample(range(len(pool)),2)
    a=pool[i] if not rng.randrange(2) else inverse(pool[i])
    pool[j]=pool[j][a]
    return pool[j]
for _ in range(250):
    walk()
S=[[0,list(gs),transversal(gs,0)]]
for _ in range(10000):
    g=walk()
    for u,gens,T in S:
        k=int(g[u])
        if k not in T:
            gens.append(g)
            T.update(transversal(gens,u))
            break
        if k!=u:
            g=T[k][1][g]
    else:
        if np.array_equal(g,I):
            continue
        u=len(S)
        S.append([u,[g],transversal([g],u)])
    size=prod(len(T) for u,gens,T in S)
    assert size<=N
    if size==N:
        break
assert prod(len(T) for u,gens,T in S)==N
chain=[]
for u,gens,T in S:
    if len(T)>1:
        points=np.array(list(T),dtype=np.intp)
        valid=np.zeros(n,dtype=bool)
        valid[points]=1
        chain.append((u,T,points,valid))
choices=[[p for p,pi in T.values()] for u,T,_,_ in chain]
def uniform():
    g=I
    for T in reversed(choices):
        g=rng.choice(T)[g]
    return g
print("Verified Co2 lattice model and order:",N,flush=True)

def cycles(p):
    seen=bytearray(n)
    out=[]
    for i in range(n):
        if not seen[i]:
            c=[]
            while not seen[i]:
                seen[i]=1
                c.append(i)
                i=int(p[i])
            out.append(c)
    return out
def powmat(p,d):
    a=np.empty((d,n),dtype=np.uint16)
    a[0]=I
    for j in range(1,d):
        a[j]=p[a[j-1]]
    return a
def signature(cs):
    return tuple(sorted((len(c),int(adj[c[0],c].sum())) for c in cs))
buckets=defaultdict(list)
vis=Counter()
for _ in range(2400):
    p=uniform()
    cs=cycles(p)
    shape=tuple(sorted(map(len,cs)))
    vis[shape]+=1
    if vis[shape]>15:
        continue
    sig=signature(cs)
    new=sig not in buckets
    if len(buckets[sig])<4:
        buckets[sig].append(p)
    if new:
        d=lcm(*shape)
        a=powmat(p,d)
        for e in range(2,d):
            if d%e==0:
                vlist=buckets[signature(cycles(a[e]))]
                if len(vlist)<4:
                    vlist.append(a[e].copy())

# A cycle color is invariant under relabeling and choice of generator.
# Quotient-row refinement often singles out one cycle even in degree 2300.
def colors(cs):
    lens=np.array(list(map(len,cs)),dtype=np.int32)
    flat=np.concatenate(cs)
    st=np.cumsum(np.r_[0,lens[:-1]],dtype=np.intp)
    q=np.add.reduceat(adj[np.ix_(flat[st],flat)],st,axis=1,dtype=np.int16)
    col=lens
    for _ in range(3):
        data=np.column_stack([col,q.diagonal(),np.sort(64*col[None,:]+q,axis=1)])
        _,c=np.unique(data,axis=0,return_inverse=True)
        if len(set(c))==len(set(col)):
            col=c
            break
        col=c
    lab=np.empty(n,dtype=np.int32)
    lab[flat]=np.repeat(col,lens)
    return lab

# Conjugate the representative so that the fixed verified chain has a
# good base for this transporter problem. All choices remain inside Co2.
def adapt(p,lab,d):
    a=powmat(p,d)
    bases=[]
    for b,T,pts,_ in chain:
        forced=set(map(int,a[:,bases].ravel())) if bases else set()
        u=next((x for x in sorted(forced) if x in T),None)
        if u is None:
            counts=np.bincount(lab[pts])
            u=int(pts[np.argmin(counts[lab[pts]])])
        if u!=b:
            t,ti=T[u]
            p=ti[p[t]]
            lab=lab[t]
            a=ti[a[:,t]]
        bases.append(b)
    return p,lab,a
class Budget(Exception):
    pass
deadline=start+263
def budget():
    if monotonic()>deadline:
        raise Budget
def transporter(x,xt,lab,y,yt,ylab):
    # Return an existence test below an arbitrary prefix of the chain.
    # An image of one base point determines the images of its whole orbit.
    src_orbits=[]
    stages=[]
    for b,T,pts,valid in chain:
        orbit=xt[:,b]
        length=next((k for k in range(1,len(orbit)) if orbit[k]==b),len(orbit))
        where=next(((bb,list(oo).index(b)) for bb,oo in src_orbits if b in oo),None)
        cand=np.flatnonzero(ylab==lab[b])
        if len(cand):
            ok=(adj[cand[None,:],yt[:length,cand]]==adj[b,orbit[:length],None].reshape(-1,1)).all(axis=0)
            cand=cand[ok]
        profiles=[]
        if where is None:
            for bb,oo in src_orbits:
                profiles.append((bb,len(oo),adj[b,oo]))
            src_orbits.append((b,orbit[:length]))
        stages.append((b,T,valid,cand,where,profiles))
    count=0
    def solve(j,t,ti):
        nonlocal count
        count+=1
        if not count%512:
            budget()
        if j==len(stages):
            return np.array_equal(t[x],y[t])
        b,T,valid,cand,where,profiles=stages[j]
        if where is not None:
            bb,k=where
            z=int(ti[yt[k,t[bb]]])
            entry=T.get(z)
            if entry is None:
                return False
            if z==b:
                return solve(j+1,t,ti)
            h,hi=entry
            return solve(j+1,t[h],hi[ti])
        cand=cand[valid[ti[cand]]]
        for bb,l,profile in profiles:
            if len(cand)<2:
                break
            cand=cand[(adj[np.ix_(cand,yt[:l,t[bb]])]==profile).all(axis=1)]
        for z0 in ti[cand]:
            z=int(z0)
            if z==b:
                if solve(j+1,t,ti):
                    return True
            else:
                h,hi=T[z]
                if solve(j+1,t[h],hi[ti]):
                    return True
        return False
    return solve,stages

rows=[(1,N,N,1,1,n)]
known=defaultdict(list)
def consider(sig,p):
    budget()
    cs=cycles(p)
    d=lcm(*map(len,cs))
    if d==1:
        return
    lab=colors(cs)
    p,lab,a=adapt(p,lab,d)
    units=[e for e in range(1,d) if gcd(e,d)==1]
    aa=np.arange(d)
    for x,xp,xlab in known[sig]:
        for e in units:
            solve,_=transporter(x,xp,xlab,a[e],a[e*aa%d],lab)
            if solve(0,I,I):
                return
    solve,stages=transporter(p,a,lab,p,a,lab)
    c=1
    for j,(b,T,valid,cand,where,profiles) in enumerate(stages):
        budget()
        if where is not None:
            continue
        cand=cand[valid[cand]]
        for bb,l,profile in profiles:
            cand=cand[(adj[np.ix_(cand,a[:l,bb])]==profile).all(axis=1)]
        orbit=1
        for v0 in cand:
            v0=int(v0)
            if v0!=b and solve(j+1,*T[v0]):
                orbit+=1
        c*=orbit
    aut=1
    for e in units[1:]:
        solve,_=transporter(p,a,lab,a[e],a[e*aa%d],lab)
        aut+=int(solve(0,I,I))
    no=c*aut
    assert N%no==0 and len(units)%aut==0
    row=(d,c,no,len(units)//aut,N//no*len(units),int(np.sum(p==I)))
    rows.append(row)
    known[sig].append((p,a,lab))
    print("rational row (d,C,Ncyc,split,element count,fix):",row,
          "seconds",round(monotonic()-start,1),flush=True)

print("Candidate signatures by order:",sorted(Counter(lcm(*(k for k,_ in s)) for s in buckets).items()),flush=True)
try:
    for s,ps in sorted(buckets.items(),key=lambda z:-lcm(*(k for k,_ in z[0]))):
        consider(s,ps[0])
    if sum(r[4] for r in rows)<N:
        for s,ps in buckets.items():
            for p in ps[1:]:
                consider(s,p)
                if sum(r[4] for r in rows)==N:
                    break
            if sum(r[4] for r in rows)==N:
                break
except Budget:
    print("Time cutoff; only certified, pairwise-disjoint completed rows used.",flush=True)
rows.sort()
mass=sum(r[4] for r in rows)
assert mass<=N
print("Co2 certified mass",mass,"deficit",N-mass)
def report(label,miss):
    D=sum(rows[i][4] for i in miss)
    print(label,"certified D >=",D,"delta >=",Fraction(D,N),"margin >=",325*D-89*N,
          "orders counted",[rows[i][0] for i in miss],
          "EXCLUDED" if 325*D>=89*N else "UNRESOLVED")
if mass==N:
    assert sum(r[4]*r[5] for r in rows)==N
report("Co2 / U6(2):2, exact iff deficit zero",[i for i,r in enumerate(rows) if not r[5]])
m22={1,2,3,4,5,6,7,8,11}
mc={1,2,3,4,5,6,7,8,9,10,11,12,14,15,30}
hs={1,2,3,4,5,6,7,8,10,11,12,15,20}
m23={1,2,3,4,5,6,7,8,11,14,15,23}
for name,h,orders in [
    ("McL",898128000,mc),("M23",10200960,m23),
    ("2^10:M22:2",1024*887040,{k for d in m22 for k in (d,2*d,4*d)}),
    ("HS:2",88704000,{k for d in hs for k in (d,2*d)}),
    ("2^(1+8).Sp6(2)",512*1451520,None),
    ("(2^4 x 2^(1+6)).A8",16*128*20160,None),
    ("U4(3).D8",3265920*8,None),
    ("2-local, order only",2**14*120*6,None),
    ("3-local, order only",3**5*32*120,None),
    ("5-local, order only",125*4*24,None)]:
    if N%h==0:
        report(name,[i for i,(d,*_) in enumerate(rows) if h%d or (orders is not None and d not in orders)])
```
