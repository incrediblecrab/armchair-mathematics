```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import factorial, gcd, lcm, prod
from random import Random
from time import monotonic
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
from sympy import Matrix, nextprime
from sympy.matrices.normalforms import hermite_normal_form

# Rebuild the Fischer operator rather than relying on a retained checkpoint.
# A spectral projection of a virtual character is again a virtual character:
# it retains precisely the irreducible constituents with that central scalar.
# Reduce lattices of projected characters separately in dimensions at most 5.
start = monotonic()
sm = [[x ^ ((3<<i) if ((x>>i)^(x>>(i+1)))&1 else 0)
       for x in range(4096)] for i in range(11)]
g1=tuple(range(1,11))+(0,11); g2=list(range(12))
for c in ((2,6,10,7),(3,9,4,5)):
    for x,y in zip(c,c[1:]+c[:1]): g2[x]=y
pentads=set(combinations(range(11),5))
while pentads:
    b=min(pentads); orbit={b}; todo=[b]
    while todo:
        b=todo.pop()
        for g in (g1,g2):
            c=tuple(sorted(g[x] for x in b))
            if c not in orbit: orbit.add(c); todo.append(c)
    if len(orbit)==66: break
    pentads-=orbit
assert len(orbit)==66
half=[2048+sum(1<<x for x in b) for b in orbit]
witt=tuple(sorted(half+[4095^b for b in half]))
def coll(p,i): return tuple(sorted(sm[i][b] for b in p))
def oriented(p,i):
    a=[sm[i][b] for b in p[0]]
    return tuple(sorted(a)),p[1]^(sum(x>y for k,x in enumerate(a) for y in a[k+1:])%2)

pieces=[]; offset=0
for j,(base,move) in enumerate((
        (3,lambda b,i:sm[i][b]),((15,240,3840),coll),
        ((tuple(3<<(2*k) for k in range(6)),0),oriented),(witt,coll))):
    idx={base:0}; pts=[base]; rows=[]
    for p in pts:
        row=[]
        for i in range(11):
            q=move(p,i)
            if q not in idx: idx[q]=len(pts); pts.append(q)
            row.append(idx[q]+offset)
        rows.append(row)
    if j==0: internal=idx.copy()
    pieces.append(np.array(rows,np.int32).T)
    assert len(pts)==(66,5775,20790,5040)[j]
    offset+=len(pts)
S=np.concatenate(pieces,axis=1); d=offset; ix=np.arange(d,dtype=np.int32)
def swap(i,j): return list(range(i,j))+list(reversed(range(i,j-1)))
def ev(w):
    g=ix
    for i in w: g=S[i,g]
    return g
hw=[[i] for i in (0,1,2,4,5,6,8,9,10)]
for i in (0,4): hw.append(sum((swap(i+k,i+4+k) for k in range(4)),[]))
H=np.array([ev(w) for w in hw])
reps=[0,5,66,67,71,87,112,120,334,479,968,5841,5843,5856,6010,6023,
      6382,6798,10411,26631,26676,26680]
qs=[0,84,66,12,71,87,566,365,334,6580,6010,5841,2120,6967,968,6023,
    6382,8716,27700,16750,26676,31460]
t=np.full(d,-1,np.int32); t[reps]=qs; cur=np.array(reps,np.int32)
while len(cur):
    ends=H[:,cur].ravel(); edges=np.flatnonzero(t[ends]<0)
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    t[nxt]=H[pick//len(cur),t[cur[pick%len(cur)]]]; cur=nxt
assert np.array_equal(t[t],ix) and all(np.array_equal(t[g],g[t]) for g in H)
gens=np.vstack((S,t)); anchors=[internal[3<<i] for i in range(11)]+[66]
adj=np.empty((d,(d+7)//8),np.uint8)
root=S[0]==ix; root[0]=False; adj[0]=np.packbits(root,bitorder="little")
seen=np.zeros(d,bool); seen[0]=True; cur=np.array([0],np.int32)
children=defaultdict(list)
while len(cur):
    ends=gens[:,cur].ravel(); edges=np.flatnonzero(~seen[ends])
    nxt,fi=np.unique(ends[edges],return_index=True); pick=edges[fi]
    if not len(nxt): break
    prev=cur[pick%len(cur)]; steps=pick//len(cur)
    for x,y,k in zip(nxt,prev,steps): children[int(y)].append((int(x),int(k)))
    for k,g in enumerate(gens):
        ids=np.flatnonzero(steps==k)
        for i in range(0,len(ids),32):
            z=ids[i:i+32]
            rows=np.unpackbits(adj[prev[z]],axis=1,count=d,bitorder="little")
            adj[nxt[z]]=np.packbits(rows[:,g],axis=1,bitorder="little")
    seen[nxt]=True; cur=nxt
assert seen.all()
def order(g):
    n=1
    for x in anchors:
        y=int(g[x]); k=1
        while y!=x: y=int(g[y]); k+=1
        n=lcm(n,k)
    return n
def inverse(g):
    p=np.empty_like(g); p[g]=ix
    return p
def power(g,n):
    r=ix
    while n:
        if n&1: r=g[r]
        n//=2
        if n: g=g[g]
    return r
@cache
def divs(n): return tuple(b for b in range(1,n+1) if n%b==0)
def profile(g,n):
    ll=np.full(d,n,np.int32)
    for b in reversed(divs(n)[:-1]): ll[power(g,b)==ix]=b
    mask=np.zeros(d,np.uint64); v=ix
    for j in range(1,n//2+1):
        v=g[v]
        bit=(((adj[ix,v>>3]>>(v&7))&1) & (ll>=2*j)).astype(np.uint64)
        mask|=bit<<np.uint64(j-1)
    z,c=np.unique((mask<<np.uint64(7))|ll.astype(np.uint64),return_counts=True)
    return tuple(sorted((int(k)&127,int(k)>>7,int(v)) for k,v in zip(z,c)))
@cache
def dec(l,m,k):
    ll=l//gcd(l,k); out=0
    for j in range(1,ll//2+1):
        b=(j*k)%l; b=min(b,l-b); out|=((m>>(b-1))&1)<<(j-1)
    return ll,out
def pp(P,k):
    a=Counter()
    for l,m,v in P: a[dec(l,m,k%l)]+=v
    return tuple((l,m,v) for (l,m),v in sorted(a.items()))
def parts(n,cap=12):
    if n==0: yield ()
    for k in range(min(n,cap),0,-1):
        for mu in parts(n-k,k): yield (k,)+mu
counts=dict(zip((1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,
                 23,24,26,27,28,30,35,36,39,42,60),
                (1,3,4,4,1,15,1,3,5,3,1,15,2,2,2,1,1,8,2,1,2,1,3,2,1,1,3,1,2,2,1,1)))
mix={6,12,18,24,36}; records={}; number=Counter(); sf={}
def insert(n,P,g,sy):
    if (n,P) not in records: records[n,P]=g,sy; number[n]+=1
for mu in parts(12):
    n=lcm(*mu); w=[]; iw=[]; blocks=defaultdict(list); i=0; sy=[]
    for m in mu:
        cw=list(range(i,i+m-1)); w+=cw
        if cw: sy.append(ev(cw))
        for j in range(m//2): iw+=swap(i+j,i+m-1-j)
        blocks[m].append(i); i+=m
    for m,bs in blocks.items():
        for i,j in zip(bs,bs[1:]):
            sy.append(ev(sum((swap(i+k,j+k) for k in range(m)),[])))
    s=ev(w); P=profile(s,n); sf[mu]=(n,P)
    insert(n,P,s,sy+[ev(iw)] if n>1 else list(gens))
wanted={6:[3,1],27:[1],28:[1],29:[6,3,2,1],49:[4,2,1],76:[3,1],
        88:[1],90:[1],105:[1],207:[2,1],231:[3,1],295:[1],487:[1],
        1226:[1],1322:[1],2797:[1]}
rng=Random(230010); pool=list(gens)+[inverse(x) for x in gens]
def update():
    i=rng.randrange(len(pool)); j=rng.randrange(len(pool)-1)
    if j>=i: j+=1
    p=pool[i]; q=pool[j]
    if rng.getrandbits(1): q=inverse(q)
    pool[i]=p[q] if rng.getrandbits(1) else q[p]
    return pool[i]
for _ in range(600): update()
invs=[ev(range(0,2*j,2)) for j in range(1,7)]
for trial in range(10000):
    update(); u=update(); i=rng.randrange(6); j=rng.randrange(6)
    if trial not in wanted and all(number[n]==counts[n] for n in counts if n not in mix):
        if len(records)==95: break
        continue
    a=invs[i]; r=a[u[invs[j][inverse(u)]]]
    for e in wanted.get(trial,()):
        s=power(r,e); n=order(s); insert(n,profile(s,n),s,[r,a])
    for g,sy in ((u,[u]),(r,[r,a])):
        N=order(g)
        missing={n for n in divs(N) if n not in mix and number[n]<counts[n]}
        if not missing: continue
        P=profile(g,N)
        for k in range(1,N+1):
            n=N//gcd(N,k)
            if n in missing:
                Q=pp(P,k)
                if (n,Q) not in records: insert(n,Q,power(g,k),sy)
assert number==Counter(counts)
keys=sorted(records); by={q:i for i,q in enumerate(keys)}
orb=[tuple(sorted({by[n,pp(P,k)] for k in range(1,n+1) if gcd(n,k)==1}))
     for n,P in keys]
ors=sorted(set(orb)); rep=[o[0] for o in ors]; N=len(rep)
ri={i:j for j,o in enumerate(ors) for i in o}
ss=[records[keys[i]][0] for i in rep]; assert N==92
def feat(P,b,mode):
    if not mode: return sum(v for l,m,v in P if b%l==0)
    def test(l,m):
        a=b%l; a=min(a,l-a)
        return a and (m>>(a-1))&1
    return sum(v for l,m,v in P if test(l,m))
def tree(cand):
    rs={ri[i] for i in cand}
    if len(rs)==1: return int(rs.pop())
    n=keys[cand[0]][0]; best=None
    for mode in (0,1):
        for b in (divs(n)[:-1] if not mode else range(1,n//2+1)):
            sep=defaultdict(list)
            for i in cand: sep[feat(keys[i][1],b,mode)].append(i)
            if len(sep)==1: continue
            cost=1+0.38*(b.bit_length()+b.bit_count()-2)+4.0*mode
            score=(len(cand)**2-sum(len(v)**2 for v in sep.values()))/cost
            if best is None or score>best[0]: best=score,b,mode,sep
    if best is None: return None
    _,b,mode,sep=best
    return b,mode,{x:tree(v) for x,v in sep.items()}
trees={n:tree([i for i,(m,P) in enumerate(keys) if m==n]) for n in counts}
def classify(g):
    n=order(g); node=trees[n]
    while isinstance(node,tuple):
        b,mode,sep=node; h=g if b==1 else power(g,b)
        v=int(((adj[ix,h>>3]>>(h&7))&1).sum()) if mode else int(np.count_nonzero(h==ix))
        node=sep[v]
    return ri[by[n,profile(g,n)]] if node is None else node
assert all(classify(s)==i for i,s in enumerate(ss))
tasks=defaultdict(list)
for i,j in enumerate(rep):
    s,sy=records[keys[j]]; si=inverse(s)
    assert all(np.array_equal(h[s],s[h]) or np.array_equal(h[s],si[h]) for h in sy)
    v=np.concatenate(sy)
    graph=coo_matrix((np.ones(len(v),np.int8),(np.tile(ix,len(sy)),v)),shape=(d,d)).tocsr()
    _,ids=connected_components(graph,directed=False)
    _,roots,weights=np.unique(ids,return_index=True,return_counts=True)
    for x,w in zip(roots,weights): tasks[int(x)].append((i,int(w)))
M=np.zeros((N,N),np.int64)
def visit(x,T):
    for i,w in tasks.get(x,()): M[i,classify(ss[i][T])]+=w
    for y,k in children.get(x,()):
        z=gens[k]; visit(y,z[T[z]])
visit(0,S[0])
assert np.all(M.sum(axis=1)==d)
sizes={0:1}; todo=[0]
while todo:
    i=todo.pop()
    for jj in np.flatnonzero(M[i]):
        j=int(jj); v,rem=divmod(sizes[i]*int(M[i,j]),int(M[j,i]))
        assert not rem
        if j in sizes: assert sizes[j]==v
        else: sizes[j]=v; todo.append(j)
G=4089470473293004800; sz=[sizes[i] for i in range(N)]
assert sum(sz)==G
w=np.sqrt(np.array(sz,dtype=float))
eig=Counter(np.rint(np.linalg.eigvalsh(M*w[:,None]/w[None,:])).astype(int).tolist())
def echelon(A,p):
    A=A.copy()%p; nr,nc=A.shape; piv=[]
    for j in range(nc):
        k=len(piv)
        if k==nr: break
        nz=np.flatnonzero(A[k:,j])
        if not len(nz): continue
        l=k+int(nz[0]); A[[k,l]]=A[[l,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        v=A[:,j].copy(); v[k]=0
        A=(A-v[:,None]*A[k])%p; piv.append(j)
    return A,piv
Id=np.eye(N,dtype=np.int64); spec=sorted(eig)
mod=1; recovered={}; pivots={}; cheap=sorted(range(N),key=lambda j:-sz[j])
for p in [int(nextprime(10000000+1000*k)) for k in range(3)]:
    blocks=[]
    for val in spec:
        E,piv=echelon(M-val*Id,p); free=[j for j in range(N) if j not in piv]
        assert len(free)==eig[val]
        b=np.zeros((N,len(free)),np.int64)
        b[free]=np.eye(len(free),dtype=np.int64); b[piv]=-E[:len(piv),free]
        blocks.append(b%p)
        if val not in pivots: pivots[val]=[cheap[j] for j in echelon(b[cheap].T,p)[1]]
    V=np.concatenate(blocks,axis=1)
    E,piv=echelon(np.concatenate((V,Id),axis=1),p)
    assert piv==list(range(N)); inv=E[:,N:]; u=0
    for val,b in zip(spec,blocks):
        js=pivots[val]; m=len(js)
        a=b@inv[u:u+m,js]%p; u+=m
        a=a*np.array([(2*G%p)*pow(sz[j]%p,-1,p)%p for j in js])%p
        if val not in recovered: recovered[val]=a.astype(object)
        else:
            old=recovered[val]
            delta=(a-np.array(old%p,dtype=np.int64))*pow(mod%p,-1,p)%p
            recovered[val]=old+mod*delta.astype(object)
    mod*=p
D=np.array(sz,dtype=object); MO=M.astype(object)
def exact(a,b):
    q,v=divmod(a,b); assert v==0,(a,b); return q
def arr(mat):
    return np.array([[int(v) for v in row] for row in mat.tolist()],dtype=object)
basis={}; lift={}; project={}
for val in spec:
    a=recovered[val]; a[a>mod//2]-=mod; js=pivots[val]
    assert np.array_equal(MO@a,val*a)
    assert np.array_equal(a.T@(D[:,None]*a),2*G*a[js])
    U=Matrix(a[js].tolist()); det=int(U.det())
    lift[val]=(a@arr(U.adjugate()),det)
    project[val]=a.T*D
    # The rows of a are pivot coordinates of projected virtual characters:
    # each input is (2G/bin size) times the indicator of its rational class.
    basis[val]=hermite_normal_form(Matrix(a.T.tolist()))
print("Certified projectors in",round(monotonic()-start,1),"seconds",flush=True)

orders=[keys[i][0] for i in rep]
W=np.array([[ri[by[n//gcd(n,k),pp(P,k)]] for n,P in [keys[i] for i in rep]]
            for k in range(61)])
virtual=[]
for i,n in enumerate(orders):
    cnt=Counter(W[:n,i].tolist())
    virtual.append([exact(G*cnt[j],n*sz[j]) for j in range(N)])
@cache
def mn(beta,mu):
    if not mu: return int(beta==tuple(range(11,-1,-1)))
    k=mu[0]; tot=0
    for b in beta:
        a=b-k
        if a>=0 and a not in beta:
            nxt=tuple(sorted((set(beta)-{b})|{a},reverse=True))
            tot+=(-1)**sum(a<x<b for x in beta)*mn(nxt,mu[1:])
    return tot
for lam in sf:
    beta=tuple(11-i+(lam[i] if i<len(lam) else 0) for i in range(12))
    v=[Fraction(0)]*N
    for mu,key in sf.items():
        j=ri[by[key]]
        z=prod(k**a*factorial(a) for k,a in Counter(mu).items())
        v[j]+=Fraction(G*mn(beta,mu),sz[j]*z)
    assert all(x.denominator==1 for x in v)
    virtual.append(list(map(int,v)))
f=[feat(keys[i][1],1,0) for i in rep]
chi=[exact(feat(keys[j][1],1,1)-3510+9*(v-1),360) for j,v in zip(rep,f)]
virtual.extend(([1]*N,f,chi))
def wedges(v,k):
    L=[np.ones(N,dtype=object)]
    for n in range(1,k+1):
        a=sum((-1)**(j-1)*v[W[j]]*L[n-j] for j in range(1,n+1))
        assert not np.any(a%n)
        L.append(a//n)
        yield L[-1]
for v in [f,chi]:
    virtual.extend(wedges(np.array(v,object),10))

def inner(a,b): return exact(sum(a*b*D),G)
def reduced(val):
    # Work in the ordinary character inner product, not the unweighted
    # Euclidean metric on class values.
    A,det=lift[val]; X=A@arr(basis[val])
    assert not np.any(X%det)
    V=[x.copy() for x in (X//det).T]
    def gs():
        m=len(V); n=[]; mu=[[Fraction(0)]*m for _ in V]
        for i in range(m):
            for j in range(i):
                mu[i][j]=(Fraction(inner(V[i],V[j]))-
                          sum(mu[i][h]*mu[j][h]*n[h] for h in range(j)))/n[j]
            n.append(inner(V[i],V[i])-sum(mu[i][h]**2*n[h] for h in range(i)))
        return mu,n
    k=1
    while k<len(V):
        for j in reversed(range(k)):
            mu,n=gs(); q=round(mu[k][j])
            if q: V[k]-=q*V[j]
        mu,n=gs()
        if n[k]>=(Fraction(99,100)-mu[k][k-1]**2)*n[k-1]:
            k+=1
        else:
            V[k],V[k-1]=V[k-1],V[k]; k=max(1,k-1)
    return [v if v[0]>=0 else -v for v in V]

def enlarge(val,Y):
    H=basis[val]; m=H.rows
    A=project[val]@Y
    assert not np.any(A%(2*G))
    A//=2*G
    # Discard vectors already in the current HNF lattice before calling HNF.
    for i in reversed(range(m)):
        h=int(H[i,i]); q=A[i]//h
        for j in range(i+1): A[j]-=int(H[j,i])*q
    A=A[:,np.any(A!=0,axis=0)]
    if not A.shape[1]: return False
    basis[val]=hermite_normal_form(H.row_join(Matrix(A.tolist())))
    return True

for it in range(5):
    Y=np.asarray(virtual,dtype=object).T
    changed=sum(enlarge(val,Y) for val in spec)
    rows=[v for val in spec for v in reduced(val)]
    norms=[inner(v,v) for v in rows]
    print("Projected pass",it,"changed blocks",changed,"norms",sorted(Counter(norms).items()),
          "sum",sum(norms),"seconds",round(monotonic()-start,1),flush=True)
    if sum(norms)==98 or (it and not changed): break
    if monotonic()-start>235: break
    virtual=[]
    for i,v in enumerate(rows):
        if norms[i]>10000: continue
        virtual.extend(v[W[k]] for k in (2,3,5,7,11,13,17,23))
        virtual.extend(wedges(v,3))
        virtual.extend(v*rows[j] for j in range(i+1) if norms[j]<=10000)
if sum(norms)!=98:
    print("Unresolved eigenspaces (scalar, norms):",
          [(e,[inner(v,v) for v in reduced(e)]) for e in spec
           if any(inner(v,v)>1 for v in reduced(e))])
else:
    assert all(inner(a,b)==0 for a,b in combinations(rows,2))
    assert sum(exact(v[0]**2,h) for v,h in zip(rows,norms))==G
    print("Complete Galois-orbit table:",Counter(norms),flush=True)
    prime_orders=(2,3,5,7,11,13,17,23)
    for i,n in enumerate(orders):
        if n not in mix: continue
        # These 43 rational bins are single ordinary classes. At a rational
        # source all irreducibles in an orbit have the same source value.
        # The target may be nonrational: its orbit SUM suffices.
        co=[Fraction(sz[i]**2*v[i]**2,G*h*v[0]) for v,h in zip(rows,norms)]
        k=[sum(c*v[j] for c,v in zip(co,rows)) for j in range(N)]
        assert all(x.denominator==1 and x>=0 for x in k) and k[0]==sz[i]
        assert sum(x*y for x,y in zip(k,sz))==sz[i]**2
        K=[int(x) for x in k]; cen=G//sz[i]
        di=classify(S[0])
        assert K[di]==exact(sz[i]*int(M[i,i]),d)
        assert K[W[2,i]]>0
        primes={p:min(K[j] for j,m in enumerate(orders) if m==p)
                for p in prime_orders if cen%p==0}
        print("order/profile",n,orders[:i].count(n)+1,"k(s^2)",K[W[2,i]],
              "zero exponents",[b for b in range(1,n) if K[W[b,i]]==0],
              "min k at each Cauchy prime",primes)
```
