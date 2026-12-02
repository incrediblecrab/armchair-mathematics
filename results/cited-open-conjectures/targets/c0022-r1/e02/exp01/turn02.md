```python
# Additional sporadic parents from the binary and ternary Golay codes.
# Construct the graphs, rather than assuming shortened codes give DR graphs.
# Puncturing projects the syndrome space modulo the deleted columns;
# shortening simply deletes columns from the parity-check matrix.
from itertools import combinations
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

x = sp.Symbol("x")
def golay(q, n):
    factors = sp.factor_list(sp.Poly(x**n-1, x, modulus=q))[1]
    g = next(f for f,e in factors if f.degree()==(n-1)//2)
    a = [int(g.nth(i))%q for i in range(g.degree()+1)]
    H = np.zeros(((n+1)//2,n+1),dtype=np.int64)
    for i in range(len(H)):
        H[i,i:i+len(a)] = a
    H[:,-1] = -H[:,:-1].sum(axis=1)%q
    assert not np.any((H@H.T)%q)
    powers = q**np.arange(len(H),dtype=np.int64)
    words = ((np.arange(q**len(H))[:,None]//powers)%q)@H%q
    weights = Counter(np.count_nonzero(words,axis=1).tolist())
    assert weights == ({0:1,8:759,12:2576,16:759,24:1} if q==2
                       else {0:1,6:264,9:440,12:24})
    print("EXTENDED GOLAY",q,"cyclic generator low coefficient first",a,
          "extension coordinate = negative sum; weights",dict(weights))
    return H

def cayley_array(H,q,p,s):
    A = H.copy()
    for j in range(p):
        nz = np.flatnonzero(A[:,j])
        if len(nz):
            t = nz[0]
            row = A[t]*pow(int(A[t,j]),-1,q)%q
            A = np.delete((A-A[:,j,None]*row)%q,t,axis=0)
    A = A[:,p+s:]
    gens = {tuple((v*m%q).tolist()) for v in A.T for m in range(1,q)}
    gens.discard((0,)*len(A))
    powers = q**np.arange(len(A),dtype=np.int64)
    N = q**len(A)
    V = np.arange(N,dtype=np.int64)
    coords = V[:,None]//powers%q
    adj = np.column_stack([((coords+v)%q)@powers for v in sorted(gens)])
    dist = np.full(N,-1,dtype=np.int64)
    dist[0] = 0
    front = np.array([0])
    h = 0
    while len(front):
        nn = np.unique(adj[front,:])
        front = nn[dist[nn]<0]
        h += 1
        dist[front] = h
    assert dist.min()==0
    d = int(dist.max())
    if d<5: return d,None
    b,c = [],[]
    for h in range(d+1):
        nb = dist[adj[dist==h]]
        rows = np.column_stack([(nb==j).sum(axis=1) for j in (h-1,h,h+1)])
        if np.any(rows!=rows[0]): return d,None
        if h: c.append(int(rows[0,0]))
        if h<d: b.append(int(rows[0,2]))
    return d,(tuple(b),tuple(c))

parents = defaultdict(list)
for q,n in [(2,23),(3,11)]:
    H = golay(q,n)
    cnt = Counter()
    # Fixed disjoint puncture/shorten sets for each size pair. No
    # transitivity assumption is necessary for the individual certificates.
    for total in range(6):
        for p in range(total+1):
            s = total-p
            d,ia = cayley_array(H,q,p,s)
            cnt[(d,"DR" if ia else ("small" if d<5 else "not DR"))]+=1
            if ia:
                parents[ia].append((q,p,s))
                print("REALIZED q,punctures,shortenings",q,p,s,"array",ia)
    print("SCREEN q=",q,dict(cnt))

def fusions(ia):
    bb,cc=ia
    d=len(bb); b=bb+(0,); c=(0,)+cc; k=b[0]
    a=[k-b[t]-c[t] for t in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        N=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert np.all(N%c[j+1]==0)
        M.append(N//c[j+1])
    assert np.all(T@M[-1]==a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(N>=0) for N in M) and np.all(sum(M)==sum(M)[0,:])
    tally=Counter()
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            B=sum(M[s] for s in S)
            L=[[0]]; seen={0}
            while True:
                Z=[int(t) for t in np.flatnonzero(B[:,L[-1]].sum(axis=1)) if t not in seen]
                if not Z: break
                seen.update(Z); L.append(Z)
            if len(seen)!=d+1: tally["disconnected"]+=1; continue
            if len(L)<6: tally["diameter<5"]+=1; continue
            Q=np.stack([B[:,Z].sum(axis=1) for Z in L],axis=1)
            if any(np.any(Q[Z,:]!=Q[Z[0],:]) for Z in L):
                tally["nonDR"]+=1; continue
            Q=Q[[Z[0] for Z in L],:]
            new=(tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1))))
            if S==(1,): assert new==ia
            tally["DR"]+=1
            yield S,new
    print("FUSION TALLY",parents[ia],dict(tally))

results=defaultdict(list)
for ia in parents:
    for S,new in fusions(ia):
        results[new].append((parents[ia],S))

for (bb,cc),orig in results.items():
    d=len(bb); k=bb[0]; b=bb+(0,); c=(0,)+cc
    a=[k-b[j]-c[j] for j in range(d+1)]
    p0,p1=1,x-a[0]
    for j in range(1,d+1):
        p0,p1=p1,sp.expand((x-a[j])*p1-b[j-1]*c[j]*p0)
    roots=sp.polys.polytools.intervals(p1,eps=sp.Rational(1,10**18))
    assert len(roots)==d+1 and roots[-1]==((k,k),1)
    (lo,hi),mult=roots[-2]
    ff=next(f for f,e in sp.factor_list(p1)[1]
            if (f.subs(x,lo)==0 if lo==hi else sp.Poly(f,x).count_roots(lo,hi)==1))
    def red(z): return sp.rem(z,ff,x,domain=sp.QQ)
    u=[sp.Integer(1),red(x/k)]
    for j in range(1,d):
        u.append(red(((x-a[j])*u[-1]-c[j]*u[-2])/b[j]))
    assert red((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j): return red(i*i*(1-u[j])-j*j*(1-u[i]))
    def sign(z):
        if z==0: return 0
        l=h=0
        for coef in sp.Poly(z,x).all_coeffs():
            vals=(l*lo,l*hi,h*lo,h*hi)
            l,h=min(vals)+coef,max(vals)+coef
        assert l>0 or h<0
        return 1 if l>0 else -1
    print("EXACT",orig,"IA",(bb,cc),"theta1 factor",ff,"isolator",(lo,hi),
          "cosines",u)
    for i in range(d//2+1,d-1):
        g,h=D(i,d-1),D(i,d)
        print("  i",i,"D(i,d-1),D(i,d)",(g,h),"signs",(sign(g),sign(h)))
    print("  endpoint sign",sign(D(d-1,d)))
```
