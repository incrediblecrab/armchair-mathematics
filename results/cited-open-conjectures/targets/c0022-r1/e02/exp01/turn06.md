```python
# The previous double scan required every edge to change sheets. Allow each
# parent distance independently on the same sheet, the opposite sheet, both,
# or neither. Also allow the antipodal matching (cross-sheet distance 0).
# This searches for new realized sporadic parents, then exhausts their actual
# graph-distance unions. No assumption that the product graph is DR is needed.
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np
import sympy as sp

seeds = [
    ("Biggs-Smith",(3,2,2,2,1,1,1),(1,1,1,1,1,1,3)),
    ("Foster",(3,2,2,2,2,1,1,1),(1,1,1,1,2,2,2,3)),
    ("Ivanov-Ivanov-Faradjev",(7,6,4,4,4,1,1,1),(1,1,1,2,4,4,6,7)),
    ("Dodecahedron",(3,2,1,1,1),(1,1,1,2,3)),
    ("Coxeter",(3,2,2,1),(1,1,1,2)),
    ("Heawood",(3,2,2),(1,1,3)),
    ("Pappus",(3,2,2,1),(1,1,2,3)),
    ("Tutte-Coxeter",(3,2,2,2),(1,1,1,3)),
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
    ("Perfect binary Golay cosets",(23,22,21),(1,2,3)),
    ("Extended binary Golay cosets",(24,23,22,21),(1,2,3,24)),
    ("Perfect ternary Golay cosets",(22,20),(1,2)),
    ("Extended ternary Golay cosets",(24,22,20),(1,2,12)),
    ("Shortened binary Golay",(23,22,21,20,3,2,1),(1,2,3,20,21,22,23)),
    ("Punctured-shortened binary Golay",(22,21,20,3,2,1),(1,2,3,20,21,22)),
    ("Shortened ternary Golay",(22,20,18,2,1),(1,2,9,20,22)),
]
for name,k,mu in [("Petersen",3,1),("Clebsch",5,2),("Hoffman-Singleton",7,1),
                  ("Gewirtz",10,2),("M22",16,4),("Higman-Sims",22,6)]:
    seeds.append((name,(k,k-1),(1,mu)))

def matrices(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[j]-c[j] for j in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        Z=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert not np.any(Z%c[j+1])
        M.append(Z//c[j+1])
    assert np.all(T@M[-1]==a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(Z>=0) and np.all(Z.sum(axis=1)==sum(Z[0])) for Z in M)
    assert np.all(sum(M)==sum(M)[0,:])
    return M

def recognize(B):
    n=len(B); L=[[0]]; unseen=set(range(1,n))
    while True:
        t=B[:,L[-1]].sum(axis=1)
        fresh=sorted(h for h in unseen if t[h])
        if not fresh: break
        L.append(fresh); unseen.difference_update(fresh)
    if unseen: return "disconnected",None
    if len(L)<6: return "small",None
    C=np.stack([B[:,v].sum(axis=1) for v in L],axis=1)
    if any(np.any(C[v]!=C[v[0]]) for v in L): return "unequal",None
    Q=C[[v[0] for v in L]]
    assert all(not Q[i,j] or abs(i-j)<=1 for i,j in np.ndindex(Q.shape))
    return "DR",(tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1))))

def classes(mask,n):
    return tuple(i for i in range(n) if mask>>i&1)

def two_sheet(name,ia):
    M=matrices(ia); n=len(M); N=1<<n; full=N-1
    # prod[U,V] is the exact relation support of (sum_U A_i)(sum_V A_j).
    single=np.array([[sum(1<<int(h) for h in np.flatnonzero(M[i][:,j]))
                      for j in range(n)] for i in range(n)],dtype=np.uint32)
    assert np.array_equal(single,single.T)
    left=np.zeros((N,n),dtype=np.uint32)
    prod=np.zeros((N,N),dtype=np.uint32)
    sums=[np.zeros_like(M[0])]
    for m in range(1,N):
        bit=m&-m; i=bit.bit_length()-1
        left[m]=left[m^bit]|single[i]
        sums.append(sums[m^bit]+M[i])
    for m in range(1,N):
        bit=m&-m; i=bit.bit_length()-1
        prod[:,m]=prod[:,m^bit]|left[:,i]
    assert np.array_equal(prod,prod.T)
    # Include identity only in ball propagation, not in the adjacency.
    same=np.arange(1,N,2,dtype=np.uint32)[:,None]
    cross=np.arange(N,dtype=np.uint32)[None,:]
    def square(U,V):
        return prod[U,U]|prod[V,V],prod[U,V]
    U,V=square(same,cross)
    U,V=square(U,V)
    small=(U==full)&(V==full)
    t=4
    while t<2*n-1:
        U,V=square(U,V)
        t*=2
    connected=(U==full)&(V==full)
    assert np.all(~small|connected)
    cnt=Counter(small=int(small.sum()),disconnected=int((~connected).sum())-1)
    out=[]
    for a,b in np.argwhere(connected&~small):
        w=int(a)*2; z=int(b)
        B=np.block([[sums[w],sums[z]],[sums[z],sums[w]]])
        status,new=recognize(B)
        assert status in ("DR","unequal")
        cnt[status]+=1
        if new: out.append((new,(name,classes(w,n),classes(z,n))))
    assert sum(cnt.values())==N*N//2-1
    return cnt,out

parents=defaultdict(list); total=Counter()
for name,bb,cc in seeds:
    count,orig=two_sheet(name,(bb,cc)); total.update(count)
    for ia,o in orig: parents[ia].append(o)
print("TWO SHEETS",len(seeds),"bases;",dict(total),"total",sum(total.values()))
for ia,orig in parents.items():
    print("REALIZED",ia,"first (name,same,cross)",orig[0],"origins",len(orig))

outs=defaultdict(list); tally=Counter()
for ia,orig in parents.items():
    M=matrices(ia); d=len(ia[0])
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            status,new=recognize(sum(M[s] for s in S))
            tally[status]+=1
            if S==(1,): assert new==ia
            if new: outs[new].append((orig[0],S))
print("DISTANCE UNIONS",len(parents),"parents",dict(tally),"distinct arrays",len(outs))

x=sp.Symbol("x")
def score(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[j]-c[j] for j in range(d+1)]
    p,Q=1,x-a[0]
    for j in range(1,d+1): p,Q=Q,sp.expand((x-a[j])*Q-b[j-1]*c[j]*p)
    roots=sorted((I,f) for f,e in sp.factor_list(Q)[1]
                 for I,m in sp.Poly(f,x).intervals(eps=sp.Rational(1,10**40)))
    assert len(roots)==d+1 and roots[-1][0]==(b[0],b[0])
    assert all(roots[j][0][1]<roots[j+1][0][0] for j in range(d))
    (l,r),f=roots[-2]
    def rem(z):return sp.rem(z,f,x,domain=sp.QQ)
    u=[sp.Integer(1),rem(x/b[0])]
    for j in range(1,d): u.append(rem(((x-a[j])*u[-1]-c[j]*u[-2])/b[j]))
    assert rem((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j):return rem(i*i*(1-u[j])-j*j*(1-u[i]))
    def box(z):
        lo=hi=0
        for coef in sp.Poly(z,x).all_coeffs():
            vals=(l*lo,l*hi,r*lo,r*hi)
            lo=min(vals)+coef; hi=max(vals)+coef
        return lo,hi
    def sign(z):
        if z==0:return 0
        lo,hi=box(z); assert lo>0 or hi<0
        return 1 if lo>0 else -1
    rows=[]
    for i in range(d//2+1,d-1):
        g,h=D(i,d-1),D(i,d)
        margin=g if sign(g-h)<=0 else h
        rows.append((i,g,h,sign(g),sign(h),box(margin)))
    return (l,r),f,rows,sign(D(d-1,d))

ranking=[]
for ia,orig in outs.items():
    I,f,rows,en=score(ia)
    print("EXACT",ia,"origin",orig[0],"theta1",f,I,"endpoint sign",en,
          "interior signs",[(i,s,t) for i,g,h,s,t,box in rows])
    for i,g,h,s,t,box in rows:
        rec=(ia,orig[0],i,f,I,g,h)
        ranking.append((box,rec))
        if s>0 and t>0: print("HIT",rec)
best=max(box[0] for box,rec in ranking)
for box,rec in ranking:
    if box[1]>=best: print("CLOSEST",rec,"margin enclosure",box)
```
