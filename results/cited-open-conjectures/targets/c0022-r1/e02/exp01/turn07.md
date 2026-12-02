```python
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np
import sympy as sp

# Complete the mixed puncture/shorten screen for the extended ternary Golay
# code. Its syndrome dimension is six. Contracting two independent columns
# leaves rank at most four, and any vector in the span of the retained
# columns is reachable in at most rank steps (all nonzero multiples allowed).
H = np.zeros((6,12), dtype=np.int16)
for j in range(6):
    H[j,j:j+6] = [2,2,1,2,0,1]
H[:,-1] = -H[:,:-1].sum(axis=1)%3
assert not np.any(H@H.T%3)
powers = 3**np.arange(6)
words = (np.arange(729)[:,None]//powers%3)@H%3
assert Counter(np.count_nonzero(words,axis=1)) == {0:1,6:264,9:440,12:24}
cols = [tuple(v) for v in H.T] + [tuple(2*v%3) for v in H.T]
assert len(set(cols))==24 and (0,)*6 not in cols
shift = list(range(1,11))+[0,11]
assert not np.any(H[:,shift]@H.T%3)

def one_puncture(p):
    col = H[:,p]
    t = int(np.flatnonzero(col)[0])
    A = (H-col[:,None]*(int(col[t])*H[t,:])[None,:])%3
    A = np.delete(np.delete(A,t,axis=0),p,axis=1)
    powers = 3**np.arange(5)
    V = np.arange(243)[:,None]//powers%3
    T = np.stack([((V+m*v)%3)@powers for v in A.T for m in (1,2)])
    tally = Counter()
    for mask in range(1<<11):
        kept = [j for j in range(11) if mask>>j&1]
        if len(kept)<5:
            tally["small"]+=1
            continue
        N = T[[2*j+m for j in kept for m in (0,1)]]
        assert len(set(N[:,0]))==len(N) and 0 not in N[:,0]
        dist = np.full(243,-1,dtype=np.int8)
        front = np.array([0]); dist[0]=0
        d=0
        while True:
            cand = N[:,front].ravel()
            fresh = cand[dist[cand]<0]
            if not len(fresh): break
            d+=1
            dist[fresh]=d
            front=np.flatnonzero(dist==d)
        if d<5:
            tally["small"]+=1
            continue
        assert d==5
        b,c=[],[]
        for j in range(d+1):
            nbr=dist[N[:,dist==j]]
            inward=(nbr==j-1).sum(axis=0); outward=(nbr==j+1).sum(axis=0)
            if np.any(inward!=inward[0]) or np.any(outward!=outward[0]):
                tally["nonDR"]+=1
                break
            if j: c.append(int(inward[0]))
            if j<d: b.append(int(outward[0]))
        else:
            tally[tuple(b),tuple(c)]+=1
    assert sum(tally.values())==2048
    return tally

mixed=Counter()
for p,mult in [(0,11),(11,1)]:
    for key,count in one_puncture(p).items():
        mixed[key]+=mult*count
print("TERNARY one puncture, all choices",dict(mixed))
many=3**12-2**12-12*2**11
print("TERNARY >=2 punctures:",many,"assignments, all diameter <=4 by rank")
assert many+sum(mixed.values())+4096==3**12

# Consolidate all distinct parents previously found. Close the list under
# connected DR distance unions so every distinct scored array is itself
# exhaustively tested as a parent. Count each (array,S) once, irrespective
# of how many constructions gave that array.
names={}
def add(name,b,c):
    names.setdefault((tuple(b),tuple(c)),name)
add("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3])
add("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3])
add("Ivanov-Ivanov-Faradjev",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7])
add("Dodecahedron",[3,2,1,1,1],[1,1,1,2,3])
add("Tutte 12-cage",[3,2,2,2,2,2],[1,1,1,1,1,3])
add("Line of Tutte 12-cage",[4,2,2,2,2,2],[1,1,1,1,1,2])
add("Binary Golay 23",[23,22,21,20,3,2,1],[1,2,3,20,21,22,23])
add("Binary Golay 22",[22,21,20,3,2,1],[1,2,3,20,21,22])
add("Ternary Golay 11",[22,20,18,2,1],[1,2,9,20,22])
for name,k,mu in [("Petersen",3,1),("Clebsch",5,2),("Hoffman-Singleton",7,1),
                  ("Gewirtz",10,2),("M22",16,4),("Higman-Sims",22,6)]:
    add(name+" double",[k,k-1,k-mu,mu,1],[1,mu,k-mu,k-1,k])
for q,ns in [(2,range(5,13)),(3,(5,6))]:
    for n in ns:
        add("H(%d,%d)"%(n,q),[(n-i)*(q-1) for i in range(n)],range(1,n+1))
add("Folded 12-cube",range(12,6,-1),[1,2,3,4,5,12])
for key in mixed:
    if isinstance(key,tuple): add("Ternary mixed",*key)

def fusions(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[j]-c[j] for j in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        Z=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert not np.any(Z%c[j+1])
        M.append(Z//c[j+1])
    assert np.all(T@M[-1]==a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(Z>=0) for Z in M) and np.all(sum(M)==sum(M)[0,:])
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            B=sum(M[s] for s in S)
            L=[[0]]; unseen=set(range(1,d+1))
            while True:
                w=B[:,L[-1]].sum(axis=1)
                new=sorted(t for t in unseen if w[t])
                if not new: break
                L.append(new); unseen.difference_update(new)
            if unseen: yield S,"disconnected",None; continue
            if len(L)<6: yield S,"small",None; continue
            C=np.stack([B[:,v].sum(axis=1) for v in L],axis=1)
            if any(np.any(C[v]!=C[v[0]]) for v in L):
                yield S,"unequal",None; continue
            Q=C[[v[0] for v in L]]
            new=tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1)))
            if S==(1,): assert new==ia
            yield S,"DR",new

todo=list(names); totals=Counter(); source=defaultdict(list)
for ia in todo:
    for S,status,new in fusions(ia):
        totals[status]+=1
        if new:
            source[new].append((names[ia],S))
            if new not in names:
                names[new]=names[ia]+" S="+str(S)
                todo.append(new)
print("CLOSED SCAN",len(todo),"arrays",sum(totals.values()),dict(totals))

x=sp.Symbol("x")
signpairs=Counter(); endpoints=Counter(); ranking=[[],[]]
for ia in todo:
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc; k=b[0]
    a=[k-b[t]-c[t] for t in range(d+1)]
    p,Q=1,x
    for j in range(1,d+1): p,Q=Q,sp.expand((x-a[j])*Q-b[j-1]*c[j]*p)
    roots=sorted((I,f) for f,e in sp.factor_list(Q)[1]
                 for I,m in sp.Poly(f,x).intervals(eps=sp.Rational(1,10**40)))
    assert len(roots)==d+1 and roots[-1][0]==(k,k)
    assert all(roots[j][0][1]<roots[j+1][0][0] for j in range(d))
    (l,r),f=roots[-2]
    def rem(z): return sp.rem(z,f,x,domain=sp.QQ)
    u=[sp.Integer(1),rem(x/k)]
    for j in range(1,d): u.append(rem(((x-a[j])*u[-1]-c[j]*u[-2])/b[j]))
    assert rem((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j): return rem(i*i*(1-u[j])-j*j*(1-u[i]))
    def box(z):
        low=high=0
        for coef in sp.Poly(z,x).all_coeffs():
            vals=(l*low,l*high,r*low,r*high)
            low=min(vals)+coef; high=max(vals)+coef
        return low,high
    def sign(z):
        if z==0:return 0
        low,high=box(z); assert low>0 or high<0
        return 1 if low>0 else -1
    en=sign(D(d-1,d))
    endpoints[en]+=1; j=d-1 if en>0 else d
    for i in range(d//2+1,d-1):
        g,h=D(i,d-1),D(i,d)
        signpairs[sign(g),sign(h)]+=1
        if sign(g)>0 and sign(h)>0: print("HIT",names[ia],ia,source[ia],f,(l,r),i,g,h)
        raw=g if sign(g-h)<=0 else h
        relative=rem(sp.Rational(i*i,j*j)*(1-u[j])*sp.invert(1-u[i],f,x,domain=sp.QQ))
        for rank,val in zip(ranking,(raw,relative)):
            rank.append((box(val),names[ia],i,val,g,h))
    Rj=rem(j*j*(1-u[1])*sp.invert(1-u[j],f,x,domain=sp.QQ))
    print("SCORED",names[ia],"d",d,"theta1 factor",f,"best endpoint",j,"R=",Rj)
print("SIGN PAIRS",dict(signpairs),"ENDPOINT sign(D(d-1,d))",dict(endpoints))
for tag,rank in zip(("max min(D1,D2)","max R_i/max(R_endpoints)"),ranking):
    best=max(rec[0][0] for rec in rank)
    print(tag,[rec[1:] for rec in rank if rec[0][1]>=best])
```
