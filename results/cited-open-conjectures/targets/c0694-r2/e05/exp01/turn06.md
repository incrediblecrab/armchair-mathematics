```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from random import Random
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

@lru_cache(None)
def parts(n,m=16):
    return ((),) if not n else tuple((a,)+p for a in range(min(n,m),0,-1) for p in parts(n-a,a))

@lru_cache(None)
def chi(lam,mu):
    if not mu: return int(not lam)
    B={(lam[i] if i<len(lam) else 0)+15-i for i in range(16)}
    ans=0
    for b in B:
        a=b-mu[0]
        if a<0 or a in B: continue
        nb=sorted((B-{b})|{a},reverse=True)
        nu=tuple(x for i,v in enumerate(nb) if (x:=v-15+i)>0)
        ans+=(-1)**sum(a<v<b for v in B)*chi(nu,mu[1:])
    return ans

I=bytes(range(16))
def table(g): return g+bytes(range(16,256))
def mul(g,h): return g.translate(table(h))
def inv(g): return bytes(g.index(i) for i in range(len(g)))
def perm(cycs):
    p=bytearray(I)
    for q in cycs:
        for i,j in zip(q,q[1:]+q[:1]): p[i]=j
    return bytes(p)

def desc(g,k):
    nxt=[]; gap=[]; seen=(1<<k)-1
    for i in range(k):
        j=g[i]; a=0
        while j>=k:
            seen|=1<<j; j=g[j]; a+=1
        nxt.append(j); gap.append(a)
    rest=[]
    for i in range(k,16):
        if seen&(1<<i): continue
        j=i; a=0
        while not seen&(1<<j):
            seen|=1<<j; j=g[j]; a+=1
        rest.append(a)
    return bytes(nxt),bytes(gap),tuple(sorted(rest,reverse=True))

P=parts(16); pi={q:i for i,q in enumerate(P)}
shapes=[(8,2,1,1,1,1,1,1),(7,3,2,1,1,1,1),(7,2,2,2,2,1),
        (6,4,2,2,1,1),(6,3,3,2,2),(5,5,2,2,2),(4,4,4,4)]
Z=np.array([[chi(lam,p) for lam in shapes] for p in P],dtype=np.int32)
T=[perm([q]) for q in combinations(I,2)]
forb={mul(t,u) for j,t in enumerate(T) for u in T[:j]}
rng=Random(51642)
for cs in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
    k=sum(map(len,cs)); c=perm(cs); K=[]
    for shifts in product(*(range(len(q)) for q in cs)):
        r=list(range(k))
        for q,a in zip(cs,shifts):
            for i,j in enumerate(q): r[j]=q[(i+a)%len(q)]
        r=bytes(r); K.append((table(r+I[k:]),inv(r)))
    def key(g):
        s,d,p=desc(g,k)
        return min((bytes(s[i] for i in u).translate(r),bytes(d[i] for i in u)) for r,u in K),p
    S=list(map(bytes,permutations(range(k))))
    si={s:i for i,s in enumerate(S)}
    # Columns are orbital sums over translates by h in S_k of the seven zero-content characters.
    groups=defaultdict(list)
    for h in S:
        groups[key(h+I[k:])].append(table(inv(h)+I[k:]))
    hs=[h for group in groups.values() for h in group]
    starts=np.cumsum([0]+[len(group) for group in groups.values()][:-1])
    mult=np.array([[si[s.translate(h)] for h in hs] for s in S])
    cyc=[]
    for s in S:
        seen=set(); cy=[]
        for i in range(k):
            if i in seen: continue
            j=i; mask=0
            while j not in seen:
                mask|=1<<j; seen.add(j); j=s[j]
            cy.append(mask)
        cyc.append(tuple(cy))
    @lru_cache(1024)
    def types(d,p):
        w=[0]*(1<<k)
        for mask in range(1,1<<k):
            b=mask&-mask
            w[mask]=w[mask^b]+1+d[b.bit_length()-1]
        return np.array([pi[tuple(sorted(p+tuple(w[b] for b in q),reverse=True))] for q in cyc])
    def feat(keyg):
        (s,d),p=keyg
        a=Z[types(d,p)[mult[si[s]]]]
        return np.add.reduceat(a,starts,axis=0).ravel()
    pinned={key(g):-1 for g in forb|{mul(u,c) for u in forb}}
    pinned.update({key(I):119,key(c):119})
    eq=np.array([feat(q) for q in pinned],dtype=np.int64)
    rhs=np.array(list(pinned.values()),dtype=np.int64)
    def piv(A,p=1000003):
        R=A%p; h=0; cols=[]
        for j in range(R.shape[1]):
            nz=np.flatnonzero(R[h:,j])
            if not len(nz): continue
            i=h+int(nz[0]); R[[h,i]]=R[[i,h]]
            row=R[h]*pow(int(R[h,j]),-1,p)%p
            R[h+1:]=(R[h+1:]-R[h+1:,j:j+1]*row)%p
            cols.append(j); h+=1
            if h==len(R): break
        return cols
    cols=piv(eq); rows=piv(eq[:,cols].T)
    dm=lambda a: DomainMatrix.from_list(a.tolist(),ZZ)
    y,den=dm(eq[np.ix_(rows,cols)]).solve_den(dm(rhs[rows,None]),method="rref")
    yn=np.array([int(v[0]) for v in y.to_list()],dtype=object)
    residual=eq[:,cols].astype(object)@yn-int(den)*rhs.astype(object)
    print("branch",tuple(map(len,cs)),"trial dimension",eq.shape[1],"pin rank",len(cols),
          "interpolant nonzero residuals",int(np.count_nonzero(residual)),flush=True)
    if np.any(residual):
        print("exact trial pin ranks",dm(eq).rank(),dm(np.c_[eq,rhs]).rank(),flush=True)
        continue
    samples=set()
    for s in S:
        g=s+I[k:]
        if (k-len(cyc[si[s]]))%2==0:
            samples.add(key(g))
        for _ in range(5):
            a=g
            for j in range((k-len(cyc[si[s]]))%2+2*rng.randrange(1,4)):
                a=mul(rng.choice(T),a)
            samples.add(key(a))
    for _ in range(1000):
        a=I
        for j in range(2*rng.randrange(2,12)):
            a=mul(rng.choice(T),a)
        samples.add(key(a))
    samples-=set(pinned)
    A=np.array([feat(q) for q in sorted(samples)])
    # Minimize the maximum violation of 0 <= 120 f <= 120 on the sample.
    # All odd equations hold everywhere for every trial coefficient vector.
    scale=np.maximum(1,np.maximum(abs(eq).max(0),abs(A).max(0)))
    eqs=eq[rows]/scale
    U=np.vstack([A,-A])/scale
    lp=linprog(np.r_[np.zeros(eq.shape[1]),1.],
               A_ub=np.c_[U,-np.ones(len(U))],b_ub=np.repeat([119.,1.],len(A)),
               A_eq=np.c_[eqs,np.zeros(len(rows))],b_eq=rhs[rows],
               bounds=[(None,None)]*eq.shape[1]+[(0,None)],method="highs",
               options={"time_limit":50.})
    print("bounded sample rows",len(A),"LP status",lp.status,"sample violation",lp.fun,flush=True)
```
