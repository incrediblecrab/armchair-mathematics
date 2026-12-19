```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from random import Random
from pysat.solvers import Solver

def tri(a,b,c): return tuple(sorted((a,b,c)))

@lru_cache(None)
def words(m,proper=True):
    out=[(0,)]
    for i in range(1,m):
        out=[s+(c,) for s in out for c in range(min(3,max(s)+1)+1)
             if not proper or c!=s[-1]]
    return tuple(s for s in out if not proper or s[-1]!=s[0])

@lru_cache(None)
def polygons(i,j):
    if j-i<2: return ((),)
    return tuple(a+b+((i,k,j),) for k in range(i+1,j)
                 for a in polygons(i,k) for b in polygons(k,j))

@lru_cache(None)
def exteriors(m):
    ws=words(m); full=(1<<len(ws))-1
    neq={(i,j):sum(1<<k for k,s in enumerate(ws) if s[i]!=s[j])
         for i in range(m) for j in range(i+1,m)}
    out=[]
    for F in polygons(0,m-1):
        mask=full
        for f in F:
            for e in combinations(f,2): mask &= neq[e]
        out.append((mask,F))
    return out

def strip(A,B,steps):
    i=j=0; F=[]
    for x in steps:
        if x: F.append(tri(A[i],B[j],B[j+1])); j+=1
        else: F.append(tri(A[i],A[i+1],B[j])); i+=1
    assert (i+1,j+1)==(len(A),len(B))
    return F

def make(r,m,control):
    t=1 if control else r.choice((2,3,3,4,5,6))
    b=0 if control else r.randrange(1,6)
    H=list(range(m,m+t)); V=list(range(m+t,m+t+b))
    S=[0]*(m-1)+[1]*(t-1); r.shuffle(S)
    top=strip(list(range(m)),H,S)
    T=[0]*(t-1)+[1]*max(0,b-1); r.shuffle(T)
    bot=strip(H,V,T) if b else []
    F=set(top+bot); n=m+t+b
    p=r.choice((0.3,0.65,0.85,1.0)); q=r.choice((0,0.2,0.65,1))
    for f in top+bot:
        nw=sum(a<m for a in f)
        prob=1 if control else p if nw==2 else q if nw==1 else r.choice((0,0.25,0.8))
        if r.random()<prob:
            F.remove(f)
            F.update(tri(a,b,n) for a,b in combinations(f,2)); n+=1
    # The unglued W path is replaced by the polygon cap, not by an extra W chord in the patch.
    O=tuple(range(m))+(H[-1],)+tuple(reversed(V))+((H[0],) if t>1 else ())
    if not control:
        for _ in range(r.randrange(4)):
            if r.random()<0.55:
                i=r.choice([i for i in range(len(O)) if min(O[i],O[(i+1)%len(O)])>=m])
                a,b=O[i],O[(i+1)%len(O)]; F.add(tri(a,b,n))
                O=O[:i+1]+(n,)+O[i+1:]
            else:
                f=r.choice(sorted(f for f in F if max(f)>=m)); F.remove(f)
                F.update(tri(a,b,n) for a,b in combinations(f,2))
            n+=1
    return n,O,tuple(sorted(F))

def analyze_graph(m,n,O,F):
    N=[set() for _ in range(n)]; count=Counter()
    for f in F:
        for a,b in combinations(f,2): N[a].add(b); N[b].add(a); count[a,b]+=1
    boundary={tuple(sorted((O[i-1],O[i]))) for i in range(len(O))}
    assert len(set(O))==len(O) and n-len(count)+len(F)==1
    assert all(v==(1 if e in boundary else 2) for e,v in count.items()) and boundary<=count.keys()
    W=set(range(m)); T=[]
    for u in range(m,n):
        T += [u]*(min(3,len(N[u]))-min(3,len(W&N[u])))
    M={}
    def aug(u,seen):
        for v in N[u]-W:
            if v in seen: continue
            seen.add(v)
            if v not in M or aug(M[v],seen): M[v]=u; return True
        return False
    deficit=len(T)-sum(aug(u,set()) for u in T)
    return N,deficit

def clauses(N,m):
    lit=lambda v,c:4*v+c+1
    cls=[]
    for v in range(len(N)):
        z=[lit(v,c) for c in range(4)]
        cls.append(z); cls.extend([-i,-j] for i,j in combinations(z,2))
    sig={u:4*len(N)+u+1 for u in range(m,len(N))}
    for u,s in sig.items():
        for banned in combinations(range(4),min(3,len(N[u]))-1):
            cls.append([-s]+[lit(v,c) for v in N[u] for c in range(4) if c not in banned])
    return cls,sig

def bits(mask):
    while mask:
        x=mask&-mask; yield x.bit_length()-1; mask-=x

def fixed(w): return [4*i+c+1 for i,c in enumerate(w)]

def run():
    r=Random(6017491); hist=Counter(); dist=Counter(); best=None; bestjoint=None
    for idx in range(2200):
        m=(5,6,7,8)[idx%4] if idx<4 else r.choices((5,6,7,8,9),(3,4,4,2,1))[0]
        ctrl=idx<4
        n,O,F=make(r,m,ctrl)
        N,d=analyze_graph(m,n,O,F)
        if not d: hist["matched"]+=1; continue
        hist["failed matching"]+=1
        ws=words(m); caps=exteriors(m); cls,sig=clauses(N,m); allon=list(sig.values())
        with Solver(name='g4',bootstrap_with=cls) as sol:
            A=sum(1<<j for j,w in enumerate(ws) if sol.solve(assumptions=fixed(w)+allon))
            vals=[(A&B).bit_count() for B,_ in caps]; k=min(vals)
            h=vals.index(k); B,G=caps[h]
            hist["exterior retriangulations"]+=len(caps)
            hist["empty intersections"]+=vals.count(0)
            hist["singleton intersections"]+=vals.count(1)
            dist[m,k]+=1
            if ctrl:
                assert all(bool(A>>j&1)==(max(w)<3) for j,w in enumerate(ws))
                assert max(vals)==min(vals)==1
            low=[sig[u] for u in sig if len(N[u])<=3]
            high=[u for u in sig if len(N[u])>=4]
            joint=[]
            if k<=4 and len(high)>=2:
                for j in bits(B&~A):
                    f=fixed(ws[j])+low
                    if not sol.solve(assumptions=f): continue
                    if not all(sol.solve(assumptions=f+[sig[u]]) for u in high): continue
                    S=high[:]
                    for u in high:
                        t=[v for v in S if v!=u]
                        if not sol.solve(assumptions=f+[sig[v] for v in t]): S=t
                    assert len(S)>=2
                    joint.append((''.join(map(str,ws[j])),tuple(S)))
            if joint: hist["patches with coupled high-star rejection in tested minimizing cap"]+=1
            key=(k,-len(joint),-m,n,idx)
            if (not ctrl and (best is None or key<best[0])) or (joint and (bestjoint is None or key<bestjoint[0])) or not k:
                fullws=words(m,False)
                AF=sum(1<<j for j,w in enumerate(fullws) if sol.solve(assumptions=fixed(w)+allon))
                info=(key,dict(m=m,n=n,deficit=d,outer=O,patch=F,cap=G,
                               unrestricted_interface=(AF.bit_count(),len(fullws)),cycle=(A.bit_count(),len(ws)),
                               exterior=B.bit_count(),intersection=[''.join(map(str,ws[j])) for j in bits(A&B)],
                               coupled=joint))
                if not ctrl and (best is None or key<best[0]): best=info
                if joint and (bestjoint is None or key<bestjoint[0]): bestjoint=info
                if not k: print("EMPTY CANDIDATE",info,flush=True); break
    print("counts",dict(hist),"distribution (m,min intersection)",sorted(dist.items()))
    print("best noncontrol",best)
    print("best coupled",bestjoint)
run()
```
