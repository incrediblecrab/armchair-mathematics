```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import comb
from time import monotonic
from pysat.card import CardEnc
from pysat.solvers import Minisat22

start = monotonic()
C = range(4)
def canon(F):
    return tuple(sorted(tuple(sorted(t)) for t in F))

@lru_cache(None)
def triang(P):
    if len(P) < 3:
        return ((),)
    return tuple(((P[0],P[i],P[-1]),)+L+R for i in range(1,len(P)-1)
                 for L in triang(P[:i+1]) for R in triang(P[i:]))

def split(q,b):
    a,x,c,y = q
    return ((a,x,y),(x,c,y)) if b else ((a,x,c),(a,c,y))

frames = []
def add_orbits(name,n,Fs,perms):
    seen = set()
    for F in Fs:
        F = canon(F)
        if F not in seen:
            frames.append((n,name,F))
            seen.update(canon(tuple(p[v] for v in t) for t in F) for p in perms)

for h in (2,3):
    for w in range(h,12//h+1):
        sq = [(i*w+j,i*w+j+1,(i+1)*w+j+1,(i+1)*w+j)
              for i in range(h-1) for j in range(w-1)]
        perms = []
        for sy,sx,tr in product(range(2),repeat=3):
            if tr and h!=w:
                continue
            p=[]
            for i,j in product(range(h),range(w)):
                I,J = (j,i) if tr else (i,j)
                p.append((h-1-I if sy else I)*w+(w-1-J if sx else J))
            perms.append(p)
        add_orbits("grid",h*w,([t for q,b in zip(sq,bits) for t in split(q,b)]
                    for bits in product(range(2),repeat=len(sq))),perms)

for k in range(3,7):
    inner=tuple(range(k,2*k))
    sq=[(i,(i+1)%k,inner[(i+1)%k],inner[i]) for i in range(k)]
    caps=[(2*k,triang(inner))]
    if 2*k+1<=12:
        caps.append((2*k+1,[tuple((inner[i],inner[(i+1)%k],2*k) for i in range(k))]))
    for n,caplist in caps:
        perms=[[((s*v+d)%k)+(v//k)*k if v<2*k else v for v in range(n)]
               for d in range(k) for s in (-1,1)]
        add_orbits("annular",n,([t for q,b in zip(sq,bits) for t in split(q,b)]+list(cap)
                    for bits in product(range(2),repeat=k) for cap in caplist),perms)

for closed in (False,True):
    for k in range(3,12):
        F=tuple((k,i,(i+1)%k) for i in range(k if closed else k-1))
        frames.append((k+1,"fan",canon(F)))

def analyze(n,F):
    nf=len(F)
    inc=defaultdict(list)
    N=[set() for _ in range(n)]
    for i,t in enumerate(F):
        for u,v in combinations(t,2):
            inc[u,v].append((i,next(z for z in t if z not in (u,v))))
            N[u].add(v)
            N[v].add(u)
    # Actions: an optional single triangular face guard, or one guarded
    # quadrilateral path occupying a pair of faces. A face is used at most once.
    A=[("T",t,(i,)) for i,t in enumerate(F)]
    dual=[[] for _ in F]
    for (u,v),L in inc.items():
        if len(L)==2:
            (i,x),(j,y)=L
            dual[i].append(j)
            dual[j].append(i)
            A.extend((kind,(u,x,v,y),(i,j)) for kind in ("E","O","R"))
    L=len(A)
    cov=lambda v:L+1+v
    V=lambda v,c:1+4*v+c
    off=4*n
    uses=[[] for _ in F]
    covers=[[] for _ in N]
    master=[[i for i in range(nf+1,L+1)]]
    for i,(_,q,fs) in enumerate(A,1):
        for f in fs: uses[f].append(i)
        for v in q: covers[v].append(i)
    for ids in uses:
        master.extend([-i,-j] for i,j in combinations(ids,2))
    for v,ids in enumerate(covers):
        master.append([-cov(v)]+ids)
        master.extend([-i,cov(v)] for i in ids)
    budget=12-n
    if budget<nf:
        master.extend(CardEnc.atmost(lits=list(range(1,nf+1)),bound=budget,top_id=L+n).clauses)

    clauses=[[V(0,0)]]
    for v in range(n):
        B=[V(v,c) for c in C]
        clauses.append(B)
        clauses.extend([-i,-j] for i,j in combinations(B,2))
        r=min(3,len(N[v]))
        for S in combinations(C,r-1):
            clauses.append([off+cov(v)]+[V(w,c) for w in N[v] for c in C if c not in S])
    eq={}
    def equal(u,v):
        key=tuple(sorted((u,v)))
        if key not in eq:
            e=off+L+n+len(eq)+1
            eq[key]=e
            for c in C:
                clauses.extend(([-V(u,c),-V(v,c),e],[-e,-V(u,c),V(v,c)]))
        return eq[key]
    for i,(kind,q,_) in enumerate(A,1):
        g=-(off+i)
        if kind=="T":
            clauses.extend([g,-equal(u,v)] for u,v in combinations(q,2))
        else:
            a,x,b,y=q
            clauses.extend([g,-equal(u,v)] for u,v in ((a,x),(x,b),(b,y),(y,a)))
            p,h=equal(a,b),equal(x,y)
            clauses.append([g,p,h] if kind=="E" else [g,p,-h] if kind=="O" else [g,-p,h])
    proper=[-equal(u,v) for u,v in inc]
    @lru_cache(None)
    def count(S,b):
        if not S: return 1
        bit=S & -S
        i=bit.bit_length()-1
        R=S^bit
        return (count(R,b)+(count(R,b-1) if b else 0)
                +3*sum(count(R^(1<<j),b) for j in dual[i] if R>>j&1))
    specs=count((1<<nf)-1,budget)-sum(comb(nf,j) for j in range(min(nf,budget)+1))
    count.cache_clear()
    witnesses=0
    with Minisat22(bootstrap_with=master) as M, Minisat22(bootstrap_with=clauses) as S:
        while M.solve():
            if monotonic()-start>267:
                return None
            model={i for i in M.get_model() if i>0}
            chosen=[i for i in range(1,L+1) if i in model]
            fixed=[off+i for i in chosen]+[(off+cov(v))*(1 if cov(v) in model else -1) for v in range(n)]
            if not S.solve(assumptions=fixed+proper) and not S.solve(assumptions=fixed):
                acts=[A[i-1] for i in chosen]
                print("CANDIDATE base triangles",F,"actions",acts,flush=True)
                def allowed(kind,t):
                    if kind=="T": return len(set(t))==3
                    a,x,b,y=t
                    return (not ({a,b}&{x,y}) and
                            ((a==b or x==y) if kind=="E" else
                             (a==b or x!=y) if kind=="O" else (x==y or a!=b)))
                uncovered=set(range(n))-{v for _,q,_ in acts for v in q}
                checked=0
                for tail in product(C,repeat=n-1):
                    c=(0,)+tail
                    checked+=1
                    if all(allowed(k,tuple(c[v] for v in q)) for k,q,_ in acts):
                        assert any(len({c[w] for w in N[v]})<min(3,len(N[v])) for v in uncovered)
                print("independent exhaustive rejection, first color fixed:",checked,flush=True)
                raise SystemExit
            model2=set(S.get_model())
            c=[next(k for k in C if V(v,k) in model2) for v in range(n)]
            bad=[v for v in range(n) if len({c[w] for w in N[v]})<min(3,len(N[v]))]
            invalid=[]
            for i,(k,q,_) in enumerate(A,1):
                t=[c[v] for v in q]
                if k=="T": good=len(set(t))==3
                else:
                    a,x,b,y=t
                    good=(a!=x and x!=b and b!=y and y!=a and
                          ((a==b or x==y) if k=="E" else
                           (a==b or x!=y) if k=="O" else (x==y or a!=b)))
                if not good: invalid.append(i)
            blocker=invalid+[-cov(v) for v in bad]
            assert all(i not in model for i in invalid) and all(cov(v) in model for v in bad)
            M.add_clause(blocker)
            witnesses+=1
    return specs,witnesses

frames.sort()
summary=defaultdict(Counter)
print("base disks by size/family",sorted(Counter((n,k) for n,k,F in frames).items()),flush=True)
for ix,(n,k,F) in enumerate(frames):
    ans=analyze(n,F)
    if ans is None:
        print("budget cutoff at",ix,n,k,flush=True)
        break
    specs,wit=ans
    s=summary[k]
    s["bases"]+=1
    s["specifications"]+=specs
    s["witnesses"]+=wit
    s["max_witnesses_on_one_base"]=max(s["max_witnesses_on_one_base"],wit)
    if ix+1==len(frames) or frames[ix+1][0]!=n:
        print("through n =",n,"elapsed",round(monotonic()-start,1),flush=True)
print("certified coverage",dict(summary),flush=True)
```
