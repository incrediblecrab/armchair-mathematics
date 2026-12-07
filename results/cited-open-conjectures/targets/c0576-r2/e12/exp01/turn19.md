```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer
from pysat.formula import IDPool

start=monotonic()
E=255
def sub(f,g): return f&g==f
def pr(s):
    v={0}
    for i in range(1,8):
        if s>>(i-1)&1:v|={w^i for w in v}
    return min(3,len(v).bit_length()-1+bool(s&128))
rk=[s.bit_count()+pr(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|1<<i] for i in range(8) if not f>>i&1)]
P,L,R,H=[[f for f in fl if rk[f]==k] for k in range(1,5)]
I={(p,b):[g for g in fl if p!=g!=b and sub(p,g) and sub(g,b)] for p,b in combinations(fl,2) if sub(p,b)}
hs={f:[h for h in H if sub(f,h)] for f in L+R}
rs={l:[r for r in R if sub(l,r)] for l in L}
atoms={(p,b):[g for g in gs if rk[g]==rk[p]+1] for (p,b),gs in I.items()}
parts=set()
for (p,b),gs in I.items():
    if not gs:continue
    choices={g:{x for x in atoms[p,b] if sub(x,g)} for g in gs}
    def partition(A,W):
        if not A:
            F=tuple(sorted(g for g in W if rk[g]>=2))
            if len(F)>1:parts.add((p,b,F))
            return
        a=min(A)
        for g,C0 in choices.items():
            if a in C0 and C0<=A:partition(A-C0,W+(g,))
    partition(set(atoms[p,b]),())
perms=[]
for x,y,z in permutations(range(1,8),3):
    if x^y==z:continue
    img=[(x if i&1 else 0)^(y if i&2 else 0)^(z if i&4 else 0) for i in range(1,8)]+[8]
    perms.append([sum(1<<(j-1) for i,j in enumerate(img) if f>>i&1) for f in range(256)])
def orbit(T,G):return {tuple(sorted(g[s] for s in T)) for g in G}
def stab(T,G):return [g for g in G if tuple(sorted(g[s] for s in T))==T]
def C(t,k):return comb(t,k) if t>=k else 0
def BB(t):return t*(t-1)//2
def Q(z):
    q=35-sum(C(z[h],4) for h in H)
    for r in R:
        for k in range(3,z[r]+1):
            q+=C(k-1,2)*(k-7+sum(z[h]-k for h in hs[r]))
    for l in L:
        for k in range(2,z[l]+1):
            q-=(k-1)*(BB(k-6+sum(z[r]-k for r in rs[l]))-
                         sum(BB(z[h]-k-sum(z[r]-k for r in rs[l] if sub(r,h))) for h in hs[l]))
    return q
def V(z):
    @lru_cache(None)
    def v(p,b):
        if not I[p,b]:return 1
        a=(b&~p)&-(b&~p)
        return sum((z[p]-z[g]+(z[b]-z[p])*bool(g&a))*C(rk[b]-rk[p]-2,rk[g]-rk[p]-1)*v(p,g)*v(g,b) for g in I[p,b])
    return v(0,E)

# At h=5 with binary lines, the two size-four maximum-hyperplane
# orbits were excluded in turn 15. Impose their complement globally.
# A nonspanning heavy pair now forces a size-five join of height five,
# a common binary line of height one, and two heights exactly three.
def binary_branches():
    five=[b for b in H if b.bit_count()==5]
    ok={(r,s) for r in R for s in R if r!=s and
        (rk[r|s]==5 or (rk[r&s]==2 and any(sub(r|s,b) for b in five)))}
    result=[];level=[()];levels=[]
    while level:
        levels.append(len(level));seen=set();nxt=[]
        for S in level:
            J=stab(S,perms)
            isolated=[r for r in S if all(r==s or rk[r|s]==5 for s in S)]
            yy={tuple(zip(isolated,vs)) for vs in product(*[range(3,1+min(5 if h.bit_count()==5 else 4 for h in hs[r])) for r in isolated])}
            while yy:
                t=min(yy);o={tuple(sorted((g[r],v) for r,v in t)) for g in J};yy-=o
                Y=dict.fromkeys(S,3);Y.update(t)
                result.append((Y,len(perms)*len(o)//len(J)))
            for r in R:
                if r in S or any((r,s) not in ok for s in S):continue
                if any(rk[s|t]==5 for s,t in combinations([s for s in S if rk[r|s]==5],2)):continue
                T=tuple(sorted(S+(r,)))
                if T in seen:continue
                seen.update(orbit(T,perms));nxt.append(T)
        level=nxt
    print("binary h=5 all maxima size five: support orbits by cardinality",levels,
          "height branches",len(result),"labelled",sum(v for _,v in result),flush=True)
    return result

# At h=5 with a unique line l of height three and other lines <=1,
# every heavy triple either contains l or spans it. Two exterior ones
# must be nonspanning: otherwise they form a banned triple with any
# rank-three flat through l. A nonspanning exterior pair forces both
# heights to three and their intersection to a line of height one.
def marked_branches(l,G):
    rr=rs[l];ext=[r for r in R if rk[l|r]==5]
    level=[()];out=[]
    while level:
        seen=set();nxt=[]
        for T in level:
            J=stab(T,G)
            U={tuple((r,v) for r,v in zip(rr,vs) if v) for vs in product(range(3),repeat=6)
               if sum(vs)<=5 and all(sum(v for r,v in zip(rr,vs) if sub(r,h))<=2 for h in hs[l])}
            while U:
                u=min(U);o={tuple(sorted((g[r],v) for r,v in u)) for g in J};U-=o
                for a in ((3,4) if len(T)==1 else (3,)):
                    Y={r:3+dict(u).get(r,0) for r in rr};Y.update(dict.fromkeys(T,a))
                    out.append((Y,len(G)*len(o)//len(J)))
            for s in ext:
                if s in T or any(rk[s&t]!=2 for t in T):continue
                W=tuple(sorted(T+(s,)))
                if W not in seen:seen.update(orbit(W,G));nxt.append(W)
        level=nxt
    print("marked h=5 line",l,"branches",len(out),"labelled per line",sum(v for _,v in out),flush=True)
    return out

def run(l,deadline):
    G=[g for g in perms if not l or g[l]==l]
    branches=binary_branches() if not l else marked_branches(l,G)
    lo={f:0 for f in fl};hi={f:0 if rk[f]<2 else 1 if f in L else 5 for f in fl}
    lo[E]=hi[E]=8
    if l:
        lo[l]=hi[l]=3
        for r in R:
            if not sub(l,r):hi[r]=4 if rk[l|r]==5 else 2
    else:
        for h in H:
            if h.bit_count()==4:hi[h]=4
        for r in R:hi[r]=min(hi[h] for h in hs[r])
    sol=Solver(name="g4");pool=IDPool()
    one=pool.id();sol.add_clause([one])
    def add(seq):
        a=set(seq)
        if one in a or any(-i in a for i in a):return
        a.discard(-one);sol.add_clause(list(a))
    def Z(f,k):
        if k<=lo[f]:return one
        if k>hi[f]:return -one
        return pool.id((f,k))
    @lru_cache(None)
    def total(ls):
        if len(ls)<=1:return ls
        t=ITotalizer(lits=list(ls),ubound=len(ls),top_id=pool.top)
        pool.top=t.top_id;sol.append_formula(t.cnf.clauses)
        out=tuple(t.rhs);t.delete();return out
    def atmost(ls,k,cond=()):
        if one in cond:return
        ls=tuple(sorted(a for a in ls if a!=-one))
        k-=ls.count(one);ls=tuple(a for a in ls if a!=one)
        if k<0:add(cond)
        elif k<len(ls):add([*cond,-total(ls)[k]])
    def pack(p,b,W,m):
        ls=[Z(f,k) for f,w in W for k in range(1,hi[f]+1) for _ in range(w)]
        n=sum(w for f,w in W)-m
        for a in range(lo[p],hi[p]+1):
            for v in range(max(a,lo[b]),hi[b]+1):
                atmost(ls,m*v+n*a,(Z(p,a+1),Z(b,v+1)))
    for p,b in I:
        if rk[b]==rk[p]+1:
            for k in range(1,hi[p]+1):add([-Z(p,k),Z(b,k)])
    for f in L+R+H:
        for k in range(lo[f]+2,hi[f]+1):add([-Z(f,k),Z(f,k-1)])
    add([Z(h,5) for h in H]);add([Z(t,1) for t in L])
    for p,b,S in sorted(parts):pack(p,b,[(f,1) for f in S],1)
    for t in L:
        for r in R:
            if rk[t|r]==5:
                for k in range(1,hi[t]+1):add([-Z(t,k),-Z(r,8-k)])
    assert all(sum(hi[t] for t in T)<=7 for T in combinations(L,3))
    # Small cached blocks avoid a new large Euler totalizer for every
    # support. A selector enforces the final comparison under assumptions.
    blocksize=7
    @lru_cache(None)
    def merged(A,B):
        if not A:return B
        if not B:return A
        out=tuple(pool.id() for _ in range(len(A)+len(B)))
        for i,a in enumerate((one,)+A):
            for j,b in enumerate((one,)+B):
                if i+j:add([-a,-b,out[i+j-1]])
        return out
    def objective(weights,k):
        blocks=[]
        for i in range(0,len(H),blocksize):
            ls=tuple(sorted(x for h in H[i:i+blocksize] for x in weights.get(h,())))
            blocks.append(total(ls))
        while len(blocks)>2:
            blocks=[merged(blocks[j],blocks[j+1]) if j+1<len(blocks) else blocks[j] for j in range(0,len(blocks),2)]
        A,B=blocks;guard=pool.id()
        for i,a in enumerate((one,)+A):
            j=k+1-i
            if j<0:break
            if j<=len(B):add([-guard,-a,-((one,)+B)[j]])
        return guard
    def witness(z):
        W={};bad=[]
        for (p,b),gs in I.items():
            aa=atoms[p,b]
            if not gs:continue
            if rk[b]-rk[p]==2:
                w=[Fraction(z[g]-z[p]) for g in aa];w[0]+=z[b]-z[p]-sum(w)
                assert min(w)>=0 and w[0]>=z[aa[0]]-z[p]
            else:
                M=np.array([[sub(a,g) for a in aa] for g in gs],dtype=int)
                ds=np.array([z[g]-z[p] for g in gs],dtype=int)
                rr=linprog(np.zeros(len(aa)),A_ub=-M,b_ub=-ds,A_eq=[np.ones(len(aa))],b_eq=[z[b]-z[p]],bounds=(0,None),method="highs")
                if not rr.success:
                    assert rr.status==2
                    rr=linprog(-ds,A_ub=M.T,b_ub=np.ones(len(aa)),bounds=(0,None),method="highs")
                    assert rr.success
                    ww=[Fraction(float(x)).limit_denominator(10000) for x in rr.x]
                    den=lcm(*(x.denominator for x in ww));ww=[int(den*x) for x in ww]
                    m=max(sum(a for a,g in zip(ww,gs) if sub(t,g)) for t in aa)
                    assert min(ww)>=0 and sum(v*int(d) for v,d in zip(ww,ds))>m*(z[b]-z[p])
                    bad.append((p,b,tuple((g,v) for g,v in zip(gs,ww) if v),m))
                    continue
                w=[Fraction(float(x)).limit_denominator(10000) for x in rr.x]
            assert min(w)>=0 and sum(w)==z[b]-z[p] and all(sum(v for v,a in zip(w,aa) if sub(a,g))>=z[g]-z[p] for g in gs)
            W[p,b]=w
        return W,bad
    hist=Counter();learnt=set();tested=0;badmodels=0;zero=0;ex=None;pending=0
    # Try all structural impossibilities before spending time on the
    # remaining Euler thresholds; SAT timeouts are never exclusions.
    ordered=[]
    for Y,sz in branches:
        ass=[]
        for r in R:
            if r in Y:ass.extend([Z(r,Y[r]),-Z(r,Y[r]+1)])
            else:ass.append(-Z(r,3))
        sol.conf_budget(300)
        if sol.solve_limited(assumptions=ass) is False:
            hist["packing UNSAT",0]+=1;hist["packing UNSAT",1]+=sz
        else:ordered.append((Y,sz,ass))
        tested+=1
        if monotonic()>deadline:break
    print("line",l,"screened",tested,"out of",len(branches),"passed fast packing",len(ordered),
          "elapsed",round(monotonic()-start,1),flush=True)
    for Y,sz,ass in ordered:
        if monotonic()>deadline:break
        bh={h:max([0]+[v for r,v in Y.items() if sub(r,h)]) for h in H}
        if l:
            for h in hs[l]:bh[h]=3+sum(Y[r]-3 for r in rs[l] if sub(r,h))
        base={**dict.fromkeys(fl,0),**Y,**bh,E:8}
        if l:base[l]=3
        q=Q(base);wt={h:[] for h in H}
        for h in H:
            slope=sum(C(v,3) for r,v in Y.items() if sub(r,h))
            for j in range(bh[h]+1,hi[h]+1):
                w=slope-C(j-1,3)
                if l and sub(l,h):
                    w+=sum((k-1)*(j-1-k-sum(Y[r]-k for r in rs[l] if sub(r,h))) for k in (2,3))
                wt[h].extend([(Z(h,j) if w>0 else -Z(h,j))]*abs(w))
                q+=min(w,0)
        lim=-1-q
        if lim<0:state="Euler bound"
        else:
            aa=ass+[Z(h,bh[h]) for h in H]+[objective(wt,lim)]
            state="budget"
            local=min(deadline,monotonic()+7.5)
            while monotonic()<local:
                sol.conf_budget(1200);ans=sol.solve_limited(assumptions=aa)
                if ans is None:continue
                if not ans:state="Euler+packing UNSAT";break
                m=set(sol.get_model())
                z={f:sum(Z(f,k) in m for k in range(1,hi[f]+1)) for f in fl}
                assert Q(z)<=-1
                W,bad=witness(z)
                if bad:
                    badmodels+=1
                    for p,b,T,d in bad:
                        for key in {(g[p],g[b],tuple(sorted((g[f],v) for f,v in T)),d) for g in G}:
                            if key not in learnt:learnt.add(key);pack(*key)
                else:
                    v=V(z)
                    assert v>=0
                    if v:
                        state="counterexample";ex=(Q(z),v,[(f,z[f]) for f in fl if z[f]])
                        break
                    zero+=1
                    for g in G:add([-Z(g[f],z[f]) for f in L+R+H if z[f]>lo[f]])
        hist[state,0]+=1;hist[state,1]+=sz
        if ex:break
    print("RESULT line",l,"orbits / labelled per fixed line",dict(hist),
          "unprocessed",len(branches)-sum(v for (s,k),v in hist.items() if k==0),
          "failed exact witness models",badmodels,"weighted cuts",len(learnt),"exact nef V=0",zero,
          "candidate (Q,V,heights)",ex,"seconds",round(monotonic()-start,1),flush=True)
    total.cache_clear();merged.cache_clear();sol.delete()
    return ex
ex=run(0,start+193)
if not ex and monotonic()<start+260:ex=run(129,min(start+267,monotonic()+53))
if not ex and monotonic()<start+267:run(3,start+278)
```
