```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial, lcm, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType, ITotalizer

P=[1<<i for i in range(8)]
L=[sum(t) for t in combinations(P,2)]
quad=[15,51,195,60,204]
sub=lambda x,y:x&y==x
H=sorted(quad+[sum(t) for t in combinations(P,3) if not any(sub(sum(t),h) for h in quad)])
F=[0]+P+L+H+[255]
LH={l:[h for h in H if sub(l,h)] for l in L}
interval=[]
for B in F:
    for A in F:
        if A==B or not sub(A,B):continue
        G=[g for g in F if g not in (A,B) and sub(A,g) and sub(g,B)]
        at=[p for p in P if p&(B^A)]
        mat=np.array([[int(bool(p&g)) for p in at] for g in G],dtype=int).reshape(len(G),len(at))
        interval.append((A,B,G,at,mat))
rank=[next(i for i,fs in enumerate(([0],P,L,H,[255])) if any(sub(x,h) for h in fs)) for x in range(256)]
def group(S):
    rows=[[1<<(2*pi[i]+(j^f[i])) for i in range(4) for j in range(2)]
          for pi in permutations(range(4)) if set(pi[2:])=={2,3} and set(map(pi.__getitem__,S))==set(S)
          for f in product((0,1),repeat=4) if sum(f[i] for i in S)%2==0]
    return [{g:sum(row[i] for i in range(8) if g>>i&1) for g in F} for row in rows]
def llpp(z):
    Y={}
    for g in L+H+[255]:
        v=z[g]-sum(y for f,y in Y.items() if sub(f,g))
        if v:Y[g]=v
    def union(ss):
        u=0
        for f in ss:u|=f
        return u
    terms=[1,0,0,0];vol=0
    for k in (1,2,3):
        for t in combinations_with_replacement(Y,k):
            if any(rank[union(ss)]<=len(ss) for j in range(1,k+1) for ss in combinations(t,j)):continue
            m=Counter(t)
            terms[k]+=(-1)**k*prod(prod(Y[f]-i for i in range(n))//factorial(n) for f,n in m.items())
            if k==3:vol+=6*prod(Y[f]**n for f,n in m.items())//prod(factorial(n) for n in m.values())
    return terms,vol

def branch(a,b,T,aut,M,anchor,earlier,seconds):
    start=monotonic()
    fixed={**T}
    if anchor:fixed[anchor]=M
    lo=dict.fromkeys(L+H,0);lo.update(fixed)
    hi={g:(fixed[g] if g in fixed else M-int(g in earlier) if g in H else max(M,b+1)) for g in L+H}
    pairs={}
    # Integral dual certificates on [A,E]: use any subset of the fixed
    # planes with weight one, and one demand of weight 1 or 2 or a pair
    # of demands of weight one. The maximum point load is the denominator.
    for A in [0]+P:
        at=[p for p in P if p!=A]; fs=[h for h in fixed if sub(A,h)]
        bits=np.array(list(product((0,1),repeat=len(fs))),dtype=np.int32)
        inc=np.array([[int(bool(h&p)) for p in at] for h in fs],dtype=np.int32).reshape(len(fs),len(at))
        load=bits@inc; need=bits@np.array([fixed[h] for h in fs],dtype=np.int32)
        cache={0:np.full(len(bits),-20)}
        def peak(mask):
            if mask not in cache:
                cache[mask]=np.max(load[:,[i for i,p in enumerate(at) if p&mask]],axis=1)
            return cache[mask]
        full=peak(255^A)
        if np.any(a*full<need):return "excluded"
        gs=[g for g in L+H if sub(A,g) and g not in fixed]
        for g in gs:
            for w in (1,2):
                hi[g]=min(hi[g],int(np.min(a*np.maximum(full,w+peak(g^A))-need))//w)
        for x,y in combinations(gs,2):
            if hi[x]+hi[y]<=0:continue
            u=(x|y)^A; v=(x&y)^A
            B=int(np.min(a*np.maximum(np.maximum(full,1+peak(u)),2+peak(v))-need))
            if B<hi[x]+hi[y]:pairs[x,y]=min(B,pairs.get((x,y),B))
    for l,hs in LH.items():
        hi[l]=min(hi[l],*(hi[h] for h in hs))
        for x,y in combinations(hs,2):lo[l]=max(lo[l],lo[x]+lo[y]-a)
    if any(lo[g]>hi[g] for g in L+H):return "excluded"
    for g in L+H:
        if lo[g]==hi[g]:fixed[g]=lo[g]
    fixed.update({0:0,255:a,**dict.fromkeys(P,0)})
    pool=IDPool(); s=Solver(name='cadical195');true=pool.id();s.add_clause([true])
    bits={g:[pool.id() for _ in range(lo[g]+1,hi[g]+1)] for g in L+H}
    def cl(*xs):
        q=set(xs)
        if true in q or any(-x in q for x in q):return
        q.discard(-true);s.add_clause(list(q))
    def ge(g,i):
        if g in fixed:return true if fixed[g]>=i else -true
        return true if i<=lo[g] else -true if i>hi[g] else bits[g][i-lo[g]-1]
    for xs in bits.values():
        for x,y in zip(xs,xs[1:]):cl(-y,x)
    for (x,y),u in pairs.items():
        for t in range(lo[x],hi[x]+1):cl(-ge(x,t),-ge(y,u+1-t))
    def sumgt(gs):
        off=sum(lo[g] for g in gs);xs=[x for g in gs for x in bits[g]]
        if len(xs)>1:
            with ITotalizer(lits=xs,ubound=len(xs),top_id=pool.top) as t:
                pool.top=t.top_id;s.append_formula(t.cnf.clauses);out=list(t.rhs)
        else:out=xs
        return lambda u:true if u<off else -true if u-off>=len(out) else out[u-off]
    def cut(C,ub=0):
        xs=[]
        for g,k in C.items():
            if g in fixed:ub-=k*fixed[g];continue
            ub-=k*lo[g]
            if k<0:ub-=k*len(bits[g])
            xs.extend(([x if k>0 else -x for x in bits[g]])*abs(k))
        if ub<0:cl()
        elif ub<len(xs):s.append_formula(CardEnc.atmost(xs,ub,vpool=pool,encoding=EncType.cardnetwrk).clauses)
    for h in H:
        ls=[l for l in L if sub(l,h)]
        families=[[l for l in ls if p&l] for p in P if p&h]+[[x,y] for x,y in combinations(ls,2) if not x&y]
        for fam in families:
            if sum(hi[l] for l in fam)<=lo[h]:continue
            gt=sumgt(fam)
            for v in range(lo[h],hi[h]+1):cl(ge(h,v+1),-gt(v))
    for A in [0]+P:
        gs=[h for h in H if sub(A,h) and hi[h]>0]
        for x,y,z in combinations(gs,3):
            if x&y==x&z==y&z==A and hi[x]+hi[y]+hi[z]>a:cut({x:1,y:1,z:1},a)
    # Exact plane loss, plus a safe upper bound on each line's loss:
    # for final height c=v, max(0,K-C2(v)*B), with B the incident sum.
    reward=Counter()
    for h in H:
        for j in range(3,hi[h]+1):reward[ge(h,j)]+=comb(j-1,2)
    for l,hs in LH.items():
        gt=sumgt(hs);k=len(hs)
        for v in range(lo[l],hi[l]+1):
            cl(ge(l,v+1),-gt(a+(k-1)*v))
            if v<2:continue
            w=comb(v,2);K=(a-1)*w+2*(k-1)*comb(v+1,3)
            end=(K-1)//w
            for t in range(sum(max(v,lo[h]) for h in hs),end+1):
                if gt(t)==true:continue
                y=pool.id();cl(-y,ge(l,v));cl(-y,-ge(l,v+1));cl(-y,-gt(t))
                reward[y]+=min(w,K-w*t)
    req=comb(a-1,3)+1-reward.pop(true,0);reward.pop(-true,None)
    xs=[x for x,k in reward.items() for _ in range(k)]
    if len(xs)<req:s.delete();return "excluded"
    if req>0:s.append_formula(CardEnc.atleast(xs,req,vpool=pool,encoding=EncType.cardnetwrk).clauses)
    # A stabilizer lex leader; only use permutations preserving this branch.
    for perm in aut:
        if anchor and perm[anchor]!=anchor:continue
        if any((lo[g],hi[g])!=(lo[perm[g]],hi[perm[g]]) for g in L+H):continue
        eq=true
        for g in H+L:
            for x,y in zip(reversed(bits[g]),reversed(bits[perm[g]])):
                if x==y:continue
                cl(-eq,-x,y)
                e=pool.id();cl(-eq,-x,-y,e);cl(-eq,x,y,e);eq=e
    while monotonic()-start<seconds:
        s.conf_budget(400);ok=s.solve_limited()
        if ok is None:continue
        if not ok:s.delete();return "excluded"
        model=set(s.get_model());z={**{g:lo[g]+sum(x in model for x in bits[g]) for g in L+H},**fixed}
        nc=0;den=1;empty=None
        for A,B,G,at,mat in interval:
            d=z[B]-z[A]
            if d<0:cut({A:1,B:-1});nc+=1;continue
            if not G:continue
            dem=np.array([z[g]-z[A] for g in G])
            r=linprog(np.zeros(len(at)),A_ub=-mat,b_ub=-dem,A_eq=[np.ones(len(at))],b_eq=[d],bounds=(0,None),method='highs')
            if r.success:
                w=[Fr(float(x)).limit_denominator(10000) for x in r.x]
                assert min(w)>=0 and sum(w)==d and all(sum(x for x,j in zip(w,row) if j)>=v for row,v in zip(mat,dem))
                den=lcm(den,*(x.denominator for x in w))
                if (A,B)==(0,255):empty=w
            else:
                r=linprog(-dem,A_ub=mat.T,b_ub=np.ones(len(at)),bounds=(0,None),method='highs')
                assert r.success
                w=[Fr(float(x)).limit_denominator(10000) for x in r.x];m=lcm(*(x.denominator for x in w))
                u=[int(x*m) for x in w]
                assert min(u)>=0 and all(sum(x*int(row[j]) for x,row in zip(u,mat))<=m for j in range(len(at)))
                assert sum(int(d0)*x for d0,x in zip(dem,u))>m*d
                t=Counter({g:x for g,x in zip(G,u) if x});t[A]+=m-sum(u);t[B]-=m
                for perm in aut:cut({perm[g]:v for g,v in t.items()})
                nc+=1
            if nc>=3:break
        if nc:continue
        Q=comb(a-1,3)-sum(comb(z[h],3) for h in H);V=a**3-sum(z[h]**3 for h in H)
        for l,hs in LH.items():
            c=z[l];B=sum(z[h] for h in hs);k=len(hs)
            Q+=(1-a+B)*comb(c,2)-2*(k-1)*comb(c+1,3)
            V-=3*(a-B)*c*c+2*(k-1)*c**3
        if Q<0 and V>0:
            terms,vol=llpp(z);assert sum(terms)==-Q and vol==V
            print("CERTIFICATE",a,b,V,Q,terms,den,list(map(str,empty)),[(g,z[g]) for g in L+H if z[g]],flush=True)
            s.delete();return "counterexample"
        cl(*[-x if x in model else x for vs in bits.values() for x in vs])
    s.delete();return "open"

clock=monotonic()
for a,b,seconds in [(9,2,3.2),(10,3,2.3),(12,4,1.7),(10,2,1.3),(11,3,1.3),(12,3,1.3),(11,2,1.3),(12,2,1.3)]:
    for S in [(0,1,2),(0,2,3)]:
        T={sum(1<<(2*i+j) for i,j in zip(S,t)):b+1-2*(sum(t)%2) for t in product((0,1),repeat=3)}
        aut=group(S);rest=set(H)-set(T);orbs=[]
        while rest:
            f=min(rest);o=sorted({p[f] for p in aut});orbs.append(o);rest-=set(o)
        jobs=[(b+1,0,set())]
        for M in range(a-3,b+1,-1):
            earlier=set()
            for o in orbs:
                jobs.append((M,o[0],set(earlier)));earlier.update(o)
        out=Counter();opens=[]
        for M,h,earlier in jobs:
            if monotonic()-clock>274:break
            result=branch(a,b,T,aut,M,h,earlier,seconds)
            if result=="counterexample":raise SystemExit
            out[result]+=1
            if result=="open":opens.append((M,h))
        print(S,a,b,"anchor branches",len(jobs),dict(out),"open (max,mask), mask 0 = capped branch",opens,flush=True)
        if monotonic()-clock>274:break
    if monotonic()-clock>274:break
```
