```python
from pathlib import Path
src = r'''
import itertools, math, time
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def setup(n,k):
    # The rim is 0,...,n-1; the hubs are n,n+1.
    N=n+2
    E=sorted({tuple(sorted((i,(i+1)%n))) for i in range(n)} |
             {(i,h) for i in range(n) for h in (n,n+1)})
    m=len(E); ix={e:i for i,e in enumerate(E)}
    def edge(a,b): return ix[tuple(sorted((a,b)))]
    cycles=[]
    for l in range(3,N+1):
        for V in itertools.combinations(range(N),l):
            es=[j for j,(a,b) in enumerate(E) if a in V and b in V]
            if len(es)!=l or any(sum(v in E[j] for j in es)!=2 for v in V): continue
            reached={V[0]}
            for _ in V:
                for j in es:
                    a,b=E[j]
                    if a in reached or b in reached: reached.update((a,b))
            if len(reached)==l: cycles.append(es)
    cuts=[tuple(((s>>a)^(s>>b))&1 for a,b in E) for s in range(1<<(N-1))]
    clauses=[]; nv=0
    def var():
        nonlocal nv
        nv+=1
        return nv
    X=[tuple(var() for _ in range(k)) for _ in E]  # unary p_e-1
    for x in X:
        clauses.extend([[-b,a] for a,b in zip(x,x[1:])])
    blockers=[[] for _ in cuts]
    for cut,B in zip(cuts,blockers):
        for x,d in zip(X,cut):
            B.append(-x[0] if d else x[-1])
    @lru_cache(None)
    def total(terms):
        if len(terms)==1:
            j=abs(terms[0])-1
            return X[j] if terms[0]>0 else tuple(-v for v in X[j][::-1])
        mid=len(terms)//2
        a,b=total(terms[:mid]),total(terms[mid:])
        z=tuple(var() for _ in range(len(a)+len(b)))
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j:
                    clauses.append(([-a[i-1]] if i else [])+
                                   ([-b[j-1]] if j else [])+[z[i+j-1]])
                if i+j<len(z):
                    clauses.append(([a[i]] if i<len(a) else [])+
                                   ([b[j]] if j<len(b) else [])+[-z[i+j]])
        return z
    for es in cycles:
        l=len(es)
        for f in range(1<<l):
            w=f.bit_count()
            if w%2==0: continue
            terms=tuple((-(e+1) if f>>i&1 else e+1) for i,e in enumerate(es))
            z=total(terms)
            # Original cycle slack is sum(signed unary digits) - H.
            H=k-l+(w+3)//2
            if H>0: clauses.append([z[H-1]])
            for cut,B in zip(cuts,blockers):
                cf=sum(cut[e]<<i for i,e in enumerate(es))
                loss=(cf^f).bit_count()-1
                if loss and H+loss>0:
                    assert H+loss<=len(z)
                    B.append(-z[H+loss-1])
    clauses+=blockers
    syms=0
    for pi in itertools.permutations(range(N)):
        ep=[tuple(sorted((pi[a],pi[b]))) for a,b in E]
        if not all(e in ix for e in ep): continue
        syms+=1
        perm=[ix[e] for e in ep]
        pref=None
        for i,j in enumerate(perm):
            if i==j: continue
            for a,b in zip(X[i],X[j]):
                guard=[] if pref is None else [-pref]
                clauses.append(guard+[-a,b])
                nxt=var()
                clauses.append(guard+[-a,nxt])
                clauses.append(guard+[b,nxt])
                pref=nxt
    return N,E,X,clauses,len(cycles),syms

def run(n,k,seconds):
    start=time.monotonic()
    N,E,X,clauses,ncycles,syms=setup(n,k)
    print("start",n,k,"edges",E,"induced cycles",ncycles,"symmetries",syms,
          "clauses",len(clauses),flush=True)
    s=np.arange(1<<N)
    V=np.array([(s>>i)&1 for i in range(N)])
    D=np.array([V[a]^V[b] for a,b in E])
    Eq=np.vstack((np.ones(len(s),dtype=int),V))
    rhs=np.array([2*k+1]+[k]*N)
    U=np.vstack((D,-D))
    seen=0; maxden=1; first=None
    with Solver(name="g4",bootstrap_with=clauses) as sol:
        while time.monotonic()-start<seconds:
            sol.conf_budget(3000)
            ok=sol.solve_limited()
            if ok is None: continue
            if not ok:
                print("EXHAUSTED",n,k,seen,"largest certificate denominator",maxden,
                      "seconds",round(time.monotonic()-start,2),flush=True)
                return
            model=sol.get_model()
            p=tuple(1+sum(model[v-1]>0 for v in x) for x in X)
            P=np.array(p)
            h=np.r_[2*P,2-2*P]
            lp=linprog(np.zeros(len(s)),A_eq=Eq,b_eq=rhs,A_ub=U,b_ub=h,
                       bounds=(0,None),method="highs")
            if not lp.success:
                print("LP REQUIRES EXACT INFEASIBILITY CHECK",n,k,p,lp.message,flush=True)
                return
            masses=[Fraction(float(x)).limit_denominator(1000000) for x in lp.x]
            den=math.lcm(*(x.denominator for x in masses))
            a=np.array([int(x*den) for x in masses],dtype=object)
            assert min(a)>=0 and all(Eq@a==rhs.astype(object)*den)
            assert all(U@a<=h.astype(object)*den)
            maxden=max(maxden,den); seen+=1
            if first is None:
                first=p
                print("first irreducible",n,k,p,"den",den,
                      "masses",[(i,int(x)) for i,x in enumerate(a) if x],flush=True)
            block=[]
            for x,v in zip(X,p):
                if v>1: block.append(-x[v-2])
                if v<=k: block.append(x[v-1])
            sol.add_clause(block)
            if seen%10000==0: print("certified",n,k,seen,flush=True)
    print("PARTIAL",n,k,seen,"largest certificate denominator",maxden,flush=True)
'''
Path("cutprof_search.py").write_text(src)
exec(src)
run(4,4,125)
run(5,4,85)
run(4,11,45)
```
