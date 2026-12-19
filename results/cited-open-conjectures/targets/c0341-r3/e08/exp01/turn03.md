```python
import itertools, math, time
from functools import lru_cache
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

def search(n,k,seconds):
    start=time.monotonic()
    N=n+2
    E=sorted({tuple(sorted((i,(i+1)%n))) for i in range(n)} |
             {(i,h) for i in range(n) for h in (n,n+1)})
    ix={e:i for i,e in enumerate(E)}
    cycles=[]
    for l in range(3,N+1):
        for vs in itertools.combinations(range(N),l):
            es=[j for j,(a,b) in enumerate(E) if a in vs and b in vs]
            if len(es)!=l or any(sum(v in E[j] for j in es)!=2 for v in vs): continue
            reach={vs[0]}
            for _ in vs:
                for j in es:
                    if reach.intersection(E[j]): reach.update(E[j])
            if len(reach)==l: cycles.append(es)
    cuts=[tuple(((s>>a)^(s>>b))&1 for a,b in E) for s in range(1<<(N-1))]
    clauses=[]; ids=itertools.count(1)
    X=[tuple(next(ids) for _ in range(k)) for e in E]
    for x in X: clauses.extend([[-b,a] for a,b in zip(x,x[1:])])
    blockers=[[-x[0] if d else x[-1] for x,d in zip(X,c)] for c in cuts]

    @lru_cache(None)
    def unary(terms):
        if len(terms)==1:
            t=terms[0]; x=X[abs(t)-1]
            return x if t>0 else tuple(-v for v in x[::-1])
        mid=len(terms)//2
        a,b=unary(terms[:mid]),unary(terms[mid:])
        z=tuple(next(ids) for _ in range(len(a)+len(b)))
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                if i+j:
                    clauses.append(([-a[i-1]] if i else [])+([-b[j-1]] if j else [])+[z[i+j-1]])
                if i+j<len(z):
                    clauses.append(([a[i]] if i<len(a) else [])+([b[j]] if j<len(b) else [])+[-z[i+j]])
        return z

    for es in cycles:
        l=len(es)
        local=[sum(c[e]<<i for i,e in enumerate(es)) for c in cuts]
        for f in range(1<<l):
            w=f.bit_count()
            if w%2==0: continue
            terms=tuple(-(e+1) if f>>i&1 else e+1 for i,e in enumerate(es))
            z=unary(terms)
            H=k-l+(w+3)//2
            if H>0: clauses.append([z[H-1]])
            for cf,B in zip(local,blockers):
                loss=(cf^f).bit_count()-1
                if loss and H+loss>0: B.append(-z[H+loss-1])
    clauses.extend(blockers)
    for pi in itertools.permutations(range(N)):
        ep=[tuple(sorted((pi[a],pi[b]))) for a,b in E]
        if not all(e in ix for e in ep): continue
        guard=[]
        for i,e in enumerate(ep):
            j=ix[e]
            if i==j: continue
            x,y=X[i],X[j]
            for a,b in zip(x,y): clauses.append(guard+[-a,b])
            nxt=next(ids)
            for r in range(k+1):
                clauses.append(guard+([-x[r-1]] if r else [])+([y[r]] if r<k else [])+[nxt])
            guard=[-nxt]

    masks=np.arange(1<<N)
    V=np.array([(masks>>i)&1 for i in range(N)])
    D=np.array([V[a]^V[b] for a,b in E])
    Eq=np.vstack((np.ones(len(masks),dtype=int),V))
    rhs=np.array([2*k+1]+[k]*N)
    U=np.vstack((D,-D))
    seen=maxden=0
    with Solver(name="g4",bootstrap_with=clauses) as sol:
        while time.monotonic()-start<seconds:
            sol.conf_budget(2000)
            ok=sol.solve_limited()
            if ok is None: continue
            if not ok:
                print("EXHAUSTED",n,k,"classes",seen,"max denominator",maxden,
                      "seconds",round(time.monotonic()-start,2),flush=True)
                return
            model=sol.get_model()
            p=tuple(1+sum(model[v-1]>0 for v in x) for x in X)
            P=np.array(p); h=np.r_[2*P,2-2*P]
            lp=linprog(np.zeros(len(masks)),A_eq=Eq,b_eq=rhs,A_ub=U,b_ub=h,
                       bounds=(0,None),method="highs")
            if not lp.success:
                print("NEEDS EXACT CHECK",n,k,p,lp.message,flush=True)
                return
            q=[Fraction(float(v)).limit_denominator(1000000) for v in lp.x]
            den=math.lcm(*(v.denominator for v in q))
            a=np.array([int(v*den) for v in q],dtype=object)
            assert min(a)>=0 and all(Eq@a==rhs.astype(object)*den) and all(U@a<=h.astype(object)*den)
            if seen==0:
                print("EXAMPLE",n,k,p,"den",den,[(i,int(v)) for i,v in enumerate(a) if v],flush=True)
            seen+=1; maxden=max(maxden,den)
            block=[]
            for x,v in zip(X,p):
                if v>1: block.append(-x[v-2])
                if v<=k: block.append(x[v-1])
            sol.add_clause(block)
    print("PARTIAL",n,k,seen,maxden,flush=True)

deadline=time.monotonic()+278
for n,k,cap in ([(4,k,12) for k in range(5,11)]+
                [(5,5,75),(5,6,40)]+[(5,k,25) for k in range(7,15)]):
    remaining=deadline-time.monotonic()
    if remaining<3: break
    search(n,k,min(cap,remaining))
```
