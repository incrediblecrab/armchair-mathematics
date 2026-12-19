```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

# The remaining saturated 16-seat gaps wrap across the linear cut.
# Circular coordinates: A=0, B=17, exterior E=18,...,39.
# Physical order: t,...,39,0,...,t-1. Reflection takes t to 18-t.
start = monotonic()
deadline = start + 252
E = list(range(18,40))
K = list(range(18))
pairs = list(combinations(K,2))
words = np.zeros((48620,18),np.int8)
for r,inds in enumerate(combinations(K,9)):
    words[r,list(inds)] = 1
words = words[(np.cumsum(2*words-1,axis=1)<=0).all(axis=1)]
assert len(words)==4862

def avoids(red):
    # red[case,i,j] in increasing PHYSICAL order. Maximum number of
    # red edges of each orientation, with a prescribed starting extreme.
    n = red.shape[1]
    row = np.zeros(red.shape[:2],np.int8)
    col = row.copy()
    ok = np.ones(len(red),bool)
    for h in range(1,n):
        ij = red[:,np.arange(n-h),np.arange(h,n)]
        L = (1+col[:,h:])*ij
        R = (1+row[:,:-h])*ij
        ok &= ~((L>=9)|(R>=9)).any(axis=1)
        np.maximum(row[:,:-h],L,out=row[:,:-h])
        np.maximum(col[:,h:],R,out=col[:,h:])
    return ok

red0 = np.zeros((len(words),18,18),bool)
for i,j in pairs:
    red0[:,i,j] = red0[:,j,i] = (words[:,i]!=0)|(words[:,j]!=1)

def experiment(t,stop):
    linear = list(range(t,40))+list(range(t))
    order = list(range(t,18))+list(range(t))
    W = words[avoids(red0[:,order][:,:,order])]
    pool,f = IDPool(),[]
    def v(*k): return pool.id(k)
    def x(i,j): return v("e",min(i,j),max(i,j))
    def card(ls,k,lower=False,guard=()):
        ls = list(ls)
        if (lower and k<=0) or (not lower and k>=len(ls)): return
        if (lower and k>len(ls)) or (not lower and k<0):
            f.append(list(guard))
            return
        op = CardEnc.atleast if lower else CardEnc.atmost
        enc = op(lits=ls,bound=k,vpool=pool,encoding=EncType.seqcounter)
        f.extend(list(guard)+cl for cl in enc.clauses)

    V = [v("V",i) for i in K]
    f.extend([[-V[0]],[V[17]],[x(0,17)]])
    for i in range(1,17):
        f.extend([[-V[i],x(0,i)],[V[i],-x(0,i)],
                  [V[i],x(i,17)],[-V[i],-x(i,17)]])
    for i,j in pairs:
        f.extend([[-x(i,j),-V[i]],[-x(i,j),V[j]]])

    # Exhaustive word-specific implications. Start with ONLY the forced
    # block reds. In turn, set one potential internal edge red, or set
    # one/two edges from an exterior test vertex red. Forbid that choice
    # exactly when it already exhibits a reflective red P10.
    opts = [v("word",k) for k in range(len(W))]
    f.append(opts)
    stats = Counter()
    physical19 = list(range(t,19))+list(range(t))
    for tag,w in zip(opts,W):
        f.extend([[-tag,V[i] if w[i] else -V[i]] for i in K])
        cross = [(i,j) for i,j in pairs if w[i]==0 and w[j]==1]
        cases = [[p] for p in cross]+[[(i,18)] for i in K]+[
            [(i,18),(j,18)] for i,j in pairs]
        reds = np.zeros((len(cases),19,19),bool)
        for i,j in pairs:
            if w[i] or not w[j]: reds[:,i,j]=reds[:,j,i]=True
        for k,edges in enumerate(cases):
            for i,j in edges: reds[k,i,j]=reds[k,j,i]=True
        bad = ~avoids(reds[:,physical19][:,:,physical19])
        for (i,j),forced in zip(cross,bad):
            if forced: f.append([-tag,x(i,j)])
        unit = {i for i in K if bad[len(cross)+i]}
        binary = [(i,j) for k,(i,j) in enumerate(pairs)
                  if bad[len(cross)+18+k] and i not in unit and j not in unit]
        for q in E:
            f.extend([[-tag,x(q,i)] for i in unit])
            f.extend([[-tag,x(q,i),x(q,j)] for i,j in binary])
        stats["internal"] += int(bad[:len(cross)].sum())
        stats["unary"] += len(unit)
        stats["binary"] += len(binary)

    C = {q:v("C",q) for q in E}
    D = {q:v("D",q) for q in E}
    S = {q:v("anchor",q) for q in E}
    for tags in (C,D):
        f.append(list(tags.values()))
        card(tags.values(),1)
    for q in E:
        f.extend([[-C[q],S[q]],[-D[q],S[q]],[-S[q],C[q],D[q]],[-C[q],-D[q]]])
        for i in K: f.append([-S[q],x(q,i)])
    for p,q in combinations(E,2):
        f.extend([[-C[q],-D[p]],[-C[q],-x(p,q)],[-D[p],-x(p,q)],
                  [-C[p],-D[q],x(p,q)]])
    for i,j,k in combinations(E,3):
        for q in (i,j,k):
            f.append([-S[q],-x(i,j),-x(i,k),-x(j,k)])
        for q in (i,k):
            f.append([-S[q],-x(i,j),-x(j,k)])

    # For A the nine V's already fill level 1; for B the nine U's
    # fill level 3. Other neighbors have two ranks of capacity nine.
    for z in (0,17):
        L = {q:v("low",z,q) for q in E}
        H = {q:v("upper",z,q) for q in E}
        card(L.values(),9)
        card(H.values(),9)
        for q in E:
            f.extend([[-x(z,q),L[q],H[q]],[-L[q],x(z,q)],[-H[q],x(z,q)],
                      [-L[q],-H[q]]])
        for i,j in combinations(E,2):
            f.extend([[-x(i,j),-H[i],-x(z,j)],[-x(i,j),-L[j],-x(z,i)]])

    hi = {i:v("high",i) for i in [0,17]+E}
    for i in E: f.append([-hi[i],S[i]])
    card(hi.values(),2,True)
    debt = []
    for i in range(40):
        r = [-x(i,j) for j in range(40) if i!=j]
        card(r,14,True)
        with ITotalizer(lits=r,ubound=22,top_id=pool.top) as tot:
            f.extend(tot.cnf.clauses)
            pool.top = tot.top_id
            f.append([-tot.rhs[22]])
            debt.extend(tot.rhs[14:22])
            if i in (0,17): f.append([-tot.rhs[15]])
            if i in E: f.append([-S[i],-tot.rhs[15]])
            if i in hi: f.append([-hi[i],-tot.rhs[14]])
    card(debt,8)

    for i,j,k in combinations(range(40),3):
        f.extend([[-x(i,j),-x(j,k),v("two",i,k)],
                  [-v("two",i,j),-v("two",j,k),-x(i,k)]])
    for h in range(1,10):
        for i in range(40-h):
            for j in range(i+h,40):
                for o in (0,1):
                    head = [] if h==9 else [v("alt",o,h,i,j)]
                    if h<9 and j-i>h:
                        l,r = (i,j-1) if not o else (i+1,j)
                        f.append([-v("alt",o,h,l,r)]+head)
                    body = [x(linear[i],linear[j])]
                    if h>1:
                        l,r = (i+1,j) if not o else (i,j-1)
                        body.append(-v("alt",1-o,h-1,l,r))
                    f.append(body+head)

    def verify(model):
        yes = {p for p in model if p>0}
        rows = [sum(1<<j for j in range(40) if i!=j and
                    x(linear[i],linear[j]) in yes) for i in range(40)]
        def blue(i,j): return (rows[i]>>j)&1
        @lru_cache(None)
        def paths(i,j,h,o):
            if j-i<h or blue(i,j): return 0
            if h==1: return 1
            if not o: return sum(paths(k,j,h-1,1) for k in range(i+1,j))
            return sum(paths(i,k,h-1,0) for k in range(i+1,j))
        I,R = [sum(paths(i,j,9,o) for i,j in combinations(range(40),2))
               for o in (0,1)]
        cyc = sum(all(blue(q[h-1],q[h]) for h in range(5))
                  for q in combinations(range(40),5))
        print("physical blue rows",rows,"exact (I,R,C)",(I,R,cyc),flush=True)
        assert (I,R,cyc)==(0,0,0)
        raise SystemExit

    pending = set(combinations(E,2))
    if t==9:
        pending = {(c,d) for c,d in pending if (c,d)<=(57-d,57-c)}
    n = len(pending)
    with Solver(name="g4",bootstrap_with=f) as s:
        def solve(assumptions,budget):
            s.conf_budget(budget)
            ans = s.solve_limited(assumptions=assumptions)
            if ans is True: verify(s.get_model())
            return ans
        if solve([],500) is False:
            pending.clear()
        for c in E:
            group = {p for p in pending if p[0]==c}
            if group and monotonic()<stop and solve([C[c]],250) is False:
                pending -= group
        for budget in (100,450,1800,7000):
            for c,d in sorted(pending,key=lambda p:(p[1]-p[0],p)):
                if monotonic()>=stop: break
                if solve([C[c],D[d]],budget) is False:
                    pending.remove((c,d))
            if not pending or monotonic()>=stop: break
    print("cut",t,"words",len(W),"implications",dict(stats),
          "anchor pairs",n,"excluded",n-len(pending),"unresolved",len(pending),
          flush=True)
    if pending:
        print("unresolved circular D by C:",
              {c:sorted(d for q,d in pending if q==c)
               for c in E if any(q==c for q,d in pending)},flush=True)
    return len(pending)

unresolved = []
for t in range(1,10):
    stop = monotonic()+(deadline-monotonic())/(10-t)
    unresolved.append(experiment(t,stop))
print("unresolved wrap branches by cut 1..9:",unresolved)
```
