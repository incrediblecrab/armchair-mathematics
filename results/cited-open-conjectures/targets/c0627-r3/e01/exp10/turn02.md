```python
# A finite induction target: every nonmonochromatic table of mass 5q-9
# contains a witness. Test q=16, where 5q-9 is already greater than 4q.
# A capacity countermodel drives witness generation; only checked integer
# witnesses are added as cuts. UNSAT therefore certifies coverage.
import sys, time, random
import numpy as np
from itertools import combinations, permutations
from pysat.solvers import Solver

E = list(combinations(range(5), 2))
D = np.array([[int(v in e) for v in range(5)] for e in E], dtype=np.int64)
q = 16
N = 5*q-9
rng = np.random.default_rng(6251)
clock = time.monotonic
start = clock()

def run(t, seconds):
    deadline = clock() + seconds
    # If some c_i >= 4q-1, taking jq-1 of it and one other edge works:
    # the nonzero edge difference has correction height h=1,...,4; j=5-h.
    M = 4*q-2
    new = 0
    def row(k):
        nonlocal new
        a = list(range(new+1, new+k+1))
        new += k
        return [None]+a
    C = [row(M) for _ in E]
    P = [row(0)]+[row(N) for _ in range(9)]+[row(N)]
    s = Solver(name='cadical195')
    for a in C + P:
        for i in range(2,len(a)):
            s.add_clause([-a[i],a[i-1]])
    # P[i][v] means partial sum >= v. Only the upper implication is
    # needed: P[i+1] <= actual previous sum + c_i. Force P[10] >= N.
    s.add_clause([P[10][N]])
    for i in range(10):
        for v in range(1,N+1):
            for h in range(min(v-1,len(P[i])-1)+1):
                cl = [-P[i+1][v]]
                if h+1<len(P[i]): cl.append(P[i][h+1])
                if v-h<=M: cl.append(C[i][v-h])
                s.add_clause(cl)
    perms = list(permutations(range(5))) if t in (0,1) else [
        tuple((i+k)%5 for i in range(5)) for k in range(5)]
    maps = [tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E) for p in perms]
    # By symmetry the largest capacity can be taken on 01 or 02.
    # Do not impose this: all subsequent cuts are symmetrized instead.
    seen = set()
    def cut(x):
        x = tuple(map(int,x))
        if x in seen: return
        d = np.array(x) @ D
        b = (-(1-t)*d-t*np.roll(d,1))%q
        assert sum(x)+int(sum(b))==5*q
        for perm in maps:
            y = tuple(x[i] for i in perm)
            if y not in seen:
                seen.add(y)
                s.add_clause([-C[i][v] for i,v in enumerate(y) if v])
    # Cheap complete cuts on support two, including highly concentrated cases.
    for a,bb in E if False else combinations(range(10),2):
        for j in (1,2,3,4):
            for h in range(max(1,j*q-M),min(M,j*q-1)+1):
                x = np.zeros(10,dtype=np.int64)
                x[a],x[bb] = h,j*q-h
                d=x@D
                if int(((-(1-t)*d-t*np.roll(d,1))%q).sum())==(5-j)*q:
                    cut(x)
    calls=0
    while clock()<deadline:
        # A conflict budget keeps an expensive final UNSAT proof from
        # consuming the time reserved for the other t values.
        s.conf_budget(18000)
        ans=s.solve_limited()
        if ans is False:
            print("COVERED",q,t,N,"models",calls,"cuts",len(seen),flush=True)
            s.delete()
            return
        if ans is None: continue
        model=set(s.get_model())
        c=np.array([sum(v in model for v in a[1:]) for a in C])
        assert sum(c)>=N
        calls+=1
        found=False
        for step in (8,4,2,1,1):
            caps=c//step
            if caps.sum()==0: continue
            orders=np.argsort(rng.random((64,10)),axis=1)
            cp=caps[orders]
            pre=cp.cumsum(axis=1)-cp
            xs=[]
            for j in (1,2,3,4):
                need=j*q//step
                if sum(caps)<need: continue
                chosen=np.minimum(cp,np.maximum(0,need-pre))
                x=np.zeros_like(chosen)
                np.put_along_axis(x,orders,chosen*step,axis=1)
                xs.append(x)
            if not xs: continue
            x=np.concatenate(xs)
            d=x@D
            b=(-(1-t)*d-t*np.roll(d,1,axis=1))%q
            ok=x[x.sum(axis=1)+b.sum(axis=1)==5*q]
            if len(ok):
                for w in np.unique(ok,axis=0)[:12]: cut(w)
                found=True
                break
        if not found:
            print("UNRESOLVED table",q,t,c.tolist(),"mass",sum(c),flush=True)
            break
    print("BUDGET/OPEN",q,t,"models",calls,"cuts",len(seen),flush=True)
    s.delete()

for t in (0,2,4,6,8,3,5,7):
    if clock()-start>252: break
    run(t, min(32,255-(clock()-start)))
```
