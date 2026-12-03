```python
import itertools as it
import random
import time
from collections import Counter

import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

starts = {
    (16,3): (16436,1062,32817,1609,102,14480,1099,12673,57856,4374,49792,51456,46,1113,14976,51968),
    (18,4): (157,47,163853,4111,94,63,2259,24080,6546,15808,91680,16128,253952,229696,245792,245824,246272,10208),
}

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def search(n,k,start,seconds):
    deadline = time.monotonic()+seconds
    rng = random.Random(46000+n)
    bits = 1 << np.arange(n)
    ix = np.arange(n)
    allu = np.arange(1<<n, dtype=np.int32)
    pc = np.fromiter((i.bit_count() for i in range(1<<n)), dtype=np.int8)
    short = allu[(pc >= 2) & (pc <= (n-k+1)//2)]
    valid = (pc >= 1) & (pc <= n-k)

    def transpose(B):
        return tuple(sum(1<<i for i in range(n) if B[i] >> j & 1)
                     for j in range(n))

    def assess(B):
        N = np.empty(1<<n, dtype=np.int32)
        N[0] = 0
        for i,b in enumerate(B):
            h = 1<<i
            N[h:2*h] = N[:h] | b
        gap = pc[N]-pc-k
        bad = np.flatnonzero(valid & (gap<0))
        if len(bad):
            u = int(bad[0])
            return None,(u,int(N[u]))
        tight = allu[valid & (gap==0)]
        C = transpose(B)
        F = [0]*n
        heavy = 0
        for j,c in enumerate(C):
            if c.bit_count()==k+1:
                continue
            hits = tight & c
            sole = set(map(int,np.unique(hits[(hits != 0) & ((hits & (hits-1))==0)])))
            for i in indices(c):
                if B[i].bit_count()>k+1:
                    heavy += 1
                    if 1<<i not in sole:
                        F[i] |= 1<<j
        a = (np.array(B)[:,None] & bits)!=0
        fa = (np.array(F)[:,None] & bits)!=0
        allowed = a & ((a.sum(1)[:,None]>k+1) | (a.sum(0)>k+1))
        _,m = linear_sum_assignment(np.where(allowed,~fa,n+1))
        assert allowed[ix,m].all()
        f = sum(v.bit_count() for v in F)
        hit = int(fa[ix,m].sum())
        return (f-hit,f,hit,heavy-f,tuple(F),tuple(m.tolist())),None

    def supports(H,T):
        # A nonempty rectangle of side sum n-k+1 must contain a retained
        # entry. Enumerate the small clauses, including both orientations.
        cuts = set()
        C = transpose(H)
        for flipped,cols in ((False,C),(True,H)):
            def edge(i,j):
                return j*n+i if flipped else i*n+j
            counts = pc[short[:,None] & np.array(cols,dtype=np.int32)]
            need = (counts!=0).sum(1)-pc[short]-k+1
            assert np.min(need)>=1
            for z in np.flatnonzero(need<=T):
                d = int(need[z])
                u = int(short[z])
                cc = counts[z]
                opts = np.flatnonzero((cc>0) & (cc<=T-d+1)).tolist()
                if len(opts)<d:
                    continue
                groups = [tuple(edge(i,j) for i in indices(cols[j]&u)) for j in opts]
                for gr in it.combinations(groups,d):
                    if sum(map(len,gr))<=T:
                        cuts.add(tuple(sorted(it.chain.from_iterable(gr))))
            for j,c in enumerate(cols):
                d = c.bit_count()-k
                if d<=T:
                    for part in it.combinations(indices(c),d):
                        cuts.add(tuple(sorted(edge(i,j) for i in part)))
        kept = set()
        for c in sorted(cuts,key=lambda x:(len(x),x)):
            if not any(sub in kept for l in range(1,len(c)) for sub in it.combinations(c,l)):
                kept.add(c)
        return sorted(kept,key=lambda c:(len(c),c))

    def attempt(H,base,obj,bound,T,limit):
        cuts = supports(H,T)
        if time.monotonic()>=deadline:
            return "time",None
        pool = IDPool()
        edges = [i*n+j for i in range(n) for j in indices(H[i])]
        x = {e:pool.id() for e in edges}
        m = {e:pool.id() for e in edges}
        sr = [pool.id() for _ in range(n)]
        sc = [pool.id() for _ in range(n)]
        cs = []
        for lines,flags in (([[e for e in edges if e//n==i] for i in range(n)],sr),
                            ([[e for e in edges if e%n==j] for j in range(n)],sc)):
            for line,s in zip(lines,flags):
                xs = [x[e] for e in line]
                for comb in it.combinations(xs,len(xs)-k):
                    cs.append(list(comb))
                for comb in it.combinations(xs,len(xs)-k-1):
                    cs.append([-s,*comb])
                for comb in it.combinations(xs,k+2):
                    cs.append([s,*(-v for v in comb)])
                ms = [m[e] for e in line]
                cs.append(ms)
                cs.extend([ -a,-b ] for a,b in it.combinations(ms,2))
        for e in edges:
            i,j = divmod(e,n)
            cs.extend(([-m[e],x[e]],[-m[e],sr[i],sc[j]]))
        witnesses = {e:[] for e in edges}
        for c in cuts:
            cs.append([x[e] for e in c])
            for e in c:
                witnesses[e].append(c)
        defects = []
        for e in edges:
            i,j = divmod(e,n)
            if (e,) in witnesses[e]:
                continue
            z = pool.id()
            defects.append(z)
            clause = [-x[e],-sr[i],-sc[j],m[e],z]
            cs.extend(([-z,x[e]],[-z,sr[i]],[-z,sc[j]],[-z,-m[e]]))
            # The budget is conservative: omitted witnesses can prevent a
            # proposal, never turn a removable off-diagonal entry into a pass.
            ws = sorted(witnesses[e],key=lambda c:(
                sum((base[t//n]>>(t%n))&1 for t in c if t!=e),len(c),c))
            for c in ws[:32]:
                w = pool.id()
                clause.append(w)
                cs.extend([-w,-x[t]] for t in c if t!=e)
            cs.append(clause)
        if len(defects)>bound:
            cs.extend(CardEnc.atmost(defects,bound=bound,vpool=pool).clauses)
        with Minisat22(bootstrap_with=cs) as sol:
            sol.set_phases([x[e] if base[e//n]>>(e%n)&1 else -x[e] for e in edges]+
                           [m[e] if obj[5][e//n]==e%n else -m[e] for e in edges])
            for sep in range(80):
                if time.monotonic()>=deadline:
                    return "time",None
                sol.conf_budget(limit)
                ans = sol.solve_limited()
                if ans is not True:
                    return ("unsat" if ans is False else "limited"),None
                pos = set(v for v in sol.get_model() if v>0)
                B = tuple(sum(1<<(e%n) for e in edges if e//n==i and x[e] in pos)
                          for i in range(n))
                q,bad = assess(B)
                if q is not None:
                    assert q[0]<=bound
                    return "sat",(B,q)
                u,nb = bad
                cols = list(indices(((1<<n)-1)^nb))
                width = n-k+1-u.bit_count()
                for part in it.islice(it.combinations(cols,width),40):
                    vs = [x[i*n+j] for i in indices(u) for j in part if H[i]>>j&1]
                    assert vs
                    sol.add_clause(vs)
        return "sep_cap",None

    base = start
    best,_ = assess(base)
    poolB = [(base,best)]
    states = Counter()
    improvements = []
    calls = 0
    while time.monotonic()<deadline and best[0]:
        B,q = (base,best) if calls%4!=3 else rng.choice(poolB)
        H = list(B)
        adds = (5,8,12,16,8,14,20)[calls%7]
        for t in range(adds):
            options = []
            for _ in range(10):
                i,j = rng.randrange(n),rng.randrange(n)
                if H[i]>>j&1:
                    continue
                # Prefer short alternating paths and pivots near removable entries.
                common = sum((H[i]&H[r]).bit_count() for r in range(n) if H[r]>>j&1)
                options.append((rng.random()*6+common+bool(q[4][i]),i,j))
            if options:
                _,i,j = max(options)
                H[i] |= 1<<j
        bound = best[0] if calls%4==2 else best[0]-1
        stat,out = attempt(tuple(H),B,q,bound,3+(calls%5==1),6000)
        calls += 1
        states[stat] += 1
        if out is not None:
            X,a = out
            if (a[0],-a[2],-a[3]) < (best[0],-best[2],-best[3]):
                improvements.append((calls,a[:4]))
                base,best = X,a
            if X not in [v[0] for v in poolB]:
                poolB.append((X,a))
                poolB = [v for v in poolB if v[1][0]<=best[0]+1][-16:]
    print("n,k",n,k,"bounded-support SAT outcomes",sorted(states.items()))
    print("improvements (call,(defect,|F|,matched F,essential slack-slack))",improvements)
    print("best",best[:4],"\nB",base,"\nF",best[4],"\nM",best[5],flush=True)
    return best[0]

for (n,k),B in starts.items():
    if search(n,k,B,111)==0:
        break
```
