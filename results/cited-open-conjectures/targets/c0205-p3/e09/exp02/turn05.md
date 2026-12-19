```python
import itertools
import math
import random
import time
from functools import lru_cache

import numpy as np
from scipy.optimize import linear_sum_assignment

starts = {
    (16, 3): (16436,1062,32817,1609,102,14480,1099,12673,57856,4374,49792,51456,46,1113,14976,51968),
    (18, 4): (157,47,163853,4111,94,63,2259,24080,6546,16320,91680,16128,237824,246016,245792,245824,246272,9696),
}

def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def transpose(B, n):
    C = [0]*n
    for i,b in enumerate(B):
        for j in indices(b):
            C[j] |= 1 << i
    return tuple(C)

def experiment(n, k, start):
    K = k+1
    full = (1 << n)-1
    bits = 1 << np.arange(n)
    ix = np.arange(n)
    lut = (np.arange(1 << n, dtype=np.int32)[:,None] & bits) != 0
    size = [1]
    for i in range(n):
        size = [a | (b << (1 << i)) for a,b in zip(size+[0],[0]+size)]
    domain = sum(size[2:n-k])
    sizeplanes = [sum(w for s,w in enumerate(size) if s >> t & 1) for t in range(5)]

    @lru_cache(maxsize=1536)
    def missing(c):
        z = 1
        for i in indices(full ^ c):
            z |= z << (1 << i)
        return z

    def assess(B,C):
        sr = sum(1 << i for i,b in enumerate(B) if b.bit_count()>K)
        sc = sum(1 << j for j,c in enumerate(C) if c.bit_count()>K)
        assert all(v.bit_count()>=K for v in B+C)
        Z = [missing(c) for c in C]
        level,carry,planes = Z.copy(),0,[]
        for s in sizeplanes:
            level.extend((s,carry))
            nxt = []
            while len(level)>=3:
                u,v,w = level.pop(),level.pop(),level.pop()
                h = u ^ v
                level.append(h ^ w)
                nxt.append((u & v) | (h & w))
            if len(level)==2:
                u,v = level
                planes.append(u ^ v)
                carry = u & v
            else:
                planes.append(level[0])
                carry = 0
            level = nxt
        eq = domain
        for t in range(4,-1,-1):
            v = planes[t]
            if (n-k) >> t & 1:
                eq &= v
            else:
                if eq & v:
                    return None
                eq &= ~v
        F = [0]*n
        heavy = 0
        for j in indices(sc):
            cand = sr & C[j]
            heavy += cand.bit_count()
            for i in indices(cand):
                if not eq & (Z[j] << (1 << i)):
                    F[i] |= 1 << j
        allowed = lut[[b if sr >> i & 1 else b & sc for i,b in enumerate(B)]]
        fa = lut[F]
        _,m = linear_sum_assignment(np.where(allowed, ~fa, n+1))
        if not allowed[ix,m].all():
            return None
        hit = int(fa[ix,m].sum())
        f = sum(v.bit_count() for v in F)
        return (f-hit, f, hit, heavy-f, tuple(F), tuple(m.tolist()), eq.bit_count())

    def ranking(a):
        return (a[0], -a[2], -a[3])

    def realize(rs,cs,rng):
        cols = list(cs)
        B = [0]*len(rs)
        for i in sorted(range(len(rs)), key=lambda i:(-rs[i],rng.random())):
            for j in sorted(range(len(cs)),key=lambda j:(-cols[j],rng.random()))[:rs[i]]:
                assert cols[j]>0
                cols[j] -= 1
                B[i] |= 1 << j
        assert not any(cols)
        return B

    def initial(p,q,rng):
        # Tight-tight entries form a fixed q-matching. All admissible
        # diagonals use exactly p slack-slack entries, not necessarily in F.
        r,s = n//2+(p+1)//2, n//2+p//2
        x,y = n-r,n-s
        rd,cd = [K+1]*r,[K+1]*s
        cd[-1] += r-s
        h = sum(rd)-K*y+q
        def distribute(total, count):
            z = [total//count+(i<total%count) for i in range(count)]
            rng.shuffle(z)
            return z
        hr,hc = distribute(h,r),distribute(h,s)
        A = realize([K-(i<q) for i in range(x)],[d-a for d,a in zip(cd,hc)],rng)
        L = realize([d-a for d,a in zip(rd,hr)],[K-(j<q) for j in range(y)],rng)
        H = realize(hr,hc,rng)
        B = tuple([(v << y) | ((1 << i) if i<q else 0) for i,v in enumerate(A)] +
                  [l | (v << y) for l,v in zip(L,H)])
        return B,transpose(B,n)

    def verify(B,a):
        defect,f,hit,essential,F,M,_ = a
        C = transpose(B,n)
        out = [sum(1<<v for v in range(n) if u!=v and B[u] >> M[v] & 1)
               for u in range(n)]
        inc = transpose(out,n)
        deg = [(v.bit_count(),w.bit_count()) for v,w in zip(out,inc)]
        assert all(min(d)>=k and d!=(k,k) for d in deg)
        live = [full ^ sum(1<<v for v in S) for t in range(k)
                for S in itertools.combinations(range(n),t)]
        def reach(adj,u,V):
            seen = todo = 1<<u
            while todo:
                b = todo & -todo
                new = adj[b.bit_length()-1] & V & ~seen
                todo = (todo ^ b) | new
                seen |= new
            return seen
        for V in live:
            u = (V & -V).bit_length()-1
            assert reach(out,u,V)==V and reach(inc,u,V)==V
        blockers,rem = {},[]
        for u in range(n):
            for v in indices(out[u]):
                out[u] ^= 1<<v
                uv = (1<<u) | (1<<v)
                for V in live:
                    if V & uv == uv and not (reach(out,u,V) >> v & 1):
                        blockers[u,v] = full ^ V
                        break
                else:
                    rem.append((u,v))
                out[u] |= 1<<v
                assert bool(F[u] >> M[v] & 1) == ((u,v) not in blockers)
        assert len(rem)==defect
        # Unrestricted diagonal: maximize F covered, then minimize joints.
        A,fa = lut[list(B)],lut[list(F)]
        tt = (A.sum(1)[:,None]==K) & (A.sum(0)==K)
        _,mu = linear_sum_assignment(np.where(A,(n+1)*(~fa)+tt,(n+1)**2+1))
        print("B",B,"\nM",M,"\nF",F)
        print("direct intact checks, joints, critical arcs, removable arcs:",
              len(live),0,len(blockers),len(rem))
        print("removable contracted arcs",rem)
        print("joint-free matched F; unrestricted max matched F, joints needed:",
              hit,int(fa[ix,mu].sum()),int(tt[ix,mu].sum()))
        if not defect:
            print("degrees (out,in)",deg,"blocker masks",blockers)
        print(flush=True)

    bestB = start
    best = assess(start,transpose(start,n))
    assert best and best[0]=={16:8,18:11}[n]
    for p in (0,1,2):
        rng = random.Random(705000+10*n+p)
        deadline = time.monotonic()+35
        r,s = n//2+(p+1)//2, n//2+p//2
        archives = {}
        attempts = feasible = matched = epochs = 0
        local = None
        while time.monotonic()<deadline and best[0]:
            q = k-p + epochs%3
            if q in archives and rng.random()<0.76:
                B,C,obj = archives[q]
            else:
                B,C = initial(p,q,rng)
                obj = assess(B,C)
                if obj is None:
                    epochs += 1
                    continue
            temp0 = rng.choice((0.18,0.42,0.8))
            def observe(B,C,obj):
                nonlocal local,bestB,best
                if local is None or ranking(obj)<ranking(local):
                    local = obj
                if ranking(obj)<ranking(best):
                    bestB,best = B,obj
                if q not in archives or ranking(obj)<ranking(archives[q][2]):
                    archives[q] = B,C,obj
            observe(B,C,obj)
            for t in range(1400):
                if t%64==0 and time.monotonic()>=deadline:
                    break
                tr = rng.getrandbits(1)
                P,Q,first = (C,B,n-s) if tr else (B,C,n-r)
                i,j = rng.sample(range(first,n),2)
                one,two = P[i]&~P[j],P[j]&~P[i]
                if not one or not two:
                    continue
                u,v = rng.choice(tuple(indices(one))),rng.choice(tuple(indices(two)))
                b,c = (1<<u)|(1<<v),(1<<i)|(1<<j)
                PP,QQ = list(P),list(Q)
                PP[i] ^= b
                PP[j] ^= b
                QQ[u] ^= c
                QQ[v] ^= c
                X,Y = (tuple(QQ),tuple(PP)) if tr else (tuple(PP),tuple(QQ))
                attempts += 1
                a = assess(X,Y)
                if a is None:
                    continue
                feasible += 1
                matched += a[2]>0
                observe(X,Y,a)
                if not a[0]:
                    break
                diff = a[0]-obj[0] - 0.045*(a[2]-obj[2]) - 0.12*math.log2((1+a[6])/(1+obj[6]))
                temp = temp0*(1-0.8*t/1400)
                if diff<=0 or rng.random()<math.exp(-diff/temp):
                    B,C,obj = X,Y,a
            epochs += 1
        print("n,k,p",n,k,p,"switch attempts, feasible, with matched F:",
              attempts,feasible,matched)
        print("best by tight-tight count q: (defect, |F|, matched F, essential slack-slack)",
              {q:v[2][:4] for q,v in sorted(archives.items())},flush=True)
        if not best[0]:
            break
    print("verified incumbent n,k and objective:",n,k,best[:4])
    verify(bestB,best)
    return best[0]

for (n,k),B in starts.items():
    if experiment(n,k,B)==0:
        break
```
