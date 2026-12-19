```python
from itertools import combinations
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
import numpy as np

def experiment():
    n = 27
    start = monotonic()
    f = []
    nv = 0

    def new():
        nonlocal nv
        nv += 1
        return nv

    def add(*xs):
        f.append(list(xs))

    def AND(x, y):
        z = new()
        add(-z, x); add(-z, y); add(-x, -y, z)
        return z

    def OR(xs):
        xs = list(xs)
        if len(xs) == 1:
            return xs[0]
        z = new()
        for x in xs:
            add(-x, z)
        add(-z, *xs)
        return z

    def atmost(xs, k):
        nonlocal nv
        if len(xs) > k:
            enc = CardEnc.atmost(xs, bound=k, top_id=nv, encoding=EncType.seqcounter)
            nv = enc.nv
            f.extend(enc.clauses)

    def thresh(xs):
        if len(xs) <= 1:
            return [None] + xs
        m = len(xs)//2
        a, b = thresh(xs[:m]), thresh(xs[m:])
        z = [None] + [new() for _ in range(min(4,len(xs)))]
        for i in range(len(a)):
            for j in range(len(b)):
                if 1 <= i+j < len(z):
                    add(*([-a[i]] if i else []), *([-b[j]] if j else []), z[i+j])
        for k in range(2,len(z)):
            add(-z[k],z[k-1])
        return z

    edges = list(combinations(range(n),2))
    E = {ij:new() for ij in edges}

    # D[o,i,j] allows slack at the opposite end of the interval from the
    # prescribed starting extreme. Traversing the first edge swaps orientation.
    D = {}
    for k in range(2,8):
        d = {}
        for gap in range(k-1,n):
            for i in range(n-gap):
                j = i+gap
                for o in (0,1):
                    q = [E[i,j]]
                    if k > 2:
                        q.append(-D[(1,i+1,j) if o == 0 else (0,i,j-1)])
                    if k < 7:
                        z = d[o,i,j] = new()
                        if gap >= k:
                            add(-d[(0,i,j-1) if o == 0 else (1,i+1,j)], z)
                        q.append(z)
                    add(*q)
        D = d

    H = {(1,i,j):v for (i,j),v in E.items()}
    for k in (2,3):
        for i in range(n):
            for j in range(i+k,n):
                H[k,i,j] = OR(AND(H[k-1,i,t],E[t,j]) for t in range(i+k-1,j))

    A, Z = {}, {}
    for v in range(n):
        L = {k:[H[k,i,v] for i in range(v-k+1)] for k in (1,2,3)}
        R = {k:[H[k,v,j] for j in range(v+k,n)] for k in (1,2,3)}
        for k in (1,2,3):
            A[k,v], Z[k,v] = OR(L[k]), OR(R[k])
        for r,s in ((1,3),(2,2),(3,1)):
            for i,x in enumerate(L[r]):
                for j,y in enumerate(R[s],v+s):
                    add(-x,-y,-E[i,j])
            if min(len(L[r]),len(R[s])) >= 3 and max(len(L[r]),len(R[s])) >= 4:
                p,q = thresh(L[r]),thresh(R[s])
                if len(p)>4: add(-p[4],-q[3])
                if len(q)>4: add(-p[3],-q[4])

    for T,rev in ((A,False),(Z,True)):
        for k in range(2,6):
            for v in range(n):
                others = range(v+1,n) if rev else range(v)
                ws = [AND(T[k-1,u], E[min(u,v),max(u,v)]) for u in others]
                if k <= 3:
                    for w in ws: add(-w,T[k,v])
                    add(-T[k,v],*ws)
                else:
                    T[k,v] = OR(ws)
                add(-T[k,v],T[k-1,v])
        for k in range(5):
            # Each exact longest-path rank is a red clique, in either direction.
            xs = [AND(T[k,v],-T[k+1,v]) if k else -T[1,v] for v in range(n)]
            atmost(xs,6)
            if 1 <= k <= 4:
                atmost([-T[k,v] for v in range(n)],6*k)

    def recount(model):
        pos = set(x for x in model if x>0)
        B = np.zeros((n,n),dtype=np.int64)
        for ij,x in E.items():
            B[ij] = int(x in pos)
        result = []
        for p in ((0,6,1,5,2,4,3),(6,0,5,1,4,2,3)):
            pairs = [tuple(sorted(t)) for t in zip(p,p[1:])]
            result.append(sum(all(B[S[i],S[j]]==0 for i,j in pairs)
                              for S in combinations(range(n),7)))
        result.append(int((B*np.linalg.matrix_power(B,4)).sum()))
        return result,''.join(str(int(B[ij])) for ij in edges)

    def check(cf, rows):
        cnt = 0
        h = sha256()
        with Solver(name='m22',bootstrap_with=cf) as ck:
            for row in rows:
                h.update((row+'\n').encode())
                if row.startswith('d'): continue
                q = list(map(int,row.split()))
                assert q and q[-1]==0 and 0 not in q[:-1]
                cl = q[:-1]
                if ck.propagate(assumptions=[-x for x in cl])[0]:
                    raise RuntimeError(('failed RUP',cnt+1,cl))
                cnt += 1
                if not cl: return cnt,h.hexdigest()
                ck.add_clause(cl)
        raise RuntimeError('missing empty clause')

    print('base variables',nv,'clauses',len(f),flush=True)
    for c,limit in ((12,25),(11,25),(4,40),(10,22),(5,30),
                    (9,18),(6,18),(8,18),(7,18)):
        remaining = 275-(monotonic()-start)
        if remaining < 15: break
        cf = f.copy()
        for t in range(2,c):
            cf.extend([[-A[2,t],-Z[3,t]],[-Z[2,26-t],-A[3,26-t]]])
        cf.extend([[A[2,c]],[Z[3,c]]])
        # Choose the least third vertex among all six-paths and their reversals.
        # Its fourth vertex d must satisfy d <= 26-c.
        ws = []
        for d in range(c+1,27-c):
            w = nv+len(ws)+1
            ws.append(w)
            cf.extend([[-w,E[c,d]],[-w,Z[2,d]],[-E[c,d],-Z[2,d],w]])
        cf.append(ws)
        t0 = monotonic()
        with Solver(name='g4',bootstrap_with=cf,with_proof=True) as sl:
            timer = Timer(min(limit,remaining-8),sl.interrupt)
            timer.start()
            try:
                ans = sl.solve_limited(expect_interrupt=True)
            finally:
                timer.cancel(); timer.join(); sl.clear_interrupt()
            print('canonical pivot',c,'status',ans,'conflicts',sl.accum_stats()['conflicts'],
                  'seconds',round(monotonic()-t0,2),flush=True)
            if ans is True:
                cnt,bits = recount(sl.get_model())
                print('identity reflected cycle:',cnt,'lex blue bits:',bits,flush=True)
                assert cnt==[0,0,0]
                return
            if ans is None: continue
            rows = sl.get_proof() or []
        if not rows or rows[-1].strip() != '0': rows.append('0')
        ch = sha256()
        for cl in cf:
            ch.update((' '.join(map(str,cl))+' 0\n').encode())
        print('CHECKED',c,'additions and proof sha256',check(cf,rows),
              'clause-stream sha256',ch.hexdigest(),flush=True)
        del rows

experiment()
```
