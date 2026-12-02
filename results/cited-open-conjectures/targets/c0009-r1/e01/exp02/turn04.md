```python
import multiprocessing as mp
import time
from collections import Counter
from functools import lru_cache
from pysat.card import CardEnc
from pysat.solvers import Solver

# Reduce strict settings to weak triangles: in a run of m middle blocks,
# pair rank k of the first with k+m-1 of the last. A nested path cannot
# use both a left-middle and a middle-right edge. Thus every red path of
# this reduced triple lifts. Its middle has h=s-(m-1) vertices, and at
# the conjectured N its order exceeds floor(5c/2) by (m-1)(c-s-1).
# Test the enlarged weak class allowing an end to miss the whole middle.
def solve(c,h,L,R):
    clauses = []
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            clauses.append([x for x in xs if x is not False])
    def atmost(xs,k):
        nonlocal top
        k -= sum(x is True for x in xs)
        xs = [x for x in xs if type(x) is not bool]
        if k < 0: clauses.append([])
        elif k < len(xs):
            enc = CardEnc.atmost(xs,bound=k,top_id=top)
            top = max(top,enc.nv)
            clauses.extend(enc.clauses)

    # F = first blue middle index (h if none);
    # G = one plus last blue middle index (0 if none).
    Q = [[True]+[var() for _ in range(h)]+[False] for _ in range(L+R)]
    for w in Q:
        for x,y in zip(w,w[1:]): add(neg(y),x)
    if L == R:
        # Pick the lexicographically smaller left word under reflection.
        eq = True
        for i in range(L):
            for k in range(h,0,-1):
                x,y = Q[i][k],neg(Q[L+R-1-i][h+1-k])
                add(neg(eq),neg(x),y)
                z = var()
                add(neg(eq),x,y,z)
                add(neg(eq),neg(x),neg(y),z)
                eq = z

    E = {}
    for i in range(L):
        for j in range(L,L+R):
            e = E[i,j] = var()
            for u in range(h+1):
                add(-e,neg(Q[i][u]),Q[j][u+1])
                add(e,Q[i][u+1],neg(Q[j][u+1]))
    for k in range(h+1):
        atmost([Q[i][k] for i in range(L)], c-k)
        atmost([neg(Q[j][k+1]) for j in range(L,L+R)], c-(h-k))
        atmost([neg(Q[i][k+1]) for i in range(L)]+[Q[j][k+1] for j in range(L,L+R)],c)

    def edge(i,j):
        if j<L or i>=L+h or L<=i<j<L+h: return True
        if j<L+h: return Q[i][j-L+1]
        if i>=L: return neg(Q[j-h][i-L+1])
        return E[i,j-h]

    n = L+h+R
    lo = [0]*L+[L]*h+[L+h]*R
    hi = [L-1]*L+[L+h-1]*h+[n-1]*R
    @lru_cache(None)
    def path(i,j,d,k):
        if k>j-i+1: return False
        clique = j-max(i,lo[j])+1 if d else min(j,hi[i])-i+1
        if k<=clique: return True
        e = edge(i,j)
        a = path(i+d,j-1+d,d,k)
        if a is True: return True
        b = path(i+1-d,j-d,1-d,k-1)
        if b is False: return a
        if e is True and b is True: return True
        if a is False and e is True: return b
        if a is False and b is True: return e
        x = var()
        add(neg(a),x)
        add(neg(e),neg(b),x)
        add(-x,a,e)
        add(-x,a,b)
        return x
    for i in range(n):
        add(neg(path(i,n-1,0,c+1)))
        add(neg(path(0,i,1,c+1)))
    with Solver(name='cadical195',bootstrap_with=clauses) as so:
        if not so.solve(): return ('UNSAT',)
        model = set(so.get_model())
        ranks = [sum(x in model for x in w[1:-1]) for w in Q]
    f,g = ranks[:L],[x-1 for x in ranks[L:]]
    red = [[False]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            x = edge(i,j)
            red[i][j] = x if type(x) is bool else (x in model)
    @lru_cache(None)
    def witness(i,j,d):
        if not red[i][j]: return ()
        if d:
            return (j,)+max([(i,)]+[witness(i,k,0) for k in range(i+1,j)],key=len)
        return (i,)+max([(j,)]+[witness(k,j,1) for k in range(i+1,j)],key=len)
    w = max((witness(i,j,d) for j in range(n) for i in range(j) for d in (0,1)),key=len)
    triangles = sum(not(red[i][j] or red[j][k] or red[i][k])
                    for k in range(n) for j in range(k) for i in range(j))
    assert len(w)<=c and triangles==0
    return ('SAT',f,g,len(w),triangles,w)

ctx = mp.get_context('fork')
def worker(conn,args):
    conn.send(solve(*args))
    conn.close()
def run(args,secs):
    a,b = ctx.Pipe(False)
    p = ctx.Process(target=worker,args=(b,args))
    p.start()
    b.close()
    p.join(secs)
    if p.is_alive():
        p.terminate()
        p.join()
        ans = ('TIME',)
    elif p.exitcode:
        raise RuntimeError((args,p.exitcode))
    else: ans = a.recv()
    a.close()
    return ans

print("positive control on 4 vertices:", solve(2,2,1,1), flush=True)
start = time.monotonic()
hard = []
for c in range(2,22):
    counts = Counter()
    N = 5*c//2
    settings = [(c,h,L,N-h-L) for h in range(N-2*c,c+1)
                for L in range(N-h-c,(N-h)//2+1)]
    for args in settings:
        if time.monotonic()-start>273: break
        res = run(args,6)
        counts[res[0]] += 1
        if res[0]=='TIME': hard.append(args)
        if res[0]=='SAT':
            print("COUNTEREXAMPLE (c,h,L,R), f,g,max red,blue triangles,witness:",args,res,flush=True)
            break
    print("c",c,"planned",len(settings),"finished",dict(counts),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if counts['SAT'] or time.monotonic()-start>273: break
print("timeouts (c,h,L,R):",hard,flush=True)
```
