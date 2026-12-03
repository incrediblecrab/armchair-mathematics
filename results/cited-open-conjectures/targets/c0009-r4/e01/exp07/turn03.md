```python
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def probe(b, d, ranks, seconds):
    t = (2*b-1)*d-1
    h = (b+2)*d-2
    cap = t+d
    # Reflect the last two blocks: W_w=t-1-U_{t-1-w}.
    # Each retained rank k forces A_x D_w red if L_x<=k and W_w<=h-k.
    K = [sorted(ranks), sorted(h-k for k in ranks)]
    pool = IDPool()
    with Glucose4() as sat:
        def clause(*xs):
            if not any(x is True for x in xs):
                sat.add_clause([x for x in xs if x is not False])

        flags = [[[pool.id() for k in ks] for x in range(t)] for ks in K]
        for rows in flags:
            for row in rows:
                for p, q in zip(row, row[1:]):
                    clause(-q, p)

        def boundary(s, x, y):
            # Weakest red boundary consistent with retained flags.
            for j, k in enumerate(K[s]):
                if y <= k:
                    return flags[s][x][j]
            return False

        closing = [[pool.id() for w in range(t)] for x in range(t)]
        for x in range(t):
            for w in range(t):
                for j, k in enumerate(K[0]):
                    clause(flags[0][x][j],flags[1][w][K[1].index(h-k)],closing[x][w])

        # Can the obstruction be seen using only a final tail in an
        # outer red clique, plus size bounds for inner red cliques?
        inner_cliques = pool.id()
        for s in (0,1):
            for j,k in enumerate(K[s]):
                # All outer vertices with boundary value > k, together
                # with k+1 inner vertices, are a red clique.
                ub = cap-k-1
                if ub < t:
                    f = CardEnc.atmost([row[j] for row in flags[s]], bound=ub,
                                       vpool=pool,encoding=EncType.seqcounter)
                    for cl in f.clauses:
                        clause(-inner_cliques,*cl)

        # Only interblock steps before the final clique tail.
        # F,G give upper-bound variables for "a prefix of length >=m has
        # reached i (resp. j) after alternating inwards, last edge ij."
        inner_tails = pool.id()
        n = 4*t
        def edge(i,j):
            I,x = divmod(i,t)
            J,y = divmod(j,t)
            if (I,J)==(0,1): return boundary(0,x,y)
            if (I,J)==(2,3): return boundary(1,t-1-y,t-1-x)
            if (I,J)==(0,3): return closing[x][t-1-y]
            return False

        # Out[s,i,j,m] is the possibility of a prefix ending at i (s=0)
        # or j (s=1) whose previous endpoint was >=j or <=i, respectively.
        # Before any edge, there is always a prefix of one vertex.
        @lru_cache(None)
        def out(s,i,j,m):
            if m==1: return True
            if i<0 or j>=n or m>2+2*min(i,n-1-j)+abs(0): 
                # A prefix with unequal numbers of high and low vertices
                # can have one extra vertex on the side with more room.
                if i<0 or j>=n or m>3+2*min(i,n-1-j): return False
            return pool.id()

        def neg(p):
            return not p if type(p) is bool else -p

        for i in range(n):
            for j in range(n-1,i,-1):
                I,x = divmod(i,t)
                J,y = divmod(j,t)
                if I==J: continue
                r = edge(i,j)
                for s in (0,1):
                    tail = t-1-x if s==0 else y
                    outer = (I==0 if s==0 else J==3)
                    for m in range(2,min(cap+1,3+2*min(i,n-1-j))+1):
                        z = out(s,i,j,m)
                        keep = out(s,i-s,j+1-s,m)
                        clause(neg(keep),z)
                        prev = out(1-s,i-1+s,j+s,m-1)
                        if r is not False:
                            clause(-r,neg(prev),z)
                            if m+tail>cap:
                                clause(False if outer else -inner_tails, -r,neg(prev))
        out.cache_clear()

        tag = (b,d,tuple(K[0]))
        deadline = monotonic()+seconds
        for label, assumptions in [
            ("outer tails",[-inner_cliques,-inner_tails]),
            ("outer tails + inner clique sizes",[inner_cliques,-inner_tails]),
            ("all tails",[inner_cliques,inner_tails])]:
            timeleft = deadline-monotonic()
            if timeleft<=0: break
            timer = Timer(timeleft,sat.interrupt)
            timer.daemon=True
            timer.start()
            try:
                ans=sat.solve_limited(assumptions=assumptions,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                sat.clear_interrupt()
            print(tag,label, {True:"SAT",False:"UNSAT",None:"timeout"}[ans],flush=True)
            if ans is not True: break

start = monotonic()
for b,d in [(5,1),(6,1),(8,1),(10,1),(5,2),(5,3)]:
    h=(b+2)*d-2
    ranks = {d-1,h//2,h-d+1} if d==1 else set(range(h+1))
    if monotonic()-start>200: break
    probe(b,d,ranks,25)
```
