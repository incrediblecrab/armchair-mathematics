```python
from itertools import combinations
from threading import Timer
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Test a necessary subcase of the rooted obstruction: a spanning factor
# of two cycles of lengths q,p. Keep its cycle arcs and all crossing arcs,
# relaxing the other arcs and the class labels. A path DP can then certify
# whether a surviving partial orientation already has a Hamilton cycle.
def run(q):
    p = 15-q
    maxholes = min(2*q, 10)
    maxscore2 = {3:14,4:16,5:16,6:18,7:16}[q]
    pool = IDPool()
    with Glucose4() as sat:
        add = sat.add_clause
        def atmost(ls, n):
            if n < len(ls):
                for cl in CardEnc.atmost(ls, n, vpool=pool, encoding=EncType.seqcounter).clauses:
                    add(cl)
        P,N,H = [[[pool.id() for j in range(p)] for i in range(q)] for _ in range(3)]
        for i in range(q):
            for j in range(p):
                x,y,h = P[i][j],N[i][j],H[i][j]
                for cl in ([x,y,h],[-x,-y],[-x,-h],[-y,-h]):
                    add(cl)
        for M in (H, list(zip(*H))):
            for row in M:
                atmost(list(row),2)
                # If two vertices on the other cycle are consecutive they
                # are adjacent, hence cannot both be nonneighbors of this one.
                for j in range(len(row)):
                    add([-row[j],-row[(j+1)%len(row)]])
        atmost(sum(H,[]),maxholes)
        for M in (P,N):
            # For the side A, |#forward-#backward|=2|sum_A x|.
            # In particular each direction occurs at least this often.
            low = (q*p-maxholes-maxscore2+1)//2
            atmost([-x for row in M for x in row],q*p-low)
            # At least one internal out-arc and in-arc of the factor
            # at each vertex. At most one vertex has either degree >=10.
            for row in M:
                atmost(row,9)
        for i in range(q):
            for j in range(p):
                add([-P[i][(j+1)%p],-N[(i+1)%q][j]])
        for i,k in combinations(range(q),2):
            for j,l in combinations(range(p),2):
                for s,t in ((j,l),(l,j)):
                    add([-P[i][(s+1)%p],-P[k][(t+1)%p],
                         -N[(i+1)%q][t],-N[(k+1)%q][s]])

        # Valid symmetry reduction: either no crossing hole, or rotate
        # both cycles to put a crossing hole at (0,0).
        for row in H:
            for h in row:
                add([-h,H[0][0]])
        # Arc reversal and reversal of both cyclic labelings interchange
        # the two crossing directions while preserving a hole at (0,0).
        # Do not impose a direction choice.
        timer = Timer(28,sat.interrupt)
        timer.start()
        try:
            ans = sat.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
        print("cycle lengths",q,p,"no 2/4-cut Hamilton reconnection:",ans,
              "conflicts",sat.accum_stats()["conflicts"],flush=True)
        if ans is not True:
            return
        model = set(sat.get_model())
        grid = [''.join('>' if P[i][j] in model else '<' if N[i][j] in model else '.'
                        for j in range(p)) for i in range(q)]
        adj = [1<<((i+1)%q) for i in range(q)] + [1<<(q+(j+1)%p) for j in range(p)]
        for i in range(q):
            for j in range(p):
                if grid[i][j]=='>':
                    adj[i] |= 1<<(q+j)
                elif grid[i][j]=='<':
                    adj[q+j] |= 1<<i
        dp = {(1,0):1}
        for size in range(1,15):
            nxt = {}
            for (s,u),n in dp.items():
                m = adj[u]&~s
                while m:
                    v = m&-m
                    m-=v
                    key = (s|v,v.bit_length()-1)
                    nxt[key] = nxt.get(key,0)+n
            dp = nxt
        print("crossing matrix",grid,"Hamilton cycles using only retained arcs:",
              sum(n for (_,u),n in dp.items() if adj[u]&1),flush=True)

for q in range(3,8):
    run(q)
```
