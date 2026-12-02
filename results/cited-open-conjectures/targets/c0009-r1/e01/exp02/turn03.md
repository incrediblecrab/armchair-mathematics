```python
import itertools
import multiprocessing as mp
import time
from collections import Counter
from pysat.card import CardEnc
from pysat.solvers import Solver

def verify(f, g, s, m):
    words = [f] + [list(range(s)) for _ in range(m)] + [g]
    vs = [(h, k) for h, w in enumerate(words) for k in w]
    n = len(vs)
    red = [[False]*n for _ in vs]
    for i, (h, k) in enumerate(vs):
        for j in range(i+1, n):
            z, l = vs[j]
            if h == z: e = True
            elif h == 0 and z == m+1: e = k + m-1 <= l
            elif z != h+1: e = False
            elif h == 0 or z == m+1: e = k > l
            else: e = k >= l
            red[i][j] = e
    rowbest = [1]*n
    colbest = [1]*n
    for i in reversed(range(n)):
        for j in range(i+1,n):
            if red[i][j]:
                rowbest[i], colbest[j] = max(rowbest[i],1+colbest[j]), max(colbest[j],1+rowbest[i])
    cycles = 0
    for start in range(n):
        ways = [int(j == start) for j in range(n)]
        for _ in range(m+1):
            ways = [sum(ways[i] for i in range(start,j) if not red[i][j]) for j in range(n)]
        cycles += sum(ways[j] for j in range(start+1,n) if not red[start][j])
    return max(rowbest+colbest), cycles

def solve(c,s,m,L,R,budget,conn):
    n = L+s+R
    delta = m-1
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
    Q = [[True]+[var() for k in range(1,s)]+[False] for _ in range(L+R)]
    def ge(i,k):
        return Q[i][min(k,s)]
    for w in Q:
        for x,y in zip(w,w[1:]): add(neg(y),x)
    end = {}
    for i in range(L):
        for j in range(L,L+R):
            e = end[i,j] = var()
            for u in range(s):
                add(-e,neg(ge(i,u)),ge(j,u+delta))
                add(ge(i,u+1),neg(ge(j,u+delta)),e)
    for k in range(1,s):
        atmost([ge(i,k) for i in range(L)], c-k)
        atmost([neg(ge(j,k)) for j in range(L,L+R)], c-(s-k))
    for u in range(s-delta):
        atmost([neg(ge(i,u+1)) for i in range(L)]+[ge(j,u+delta) for j in range(L,L+R)], c)
    def edge(i,j):
        if j<L or i>=L+s or L<=i<j<L+s: return True
        if j<L+s: return ge(i,j-L+1)
        if i>=L: return neg(ge(j-s,i-L))
        return end[i,j-s]
    X = {}
    def get(i,j,d,k):
        if k == 1: return True
        if k > j-i+1: return False
        return X[i,j,d,k]
    for w in range(1,n):
        for i in range(n-w):
            j = i+w
            e = edge(i,j)
            for d in (0,1):
                for k in range(2,min(c+1,w+1)+1):
                    a = get(i+d,j-1+d,d,k)
                    b = get(i+1-d,j-d,1-d,k-1)
                    if k == c+1:
                        add(neg(a))
                        add(neg(e),neg(b))
                        x = False
                    elif a is True or (e is True and b is True): x = True
                    elif e is False or b is False: x = a
                    elif a is False and e is True: x = b
                    elif a is False and b is True: x = e
                    else:
                        x = var()
                        add(neg(a),x)
                        add(neg(e),neg(b),x)
                        add(-x,a,e)
                        add(-x,a,b)
                    X[i,j,d,k] = x
                    add(neg(x),get(i,j,d,k-1))
    with Solver(name='cadical195',bootstrap_with=clauses) as sol:
        sol.conf_budget(budget)
        sat = sol.solve_limited()
        if sat:
            mod = set(sol.get_model())
            ranks = [sum(x in mod for x in w[1:-1]) for w in Q]
            f,g = ranks[:L],ranks[L:]
            mx,cy = verify(f,g,s,m)
            conn.send(("SAT",f,g,mx,cy))
        else:
            conn.send(("UNSAT" if sat is False else "LIMIT",))
    conn.close()

# c=a-1, m=b-2. At the conjectured order the ends total
# floor(3c/2)+m(c-s). If this exceeds 2c, an end already fails.
# Reversing all vertices and complementing ranks interchanges the ends.
ctx = mp.get_context("fork")
def run(args,secs,budget=150000):
    a,b = ctx.Pipe(False)
    proc = ctx.Process(target=solve,args=(*args,budget,b))
    proc.start()
    b.close()
    proc.join(secs)
    if proc.is_alive():
        proc.terminate()
        proc.join()
        result = ("TIME",)
    elif proc.exitcode != 0:
        raise RuntimeError((args,proc.exitcode))
    else:
        result = a.recv()
    a.close()
    return result

t0 = time.monotonic()
hard = []
counts = Counter()
for c in (13,8,9,10,11,12,14,15,16,17):
    groups = []
    # m=1 is the weak triangle seed, including smaller middles.
    # m>=2 has strict interior steps; s=c is impossible (red span c+1).
    for m in range(1,(c+1)//2+1):
        for s in reversed(range(1,c+1-int(m>1))):
            total = 3*c//2 + m*(c-s)
            if total>2*c: break
            groups.append((m,s,total))
    for m,s,total in groups:
        for L in range(total-c,total//2+1):
            args = (c,s,m,L,total-L)
            if time.monotonic()-t0 > 274: break
            res = run(args,4 if c<=13 else 3)
            counts[c,res[0]] += 1
            if res[0] in ('LIMIT','TIME'): hard.append(args)
            if res[0]=='SAT':
                print("CANDIDATE (c,s,m,L,R)",args,"(status,f,g,full red max,blue count)",res,flush=True)
                assert res[-2]<=c and res[-1]==0
                break
        if counts[c,'SAT'] or time.monotonic()-t0 > 274: break
    planned = sum(total//2-(total-c)+1 for _,_,total in groups)
    print("c",c,"planned",planned,"finished",dict((k[1],v) for k,v in counts.items() if k[0]==c),
          "elapsed",round(time.monotonic()-t0,1),flush=True)
    if counts[c,'SAT'] or time.monotonic()-t0 > 274: break
print("unresolved tried settings:",hard,flush=True)
```
