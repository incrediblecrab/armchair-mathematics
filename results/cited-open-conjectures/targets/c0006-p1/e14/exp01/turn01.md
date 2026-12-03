```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

P = ((0,1,2), (3,4,5), (6,7,8), (9,10))
slots = [p for p in P for _ in range(7*len(p))]
n = len(slots)
T, F = 1, -1

def blue(a, b):
    return (a-b) % 11 in (0,1,2,9,10)

def witness(w):
    # L starts at the smaller endpoint; R starts at the larger.
    m = len(w)
    L = [[0]*m for _ in w]
    R = [[0]*m for _ in w]
    col = [1]*m
    for i in reversed(range(m)):
        row = 1
        for j in range(i+1, m):
            if blue(w[i], w[j]):
                L[i][j], R[i][j] = 1+col[j], 1+row
                row = max(row, L[i][j])
                col[j] = max(col[j], R[i][j])
    longest = max(map(max, L))
    if longest < 23:
        return longest, ()
    i,j = next((i,j) for i in range(m) for j in range(i+1,m) if L[i][j]>=23)
    path = [i,j]
    for t in range(21,0,-1):
        if t % 2:
            i = next(h for h in range(i+1,j) if R[h][j]>=t+1)
            path.append(i)
        else:
            j = next(h for h in range(i+1,j) if L[i][h]>=t+1)
            path.append(j)
    s = sorted(path)
    assert len(set(s)) == 23
    assert path == [s[k//2] if k%2==0 else s[-1-k//2] for k in range(23)]
    assert all(blue(w[a],w[b]) for a,b in zip(path,path[1:]))
    return longest, tuple(w[i] for i in s)

def certify(w):
    assert [w.count(x) for x in range(11)] == [7]*11
    red = sum(not any(blue(w[x],w[y]) for x,y in ((a,b),(b,c),(c,d),(d,a)))
              for a,b,c,d in combinations(range(n),4))
    @lru_cache(None)
    def count(t,i,j,left):
        if j-i+1<t or not blue(w[i],w[j]):
            return 0
        if t==2:
            return 1
        if left:
            return sum(count(t-1,h,j,False) for h in range(i+1,j))
        return sum(count(t-1,i,h,True) for h in range(i+1,j))
    print("CERTIFICATE", "word", w, "red_MC4", red, "blue_AP23",
          sum(count(23,i,j,True) for i,j in combinations(range(n),2)), flush=True)

def setup(cut, traces):
    dom = slots[cut:]+slots[:cut]
    cnf, top = [[T]], 1
    def fresh():
        nonlocal top
        top += 1
        return top
    X = [{a:fresh() for a in d} for d in dom]
    for x in X:
        cnf.append(list(x.values()))
        cnf.extend([-u,-v] for u,v in combinations(x.values(),2))
    for a in range(11):
        z = CardEnc.equals([x[a] for x in X if a in x],bound=7,
                           top_id=top,encoding=EncType.seqcounter)
        top = z.nv
        cnf.extend(z.clauses)

    # Forbid the physical-order type subsequence of each witnessed set of
    # 23 occurrences. This also blocks every order-preserving renaming of them.
    for trace in set(traces):
        state = [T]+[F]*23
        for x in X:
            new = state[:]
            for k,a in enumerate(trace,1):
                if a not in x or state[k-1]==F:
                    continue
                if k==23:
                    cnf.append([-state[k-1],-x[a]])
                else:
                    v = fresh()
                    cnf.append([-state[k-1],-x[a],v])
                    if state[k]!=F:
                        cnf.append([-state[k],v])
                    new[k]=v
            state=new

    B = [[F]*n for _ in dom]
    for i,j in combinations(range(n),2):
        pairs = [(a,b) for a in dom[i] for b in dom[j] if blue(a,b)]
        if len(pairs)==len(dom[i])*len(dom[j]):
            B[i][j]=T
        elif pairs:
            B[i][j]=v=fresh()
            cnf.extend([-X[i][a],-X[j][b],v] for a,b in pairs)

    # Complete the witness search symbolically. For odd t, cur[i][j]
    # means a standard path starting at i within [i,j]; for even t it
    # means a reflected path starting at j. Only forward implications
    # are needed since all standard paths of length 23 are forbidden.
    prev = [[T]*n for _ in dom]
    for t in range(2,24):
        cur = [[F]*n for _ in dom]
        for gap in range(t-1,n):
            for i in range(n-gap):
                j=i+gap
                if t%2:
                    old,h=cur[i][j-1],prev[i+1][j]
                else:
                    old,h=cur[i+1][j],prev[i][j-1]
                b=B[i][j]
                if t==23:
                    if b!=F and h!=F:
                        cnf.append([-b,-h])
                    continue
                if old==T or b==F or h==F:
                    cur[i][j]=old
                elif b==T and h==T:
                    cur[i][j]=T
                elif old==F and (b==T or h==T):
                    cur[i][j]=h if b==T else b
                else:
                    cur[i][j]=v=fresh()
                    if old!=F:
                        cnf.append([-old,v])
                    cnf.append([-b,-h,v])
        prev=cur
    return X,cnf

start=monotonic()
unsat,unknown=[],[]
best=78
base1=[a for p in P for a in p for _ in range(7)]
base2=[a for p in P for _ in range(7) for a in p]
# Interleave packet and boundary/interior cases so a time limit does not
# concentrate the search on one packet.
offsets=[0,10,7,14,1,20,3,18,5,16,8,12,2,19,4,17,6,15,9,13,11]
cuts=[s+d for d in offsets for s,m in ((0,21),(21,21),(42,21),(63,14)) if d<m]
for cut in cuts:
    if monotonic()-start>255:
        break
    traces=[]
    for base in (base1,base2):
        w=base[cut:]+base[:cut]
        length,trace=witness(w)
        if length<best:
            best=length
            print("seed best",best,"cut",cut,flush=True)
        if not trace:
            certify(w)
            raise SystemExit
        traces.append(trace)
    X,cnf=setup(cut,traces)
    with Solver(name='m22',bootstrap_with=cnf) as sol:
        sol.conf_budget(1800)
        result=sol.solve_limited()
        if result is True:
            pos=set(v for v in sol.get_model() if v>0)
            w=[next(a for a,v in x.items() if v in pos) for x in X]
            assert witness(w)[0]<23
            print("SAT cut",cut,flush=True)
            certify(w)
            break
        (unsat if result is False else unknown).append(cut)
    if (len(unsat)+len(unknown))%10==0:
        print("progress",len(unsat),"UNSAT",len(unknown),"unresolved",flush=True)
print("UNSAT cuts",sorted(unsat),"\nbudget-limited cuts",sorted(unknown),
      "\nuntested",sorted(set(cuts)-set(unsat)-set(unknown)) if len(unsat)+len(unknown)<77 else [],
      "\nseed best",best,flush=True)
```
