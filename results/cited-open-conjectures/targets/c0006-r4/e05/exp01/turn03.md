```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from shutil import copyfileobj
from hashlib import file_digest
import json
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-peel-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00

def dump(path, c, nv):
    with path.open("w") as f:
        f.write(f"p cnf {nv} {len(c)}\n")
        for q in c:
            f.write(" ".join(map(str,q))+" 0\n")

def check(c, path, deadline):
    adds = 0
    with Minisat22(bootstrap_with=c) as s, path.open("rb") as f:
        root = False
        for line in f:
            if line.startswith(b"d "):
                continue
            q = list(map(int,line.split()))
            assert q and q.pop() == 0
            if not root:
                ok,_ = s.propagate(assumptions=[-u for u in q])
                assert not ok, ("non-RUP", adds, q)
                root = not s.add_clause(q,no_return=False)
            adds += 1
            if not q:
                return True,adds
            if adds % 2000 == 0 and monotonic() > deadline:
                return False,adds
    return False,adds

def test(tag,c,nv,budget,ph=()):
    with Glucose4(bootstrap_with=c,with_proof=True) as s:
        if ph:
            s.set_phases(ph)
        timer = Timer(budget,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        cf = s.accum_stats()["conflicts"]
        if ans is True:
            print(tag,"SAT",cf,flush=True)
            return "sat",set(v for v in s.get_model() if v>0)
        if ans is None:
            print(tag,"unknown",cf,"conflicts",flush=True)
            return "unknown",None
        path = out/(tag+".drup")
        s.prfile.seek(0)
        with path.open("wb") as f:
            copyfileobj(s.prfile,f)
    dump(out/(tag+".cnf"),c,nv)
    valid,adds = check(c,path,min(start+283,monotonic()+15))
    with path.open("rb") as f:
        h = file_digest(f,"sha256").hexdigest()
    print(tag,"UNSAT checked_to_empty",valid,"additions",adds,"sha256",h,flush=True)
    return ("checked" if valid else "unchecked"),None

def edges(n):
    x = {e:i for i,e in enumerate(combinations(range(n),2),1)}
    c = [[-x[a,b],-x[b,d],-x[d,e],-x[a,e]]
         for a,b,d,e in combinations(range(n),4)]
    return x,c

def alternating(z,left):
    i,j = 0,len(z)-1
    while i <= j:
        if left:
            yield z[i]
            i += 1
        else:
            yield z[j]
            j -= 1
        left = not left

# Local interval lemmas for the 25-vertex search. Only use independently
# checked refutations. Right-first is used at odd lengths.
bounds = {2:4}  # If all six edges of four vertices are red, they contain MC4.
for t,n0,secs in [(3,7,2),(4,11,3),(5,14,4),(6,18,8),(7,21,10)]:
    xx,cc = edges(n0)
    for z in combinations(range(n0),t):
        p = list(alternating(z,t%2==0))
        cc.append([xx[min(i,j),max(i,j)] for i,j in zip(p,p[1:])])
    status,_ = test(f"local-t{t}-n{n0}",cc,len(xx),secs)
    if status == "checked":
        bounds[t] = n0
print("Certified contiguous-interval thresholds:",bounds,flush=True)

n = 25
x,c = edges(n)
nv = len(x)
def fresh():
    global nv
    nv += 1
    return nv

# Q(i,j): a red two-edge increasing path from i to j. If such a
# path exists, no outside vertex can be red-adjacent to both endpoints.
# M(i,j): [i,j] contains a red increasing triple. The forward
# implications suffice because all Q,M may take their actual values.
Q,M = {},{}
for w in range(3,n+1):
    for i in range(n-w+1):
        j = i+w-1
        q = Q[i,j] = fresh()
        m = M[i,j] = fresh()
        c.append([-q,m])
        for k in range(i+1,j):
            c.append([-x[i,k],-x[k,j],q])
        for k in range(i):
            c.append([-q,-x[k,i],-x[k,j]])
        for k in range(j+1,n):
            c.append([-q,-x[i,k],-x[j,k]])
        if w>3:
            c.extend([[-M[i+1,j],m],[-M[i,j-1],m]])

F,D = {},{}
for t in range(2,9):
    left = t%2==0
    for w in range(t,n+1):
        for i in range(n-w+1):
            j = i+w-1
            f = F[t,i,j] = fresh()
            sk = ([] if w==t else [F[t,i,j-1] if left else F[t,i+1,j]])
            tail = ([] if t==2 else [F[t-1,i+1,j] if left else F[t-1,i,j-1]])
            if sk:
                c.append([-sk[0],f])
            c.extend([[x[i,j],*[-v for v in tail],f],[-f,*sk,-x[i,j]]])
            if tail:
                c.append([-f,*sk,tail[0]])
            # D allows the starting extremum to be anywhere in [i,j].
            d = D[t,i,j] = fresh()
            drop = ([] if w==t else [D[t,i+1,j] if left else D[t,i,j-1]])
            c.extend([[-f,d],[-d,f,*drop]])
            if drop:
                c.append([-drop[0],d])
                other = D[t,i,j-1] if left else D[t,i+1,j]
                c.append([-other,d])
            if bounds.get(t)==w:
                c.append([d])
            # Without a red increasing triple the vertices have only
            # two longest-path ranks, each a blue clique.
            if w==2*t-1:
                c.append([d,M[i,j]])
            if t>=3:
                # A red triple on the starting side has a blue edge
                # to the first vertex of ANY opposite-first suffix path:
                # otherwise that vertex closes the triple into red MC4.
                if left:
                    for k in range(i+2,j-(t-1)+1):
                        c.append([-M[i,k],-D[t-1,k+1,j],d])
                else:
                    for k in range(i+t-2,j-2):
                        c.append([-D[t-1,i,k],-M[k+1,j],d])
c.append([-D[8,0,n-1]])
ph = [x[e] if (hint>>i)&1 else -x[e] for i,e in enumerate(combinations(range(24),2))]
dump(out/"base.cnf",c,nv)
# k is the 1-based position of the first end of a red increasing triple.
# It exists by position 15: a triple-free 15-set contains a blue 8-clique.
cases = {k:[M[0,k-1]]+([-M[0,k-2]] if k>3 else []) for k in range(3,16)}
(out/"meta.json").write_text(json.dumps({
    "cuts":cases, "phases":ph, "bounds":bounds,
    "M":[[i,j,v] for (i,j),v in M.items()],
    "D":[[t,i,j,v] for (t,i,j),v in D.items()]}))
print("N25 strengthened CNF",nv,len(c),"elapsed",round(monotonic()-start,1),flush=True)

def certify_model(pos):
    mask = sum(1<<(v-1) for v in x.values() if v in pos)
    red = {e for b,e in enumerate(combinations(range(25),2)) if mask>>b & 1}
    mc = sum(all(e in red for e in ((a,b),(b,c),(c,d),(a,d)))
             for a,b,c,d in combinations(range(25),4))
    ap = sum(all(e not in red for e in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
             for a,b,c,d,e,f,g,h in combinations(range(25),8))
    print("N25 mask",hex(mask),"MC4",mc,"/12650","AP8",ap,"/1081575",flush=True)
    assert mc==ap==0
    (out/"witness.txt").write_text(f"{mask:#x}\n{mc} {ap}\n")

results = {}
for k in (3,15,4,14,5,13,6,12,7,11,8,10,9):
    remaining = start+267-monotonic()
    if remaining<2:
        break
    units = [[v] for v in cases[k]]
    status,pos = test(f"first-red-triple-{k}",c+units,nv,min(9,remaining),ph)
    results[k] = status
    if status=="sat":
        certify_model(pos)
        break
(out/"cuts-results.json").write_text(json.dumps(results))
print("First-triple split:",results,"elapsed",round(monotonic()-start,1),flush=True)
```
