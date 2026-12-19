```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from hashlib import file_digest
from shutil import copyfileobj, which
import json
from pysat.solvers import Glucose4, Minisat22
from pysat.card import CardEnc, EncType

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-local7-", dir=".")).resolve()
print("Artifacts:", out, "drat-trim:", which("drat-trim"), flush=True)
print("Previous base available:",
      Path("/home/runner/work/_temp/w/mc4-ap8-peel-o_bdnk4d/base.cnf").is_file(), flush=True)

# This lemma is for the SAME 25-vertex search: a red increasing triple
# in the first four vertices would leave 21 vertices for a right-first AP7.
n,T = 21,7
bounds = {2:4, 3:7, 4:11, 5:14, 6:18}
x = {e:i for i,e in enumerate(combinations(range(n),2),1)}
c = [[-x[a,b],-x[b,h],-x[h,j],-x[a,j]]
     for a,b,h,j in combinations(range(n),4)]
nv = len(x)
def fresh():
    global nv
    nv += 1
    return nv
def equiv_or_and(z,skip,term):
    # z iff (OR skip) OR (AND term); skip has at most one literal.
    for p in skip:
        c.append([-p,z])
    c.append([*[-u for u in term],z])
    for u in term:
        c.append([-z,*skip,u])

Q,M = {},{}
for w in range(3,n+1):
    for i in range(n-w+1):
        j = i+w-1
        q = Q[i,j] = fresh()
        m = M[i,j] = fresh()
        c.append([-q,m])
        for h in range(i+1,j):
            c.append([-x[i,h],-x[h,j],q])
        for h in range(i):
            c.append([-q,-x[h,i],-x[h,j]])
        for h in range(j+1,n):
            c.append([-q,-x[i,h],-x[j,h]])
        old = [] if w==3 else [M[i+1,j],M[i,j-1]]
        c.extend([[-p,m] for p in old])
        c.append([-m,q,*old])

F,D = {},{}
for t in range(2,T+1):
    left = t%2==0
    for w in range(t,n+1):
        for i in range(n-w+1):
            j = i+w-1
            f = F[t,i,j] = fresh()
            sk = [] if w==t else [F[t,i,j-1] if left else F[t,i+1,j]]
            term = [-x[i,j]]
            if t>2:
                term.append(F[t-1,i+1,j] if left else F[t-1,i,j-1])
            equiv_or_and(f,sk,term)
            d = D[t,i,j] = fresh()
            old = [] if w==t else [D[t,i+1,j] if left else D[t,i,j-1]]
            equiv_or_and(d,old,[f])
            if w>t:
                c.append([-(D[t,i,j-1] if left else D[t,i+1,j]),d])
            if w==bounds.get(t):
                c.append([d])
            if w==2*t-1:
                c.append([d,M[i,j]])
            if t>=3:
                if left:
                    for h in range(i+2,j-t+2):
                        c.append([-M[i,h],-D[t-1,h+1,j],d])
                else:
                    for h in range(i+t-2,j-2):
                        c.append([-D[t-1,i,h],-M[h+1,j],d])
c.append([-D[T,0,n-1]])

# Outside-in prefix flags. If its last vertex is i (respectively j),
# the previous right (left) vertices must be >=j (<=i). Gluing an
# anchored inner path to the prefix uses only their common last vertex.
U = {}
for r in range(2,T):
    last_left = (T%2==0) == (r%2==1)
    for i in range(n):
        for j in range(n-1,i,-1):
            z = U[r,i,j] = fresh()
            skkey = (r,i,j+1) if last_left else (r,i-1,j)
            skip = [U[skkey]] if skkey in U else []
            prev = (r-1,i-1,j) if last_left else (r-1,i,j+1)
            if r==2 or prev in U:
                term = [-x[i,j]] + ([] if r==2 else [U[prev]])
                equiv_or_and(z,skip,term)
            else:
                c.extend([[-p,z] for p in skip])
                c.append([-z,*skip])
            inner = (T-r+1,i,j-1) if last_left else (T-r+1,i+1,j)
            if inner in F:
                c.append([-z,-F[inner]])

def write_cnf(tag,clauses,top):
    with (out/(tag+".cnf")).open("w") as f:
        f.write(f"p cnf {top} {len(clauses)}\n")
        for q in clauses:
            f.write(" ".join(map(str,q))+" 0\n")

def verify(clauses,path,deadline):
    adds = dels = 0
    root = False
    with Minisat22(bootstrap_with=clauses) as s,path.open("rb") as f:
        for line in f:
            if line.startswith(b"d "):
                dels += 1
                continue
            q = list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_ = s.propagate(assumptions=[-u for u in q])
                assert not ok, ("non-RUP",adds,q)
                root = not s.add_clause(q,no_return=False)
            adds += 1
            if not q:
                return True,adds,dels
            if adds%5000==0 and monotonic()>deadline:
                break
    return False,adds,dels

def run(tag,cl,top,budget):
    write_cnf(tag,cl,top)
    with Glucose4(bootstrap_with=cl,with_proof=True) as s:
        timer = Timer(budget,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        conf = s.accum_stats()["conflicts"]
        if ans is None:
            print(tag,"UNKNOWN",conf,flush=True)
            return "unknown"
        if ans:
            pos = {p for p in s.get_model() if p>0}
            red = {e for e,v in x.items() if v in pos}
            mc = sum(all(e in red for e in ((a,b),(b,h),(h,j),(a,j)))
                     for a,b,h,j in combinations(range(n),4))
            ap = sum(not any(e in red for e in ((a,g),(a,f),(b,f),(b,e),(h,e),(h,d)))
                     for a,b,h,d,e,f,g in combinations(range(n),7))
            mask = sum(1<<(x[e]-1) for e in red)
            print(tag,"SAT local mask",hex(mask),"MC4 / right-first AP7",mc,ap,flush=True)
            assert mc==ap==0
            return "sat"
        path = out/(tag+".drup")
        s.prfile.seek(0)
        with path.open("wb") as f:
            copyfileobj(s.prfile,f)
    checked,adds,dels = verify(cl,path,min(start+280,monotonic()+35))
    with path.open("rb") as f:
        sha = file_digest(f,"sha256").hexdigest()
    print(tag,"UNSAT checked",checked,"additions",adds,"deletions",dels,
          "sha256",sha,"elapsed",round(monotonic()-start,1),flush=True)
    return "checked" if checked else "unchecked"

def cut(k):
    # Scan from the right. First triple appears at the kth vertex p.
    # In positions to its right the exact "has a red predecessor in scan
    # order" bits partition the triple-free region into two blue cliques.
    p = n-k
    cl = c.copy()
    top = nv
    cl.append([M[p,n-1]])
    if k>3:
        cl.append([-M[p+1,n-1]])
    rank = {}
    wit = []
    for i in range(n-1,p,-1):
        top += 1
        v = rank[i] = top
        older = [x[i,j] for j in range(i+1,n)]
        cl.append([-v,*older])
        for e in older:
            cl.append([-e,v])
        for j in range(i+1,n):
            cl.append([-x[i,j],-rank[j]])
            cl.append([v,rank[j],-x[i,j]])
            cl.append([-v,-rank[j],-x[i,j]])
        top += 1
        w = top
        wit.append(w)
        cl.extend([[-w,v],[-w,x[p,i]],[-v,-x[p,i],w]])
    cl.append(wit)
    if len(rank)>T-1:
        for group in (list(rank.values()),[-u for u in rank.values()]):
            card = CardEnc.atmost(group,T-1,top_id=top,encoding=EncType.seqcounter)
            cl.extend(card.clauses)
            top = max(top,card.nv)
    return cl,top

print("Local unrestricted CNF",nv,len(c),flush=True)
status = run("local7-full",c,nv,14)
results = {}
if status=="unknown":
    # k<=13: otherwise 13 triple-free vertices contain a blue 7-clique.
    # k=3 is included for a direct certificate despite the simple peel.
    for k in (3,13,4,12,5,11,6,10,7,9,8):
        remaining = start+260-monotonic()
        if remaining<3:
            break
        cl,top = cut(k)
        results[k] = run(f"local7-right{k}",cl,top,min(15,remaining))
        if results[k]=="sat":
            break
(out/"status.json").write_text(json.dumps({"full":status,"cases":results}))
cert = status=="checked" or (len(results)==11 and all(v=="checked" for v in results.values()))
print("Local threshold 21 independently certified:",cert,"full",status,"cases",results,
      "N25 first-triple positions ruled out by this lemma:",[3,4] if cert else [],
      "elapsed",round(monotonic()-start,1),flush=True)
```
