```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from threading import Timer
from time import monotonic
from hashlib import sha256
from shutil import copyfileobj
import json
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

start = monotonic()
out = Path(mkdtemp(prefix="mc4-ap8-degree-", dir=".")).resolve()
print("Artifacts:", out, flush=True)
hint = 0x334cb8b85c1f03f03f81fe07fc0ffc0ffe023fffffe011fff19ff808fff87bfc00
bounds = {2:4, 3:7, 4:11, 5:14, 6:18}

def build(n,T,B):
    x = {e:i for i,e in enumerate(combinations(range(n),2),1)}
    c = [[-x[a,b],-x[b,h],-x[h,j],-x[a,j]]
         for a,b,h,j in combinations(range(n),4)]
    nv = len(x)
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    def atmost(ls,k):
        nonlocal nv
        if k >= len(ls):
            return
        assert k >= 0
        z = CardEnc.atmost(ls,k,top_id=nv,encoding=EncType.seqcounter)
        c.extend(z.clauses)
        nv = max(nv,z.nv)
    def gate(z,skip,term):
        for u in skip:
            c.append([-u,z])
        c.append([*[-u for u in term],z])
        for u in term:
            c.append([-z,*skip,u])

    # s_ij chooses which of the two open circular arcs from i to j
    # can contain their common red neighbours. Both arcs nonempty of
    # common red neighbours would give precisely a red monotone 4-cycle.
    S,M = {},{}
    for w in range(2,n+1):
        for i in range(n-w+1):
            j = i+w-1
            q = S[i,j] = fresh()
            for h in range(i+1,j):
                c.append([-x[i,h],-x[h,j],q])
            for h in range(i):
                c.append([-x[h,i],-x[h,j],-q])
            for h in range(j+1,n):
                c.append([-x[i,h],-x[j,h],-q])
            if w==2:
                c.append([-q])
            if w>=3:
                m = M[i,j] = fresh()
                old = [] if w==3 else [M[i+1,j],M[i,j-1]]
                gate(m,old,[q])

    # Orient each red ij (i<j) forward if S_ij is false, backward otherwise.
    # In a red triangle i<j<k, S_ij=S_jk=false and S_ik=true are forced.
    # Thus every red triangle is cyclically oriented. The red in-neighbours
    # and out-neighbours of each vertex are two separate blue cliques.
    incoming = [[] for _ in range(n)]
    outgoing = [[] for _ in range(n)]
    for (i,j),e in x.items():
        p,q = fresh(),fresh()
        gate(p,[],[e,-S[i,j]])
        gate(q,[],[e,S[i,j]])
        outgoing[i].append(p); incoming[j].append(p)
        outgoing[j].append(q); incoming[i].append(q)
        c.append([-e,p,q])
    for v in range(n):
        atmost(incoming[v],T-1)
        atmost(outgoing[v],T-1)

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
                gate(f,sk,term)
                d = D[t,i,j] = fresh()
                old = [] if w==t else [D[t,i+1,j] if left else D[t,i,j-1]]
                gate(d,old,[f])
                if w>t:
                    c.append([-(D[t,i,j-1] if left else D[t,i+1,j]),d])
                if w==B.get(t):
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
        if t in B:
            # Remove every possible starting vertex. On the remaining set
            # no t-path of this orientation survives, even as a subsequence.
            # The t-1 structurally impossible starts already use t-1 slots.
            for b in range(B[t]-1,n):
                ls = [F[t,i,b] for i in range(b-t+2)] if left else [
                    F[t,n-1-b,j] for j in range(n-1-b+t-1,n)]
                atmost([-u for u in ls],B[t]-t)
    c.append([-D[T,0,n-1]])

    U = {}
    for r in range(2,T):
        last_left = (T%2==0)==(r%2==1)
        for i in range(n):
            for j in range(n-1,i,-1):
                z = U[r,i,j] = fresh()
                sk = (r,i,j+1) if last_left else (r,i-1,j)
                skip = [U[sk]] if sk in U else []
                prev = (r-1,i-1,j) if last_left else (r-1,i,j+1)
                if r==2 or prev in U:
                    gate(z,skip,[-x[i,j]]+([] if r==2 else [U[prev]]))
                else:
                    for p in skip:
                        c.append([-p,z])
                    c.append([-z,*skip])
                inner = (T-r+1,i,j-1) if last_left else (T-r+1,i+1,j)
                if inner in F:
                    c.append([-z,-F[inner]])
        if r in B:
            # Every B[r]-subset contains an r-path in the initial orientation
            # (reflection exchanges orientations). Its last vertex must be
            # among the possible ends of outside-in prefixes.
            ends = ([U[r,i,i+1] for i in range(n-1)] if last_left else
                    [U[r,j-1,j] for j in range(1,n)])
            atmost([-u for u in ends],B[r]-2)

    # Across a cut, delete all suffix vertices red-complete to the prefix.
    # If >= B[T-1] suffix vertices remain, their opposite-first path can
    # be extended by a blue edge from the prefix. Reflect for odd T.
    if T-1 in B:
        order = list(range(n)) if T%2==0 else list(reversed(range(n)))
        old = {}
        for k in range(1,n-B[T-1]+1):
            cur = {}
            v = order[k-1]
            for u in order[k:]:
                e = x[tuple(sorted((v,u)))]
                if k==1:
                    cur[u] = e
                else:
                    z = cur[u] = fresh()
                    gate(z,[],[old[u],e])
            atmost([-z for z in cur.values()],B[T-1]-1)
            old = cur
    return x,c,nv,M

def cert_mask(n,T,x,pos):
    red = {e for e,u in x.items() if u in pos}
    m = sum(1<<(u-1) for e,u in x.items() if e in red)
    mc = sum(all(e in red for e in ((a,b),(b,h),(h,j),(a,j)))
             for a,b,h,j in combinations(range(n),4))
    ap = tuples = 0
    for z in combinations(range(n),T):
        order = []
        i,j = 0,T-1
        left = T%2==0
        while i<=j:
            if left:
                order.append(z[i]); i+=1
            else:
                order.append(z[j]); j-=1
            left = not left
        tuples += 1
        ap += all(tuple(sorted(e)) not in red for e in zip(order,order[1:]))
    from math import comb
    print("MASK",n,T,hex(m),"MC4",mc,"/",comb(n,4),"AP",ap,"/",tuples,flush=True)
    assert mc==ap==0 and tuples==comb(n,T)
    (out/f"witness-{n}-{T}.txt").write_text(f"{m:#x}\n{mc} {ap} {tuples}\n")

def trial(tag,n,T,x,c,nv,seconds,verify_seconds):
    with Glucose4(bootstrap_with=c,with_proof=True) as s:
        if n==25:
            s.set_phases([x[e] if hint>>i&1 else -x[e]
                          for i,e in enumerate(combinations(range(24),2))])
        timer = Timer(seconds,s.interrupt)
        timer.start()
        try:
            ans = s.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()
            timer.join()
        print(tag,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(monotonic()-start,1),flush=True)
        if ans is None:
            return "unknown"
        if ans:
            cert_mask(n,T,x,{v for v in s.get_model() if v>0})
            return "sat"
        path = out/(tag+".drup")
        s.prfile.seek(0)
        with path.open("wb") as fp:
            copyfileobj(s.prfile,fp)
    with (out/(tag+".cnf")).open("w") as fp:
        fp.write(f"p cnf {nv} {len(c)}\n")
        for q in c:
            fp.write(" ".join(map(str,q))+" 0\n")
    deadline = min(start+286,monotonic()+verify_seconds)
    adds = dels = 0
    digest = sha256()
    with Minisat22(bootstrap_with=c) as chk,path.open("rb") as fp:
        root = False
        for line in fp:
            digest.update(line)
            if line.startswith(b"d "):
                dels += 1
                continue
            q = list(map(int,line.split()))
            assert q and q.pop()==0
            if not root:
                ok,_ = chk.propagate(assumptions=[-u for u in q])
                assert not ok,(tag,"non-RUP",adds,q)
                root = not chk.add_clause(q,no_return=False)
            adds += 1
            if not q:
                print(tag,"CHECKED through empty:",adds,"additions,",dels,
                      "deletions ignored, checked prefix SHA256",digest.hexdigest(),
                      "elapsed",round(monotonic()-start,1),flush=True)
                return "checked"
            if adds%5000==0 and monotonic()>deadline:
                break
    print(tag,"uncertified; checked only",adds,"additions",flush=True)
    return "unchecked"

x,c,nv,M = build(21,7,bounds)
print("Local AP7 lemma:",nv,"variables",len(c),"clauses",flush=True)
local = trial("threshold7",21,7,x,c,nv,38,100)
if local=="checked":
    bounds[7] = 21

x,c,nv,M = build(25,8,bounds)
print("Unrestricted N25:",nv,"variables",len(c),"clauses; bounds",bounds,flush=True)
res = {}
remaining = max(1,start+268-monotonic())
res["full"] = trial("full25",25,8,x,c,nv,min(55,remaining),100)
if res["full"]=="unknown":
    # The first red increasing triple ends by 15. With the checked
    # AP7 lemma it cannot end by 4, since 21 suffix vertices remain.
    for k in (3,4,5,6,7,8,9,10,11):
        if k<5 and 7 in bounds:
            res[str(k)] = "excluded by AP7 suffix"
            continue
        remaining = start+265-monotonic()
        if remaining<3:
            break
        units = [[M[0,k-1]]]+([[-M[0,k-2]]] if k>3 else [])
        res[str(k)] = trial(f"first{k}",25,8,x,c+units,nv,min(16,remaining),30)
        if res[str(k)]=="sat":
            break
(out/"status.json").write_text(json.dumps({"local7":local,"n25":res}))
print("Final statuses:",local,res,"elapsed",round(monotonic()-start,1),flush=True)
```
