```python
from itertools import combinations, product
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.formula import CNF, IDPool
from pysat.solvers import Glucose4, Minisat22
import hashlib

start = monotonic()
bounds = {2:3, 3:5, 4:8, 5:10, 6:13, 7:15, 8:18}
pos = list(combinations(range(4), 2))
tf = {s for s in range(64) if not any(
    all((s >> pos.index(e)) & 1 for e in combinations(t,2))
    for t in combinations(range(4),3))}
assert len(tf) == 41
library = []

def prime_cubes(allowed):
    result = []
    for r in range(7):
        for js in combinations(range(6),r):
            mask = sum(1<<j for j in js)
            for bs in product((0,1),repeat=r):
                value = sum(b<<j for j,b in zip(js,bs))
                if any((s & mask) == value for s in allowed):
                    continue
                if not any((s & mask) == value for s in tf):
                    continue
                if any((mask & m) == m and (value & m) == v for m,v in result):
                    continue
                result.append((mask,value))
    return result

def build(n,K,both=False,root=False):
    p,f = IDPool(),CNF()
    es = list(combinations(range(n),2))
    E = {e:p.id() for e in es}
    add = f.append
    for i,j,h in combinations(range(n),3):
        add([-E[i,j],-E[i,h],-E[j,h]])
    D,I,M,T = {},{},{},{}
    for span in range(1,n):
        for i in range(n-span):
            j = i+span
            z = D[i,j] = p.id()
            terms = [E[i,j]] + ([D[i+1,j],D[i,j-1]] if span>1 else [])
            for x in terms:
                add([-x,z])
            add([-z,*terms])
            if span+1>=K:
                add([z])
            for k in range(2,min(K,span+1)+1):
                for d in (0,1):
                    a,b = (i,j-1) if d==0 else (i+1,j)
                    c,e = (i+1,j) if d==0 else (i,j-1)
                    z = I[k,d,i,j] = p.id()
                    m = M[k,d,i,j] = p.id()
                    add([-z,m])
                    if k==K and (both or d==0):
                        add([-m])
                    if k<K and bounds.get(k,n+1)<=span+1:
                        add([m])
                    if (k,d,a,b) in I:
                        add([-I[k,d,a,b],z])
                        add([-M[k,d,a,b],m])
                        add([-M[k,d,c,e],m])
                        add([-m,z,M[k,d,c,e]])
                    else:
                        add([-m,z])
                    if k==2:
                        add([E[i,j],z])
                    else:
                        add([E[i,j],-I[k-1,1-d,c,e],z])
                        add([-z,I[k-1,d,i,j]])
                        add([-m,M[k-1,d,i,j]])
                        add([-m,M[k-1,1-d,i,j]])
                    if k==span+1:
                        add([D[i,j],z])
    for i,j in es:
        for c in range(i+1,j+1):
            for k in range(2,K):
                if i<c-1 and (k,1,c,j) in M:
                    add([-D[i,c-1],-M[k,1,c,j],M[k+1,0,i,j]])
                if c<j and (k,0,i,c-1) in M:
                    add([-D[c,j],-M[k,0,i,c-1],M[k+1,1,i,j]])

    for k in range(2,K):
        for d in (0,1):
            for i,j in es:
                same,opp = (i,n-j) if d==0 else (n-1-j,i+1)
                if same<(k-1)//2 or opp<k//2:
                    continue
                z = T[k,d,i,j] = p.id()
                if k==2:
                    add([E[i,j],z])
                else:
                    a,b = (i-1,j) if d==0 else (i,j+1)
                    h = T.get((k-1,1-d,a,b))
                    if h:
                        add([E[i,j],-h,z])
                    add([-z,T[k-1,d,i,j]])
                a,b = (i,j-1) if d==0 else (i+1,j)
                h = I.get((K+1-k,d,a,b))
                if h and (both or d==(k-1)%2):
                    add([-z,-h])
    for (k,d,i,j),z in T.items():
        a,b = (i,j+1) if d==0 else (i-1,j)
        h = T.get((k,d,a,b))
        if h:
            add([-h,z])

    # Four-point projection lemma for arbitrary induced subsets. If
    # i < j < u < v and [j,u] has >= m-2 vertices, there exists an
    # m-subset with first two positions i,j and last two u,v.
    for k,m,cubes in library:
        if k>K or m>n:
            continue
        for i,j,u,v in combinations(range(n),4):
            if u-j+1 < m-2 or j-i>3 or v-u>3:
                continue
            for d,vertices in ((0,(i,j,u,v)),(1,(v,u,j,i))):
                z = M[k,d,i,v]
                if k<K and v-i+1>=bounds.get(k,n+1):
                    continue
                q = [E[tuple(sorted((vertices[a],vertices[b])))] for a,b in pos]
                for mask,value in cubes:
                    add([z,*[(-q[h] if value&(1<<h) else q[h])
                              for h in range(6) if mask&(1<<h)]])
    if root:
        from pysat.card import CardEnc,EncType
        def edge(i,j):
            return E[min(i,j),max(i,j)]
        for i in range(n):
            f.extend(CardEnc.atmost([edge(i,j) for j in range(n) if i!=j],
                                     bound=9,vpool=p,encoding=EncType.seqcounter).clauses)
        for x in range(1,n):
            ws = []
            for h in range(1,n):
                if x!=h:
                    w = p.id()
                    ws.append(w)
                    add([-w,E[0,h]])
                    add([-w,edge(x,h)])
            add([E[0,x],*ws])
        ts = []
        for x,y in combinations(range(1,n),2):
            t = p.id()
            ts.append(t)
            add([-t,-E[0,x]])
            add([-t,-E[0,y]])
            add([-t,E[x,y]])
        add(ts)
    return f,E

def limited(s,secs):
    timer = Timer(max(0.1,secs),s.interrupt)
    timer.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def certify(f,secs,checksecs,tag):
    with Glucose4(bootstrap_with=f.clauses,with_proof=True) as s:
        ans = limited(s,secs)
        if ans is not False:
            print(tag,"certificate solve",ans,flush=True)
            return False
        s.prfile.seek(0)
        digest = hashlib.file_digest(s.prfile,"sha256").hexdigest()
        s.prfile.seek(0)
        deadline = min(start+288,monotonic()+checksecs)
        with Minisat22(bootstrap_with=f.clauses) as chk:
            bad = not chk.propagate()[0]
            cnt = 0
            for line in s.prfile:
                if line.startswith(b"d"):
                    continue
                c = list(map(int,line.split()))
                if not c:
                    continue
                assert c.pop()==0
                if not bad and chk.propagate(assumptions=[-h for h in c])[0]:
                    raise RuntimeError(("not RUP",tag,cnt+1,c))
                cnt += 1
                if not c:
                    print(tag,"verified",cnt,"proof",digest,flush=True)
                    return True
                if not bad:
                    bad = not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>deadline:
                    print(tag,"incomplete RUP",cnt,flush=True)
                    return False
            if bad:
                print(tag,"verified root contradiction",cnt,digest,flush=True)
            return bad

def projections(k,m,budget):
    f,E = build(m,k)
    vs = (0,1,m-2,m-1)
    q = [E[vs[i],vs[j]] for i,j in pos]
    allowed = []
    blocked = []
    deadline = monotonic()+budget
    with Glucose4(bootstrap_with=f.clauses) as s:
        while monotonic()<deadline:
            ans = limited(s,deadline-monotonic())
            if ans is None:
                break
            if not ans:
                if len(allowed)==len(tf):
                    return
                g = CNF(from_clauses=f.clauses+blocked)
                if certify(g,max(2,budget),max(3,2*budget),("projection",k,m)):
                    assert set(allowed)<=tf
                    cubes = prime_cubes(allowed)
                    library.append((k,m,cubes))
                    print("LIB",k,m,"allowed",sorted(allowed),"cubes",len(cubes),
                          "elapsed",round(monotonic()-start,2),flush=True)
                return
            model = set(s.get_model())
            val = sum(1<<j for j,v in enumerate(q) if v in model)
            assert val in tf and val not in allowed
            allowed.append(val)
            block = [-v if v in model else v for v in q]
            blocked.append(block)
            s.add_clause(block)
    print("projection open",k,m,"at least",len(allowed),"feasible signatures",flush=True)

for k in range(3,9):
    for m in sorted(set([max(k,4,bounds[k]-2),bounds[k]-1])):
        if monotonic()-start>135:
            break
        projections(k,m, min(9,1.6**(k-2)))

def recount(E,model):
    blue = {e for e,z in E.items() if z in model}
    def b(i,j):
        return (min(i,j),max(i,j)) in blue
    for i,j in E:
        if not b(i,j) and not any(b(i,v) and b(j,v) for v in range(22)):
            blue.add((i,j))
    print("BLUE",sorted(blue),flush=True)
    t = (0,9,1,8,2,7,3,6,4,5)
    orders = (t,tuple(9-i for i in t))
    hits = [0,0]
    ten = triples = tri = 0
    for s in combinations(range(22),10):
        ten += 1
        for d,o in enumerate(orders):
            hits[d] += not any(b(s[i],s[j]) for i,j in zip(o,o[1:]))
    for i,j,h in combinations(range(22),3):
        triples += 1
        tri += b(i,j) and b(i,h) and b(j,h)
    print("ten-subsets direct reflected triples triangles",ten,*hits,triples,tri,flush=True)
    assert (ten,*hits,triples,tri)==(646646,0,0,1540,0)

f,E = build(22,10,True,True)
print("Joint rooted K22, all 12 orders:",f.nv,len(f.clauses),
      "elapsed",round(monotonic()-start,2),flush=True)
# Start with the only extreme-pair branch that did not return UNSAT in
# turn 6. The projections below do not assume any P9 Ramsey result.
g = CNF(from_clauses=f.clauses+[[-E[0,1]],[-E[20,21]]])
with Glucose4(bootstrap_with=g.clauses,with_proof=True) as s:
    ans = limited(s,max(1,start+268-monotonic()))
    print("red/red extreme pairs",ans,s.accum_stats(),"elapsed",monotonic()-start,flush=True)
    if ans is True:
        recount(E,set(s.get_model()))
    elif ans is False:
        s.prfile.seek(0)
        print("proof sha256",hashlib.file_digest(s.prfile,"sha256").hexdigest(),flush=True)
        s.prfile.seek(0)
        with Minisat22(bootstrap_with=g.clauses) as chk:
            bad = not chk.propagate()[0]
            cnt = 0
            for line in s.prfile:
                if line.startswith(b"d"):
                    continue
                c = list(map(int,line.split()))
                if not c:
                    continue
                assert c.pop()==0
                assert bad or not chk.propagate(assumptions=[-h for h in c])[0]
                cnt += 1
                if not c:
                    print("red/red fully verified",cnt,flush=True)
                    break
                if not bad:
                    bad = not chk.add_clause(c,no_return=False)
                if cnt%2048==0 and monotonic()>start+288:
                    print("red/red verification incomplete",cnt,flush=True)
                    break
            else:
                assert bad
                print("red/red verified root contradiction",cnt,flush=True)
```
