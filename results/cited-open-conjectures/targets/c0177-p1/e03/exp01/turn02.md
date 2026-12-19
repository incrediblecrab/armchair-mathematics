```python
from itertools import combinations, permutations, product
from collections import Counter, deque
from functools import lru_cache
from math import factorial, prod
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
rng = Random(621123)
rad = (1,1,2,3)
ij = list(combinations(range(6),2))
P = list(permutations(range(6)))
pmaps = [tuple(ij.index(tuple(sorted((p[i],p[j])))) for i,j in ij) for p in P]

def quotients():
    seen = set()
    out = []
    def visit(i, rem, vals):
        if i == 5:
            if rem[5] or vals in seen:
                return
            orbit = {tuple(vals[t] for t in p) for p in pmaps}
            seen.update(orbit)
            q = [[0]*6 for _ in range(6)]
            for (u,v),x in zip(ij,vals):
                q[u][v] = q[v][u] = x
            reached = {0}
            for _ in range(5):
                reached |= {v for u in reached for v in range(6) if q[u][v]}
            if len(reached) != 6:
                return
            options = []
            for L in combinations(range(6),3):
                if 0 not in L:
                    continue
                T = tuple(v for v in range(6) if v not in L)
                h = sum(q[u][v] for u in L for v in T)
                options.append((h,L,T))
            h,L,T = min(options)
            labelled = len(orbit)*120**6//prod(factorial(x) for x in vals)
            out.append((h,vals,L,T,labelled))
            return
        tail = range(i+1,6)
        def row(j,left,w):
            if j == 6:
                if not left:
                    rr = rem[:]
                    for t,z in zip(tail,w):
                        rr[t] -= z
                    visit(i+1,rr,vals+tuple(w))
                return
            for z in range(max(0,left-sum(rem[j+1:])),min(left,rem[j])+1):
                row(j+1,left-z,w+[z])
        row(i+1,rem[i],[])
    visit(0,[5]*6,())
    return sorted(out)

Q = quotients()
print("Connected quotient census by minimum 3+3 cut:",
      sorted(Counter(x[0] for x in Q).items()), "labelled matchings:",
      sum(x[-1] for x in Q), flush=True)

orders = [(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
orderid = {o:i for i,o in enumerate(orders)}
def normalize(w):
    a = w.index(0)
    w = tuple(w[a:]+w[:a])
    return min(w,(0,)+w[:0:-1])

def ds(n,edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    d = np.full((n,n),99,dtype=np.int8)
    for u in range(n):
        d[u,u] = 0
        z = deque([u])
        while z:
            v = z.popleft()
            for w in adj[v]:
                if d[u,w]==99:
                    d[u,w]=d[u,v]+1
                    z.append(w)
    return d

def cnf(d):
    n = len(d)
    f = []
    for u in range(n):
        row = [4*u+c+1 for c in range(4)]
        f.append(row)
        f.extend([-a,-b] for a,b in combinations(row,2))
    for u,v in combinations(range(n),2):
        f.extend([-(4*u+c+1),-(4*v+c+1)] for c,r in enumerate(rad) if d[u,v]<=r)
    return f

def decode(model,n):
    m = set(model)
    return tuple(next(c for c in range(4) if 4*u+c+1 in m) for u in range(n))

def half(counts, cutends):
    # Distinct incidence tokens on each pentagon. Parallel internal edges can
    # exchange token names at both ends without changing the open graph.
    tok = [0]*3
    links, gens, ports = [],[],[]
    for (a,b),m in zip(combinations(range(3),2),counts):
        for j in range(m):
            links.append((5*a+tok[a]+j,5*b+tok[b]+j))
            if j:
                gens.append((a,tok[a]+j-1,b,tok[b]+j-1))
        tok[a]+=m
        tok[b]+=m
    for b in cutends:
        ports.append(5*b+tok[b])
        tok[b]+=1
    assert tok==[5]*3
    swap = {}
    for j in range(4):
        sw = lambda x: j+1 if x==j else j if x==j+1 else x
        swap[j]=[orderid[normalize(tuple(map(sw,o)))] for o in orders]
    seen = set()
    out = []
    cyc = [(5*b+i,5*b+(i+1)%5) for b in range(3) for i in range(5)]
    for w in product(range(12),repeat=3):
        if w in seen:
            continue
        seen.add(w)
        stack=[w]
        while stack:
            t=stack.pop()
            for a,j,b,k in gens:
                v=list(t)
                v[a]=swap[j][v[a]]
                v[b]=swap[k][v[b]]
                v=tuple(v)
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        loc=[5*b+orders[w[b]].index(i) for b in range(3) for i in range(5)]
        es=cyc+[(loc[a],loc[b]) for a,b in links]
        p=np.array([loc[a] for a in ports],dtype=int)
        d=ds(15,es)
        out.append((es,p,d,Solver(name='m22',bootstrap_with=cnf(d))))
    return out

def checked_proof(edges):
    import base64,zlib
    f=cnf(ds(30,edges))
    with Solver(name='g3',bootstrap_with=f,with_proof=True) as s:
        assert not s.solve()
        pf=s.get_proof()
    added=[]
    with Solver(name='m22',bootstrap_with=f) as s:
        for line in list(pf)+['0']:
            if line.startswith('d'):
                continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=s.propagate(assumptions=[-x for x in c])
            assert not ok
            added.append(line)
            if not c:
                break
            s.add_clause(c)
    assert added[-1].strip()=='0'
    print("OBSTRUCTION edges",edges,"CNF clauses",len(f),"checked RUP",
          base64.b85encode(zlib.compress(('\n'.join(added)+'\n').encode())).decode(),flush=True)
    raise SystemExit

def run(item,limit):
    h,vs,L,T,num=item
    q=dict(zip(ij,vs))
    mult=lambda a,b:q[tuple(sorted((a,b)))]
    cross=[(a,b) for a in range(3) for b in range(3)
           for _ in range(mult(L[a],T[b]))]
    sides=[half([mult(g[a],g[b]) for a,b in combinations(range(3),2)],
                [e[j] for e in cross]) for j,g in enumerate((L,T))]
    ns=[len(s) for s in sides]
    ids=[list(range(1,ns[0]+1)),list(range(ns[0]+1,sum(ns)+1))]
    nv=sum(ns)
    master=Solver(name='m22')
    for row in ids:
        enc=CardEnc.equals(row,1,top_id=nv,encoding=EncType.seqcounter)
        nv=max(nv,enc.nv)
        for cl in enc.clauses:
            master.add_clause(cl)
    def rectangle(ls,rs):
        nonlocal nv
        if not ls or not rs:
            return
        nv+=1
        for i in ls:
            master.add_clause([-ids[0][i],nv])
        for j in rs:
            master.add_clause([-ids[1][j],-nv])
    def clearance(t,p,d):
        return np.array([[min((int(d[x,y]) for y in range(len(t)) if t[y]==c),
                               default=99) for c in range(4)] for x in p])
    def exact_fixed(t):
        # All full matching layouts where this particular positional colouring
        # works: failures internal to a half, across one join, or across two.
        valid=[]
        for j,side in enumerate(sides):
            z=t[15*j:15*j+15]
            bad=[(a,b,rad[z[a]]) for a,b in combinations(range(15),2) if z[a]==z[b]]
            rec=[]
            for i,(_,p,d,_) in enumerate(side):
                if all(d[a,b]>r for a,b,r in bad):
                    clear=clearance(z,p,d)
                    high={a for a in range(h) if z[p[a]]==3}
                    adj={(a,b) for a,b in combinations(range(h),2) if d[p[a],p[b]]==1}
                    rec.append((i,clear,set(combinations(sorted(high),2)),adj))
            valid.append(rec)
        by={}
        for i,da,xa,aa in valid[0]:
            key=tuple(j for j,db,xb,ab in valid[1]
                      if np.all(da+db>=rad) and not xa&ab and not xb&aa)
            if key:
                by.setdefault(key,[]).append(i)
        for key,li in by.items():
            rectangle(li,key)
    count=0
    profiles=0
    try:
        while master.solve():
            if monotonic()>limit:
                print("CUTOFF",vs,"cut",h,"side layout counts",ns,
                      "matching models checked",count,"profile rectangles",profiles,flush=True)
                return False
            model=set(master.get_model())
            pos=[next(i for i,v in enumerate(row) if v in model) for row in ids]
            A,B=[sides[j][pos[j]] for j in range(2)]
            edges=A[0]+[(15+a,15+b) for a,b in B[0]]+[
                (int(a),15+int(b)) for a,b in zip(A[1],B[1])]
            d=ds(30,edges)
            assert np.max(d)<30 and np.all(np.sum(d==1,axis=1)==3)
            with Solver(name='m22',bootstrap_with=cnf(d)) as s:
                a,b=A[1],B[1]+15
                low=[-int(4*u+c+1) for u in tuple(a)+tuple(b) for c in (2,3)]
                uniform=[int(4*u+1) for u in a]+[int(4*u+2) for u in b]
                away=[-(4*u+4) for u in range(15) if np.min(d[u,a])<=1]
                for ass in (uniform+away,uniform,low+away,low,[]):
                    if s.solve(assumptions=ass):
                        t=decode(s.get_model(),30)
                        break
                else:
                    checked_proof(edges)
            assert all(t[u]!=t[v] or d[u,v]>rad[t[u]] for u,v in combinations(range(30),2))
            count+=1
            exact_fixed(t)
            # Original blocker plus images under rotations, reflections, and
            # block permutations. These are valid even outside the quotient stabilizer.
            bp=list(range(6))
            rng.shuffle(bp)
            ss=[rng.choice((-1,1)) for _ in bp]
            tt=[rng.randrange(5) for _ in bp]
            exact_fixed(tuple(t[5*bp[i//5]+(ss[i//5]*(i%5)+tt[i//5])%5] for i in range(30)))
            # Generalize the witness: each half may recolour independently.
            ca=clearance(t[:15],A[1],A[2])
            cb=clearance(t[15:],B[1],B[2])
            needs=[np.zeros((h,4),dtype=int) for _ in range(2)]
            for e in range(h):
                for c,r in enumerate(rad):
                    lo=max(0,r-int(cb[e,c]))
                    hi=min(r,int(ca[e,c]))
                    assert lo<=hi
                    mid=2 if c==3 else 1
                    v=max(lo,min(hi,mid))
                    needs[0][e,c]=v
                    needs[1][e,c]=r-v
            for j,cc in enumerate((ca,cb)):
                needs[j][:,3]=np.maximum(needs[j][:,3],cc[:,3]>0)
            supported=[]
            for j,side in enumerate(sides):
                opp=(cb,ca)[j]
                avoid=list(combinations(np.where(opp[:,3]==0)[0],2))
                req=needs[j]
                accepted=[]
                for i,(_,p,dt,sol) in enumerate(side):
                    if any(dt[p[e],p[f]]==1 for e,f in avoid):
                        continue
                    bad=np.any(dt[p,:,None]<req[:,None,:],axis=0)
                    ass=(-(1+np.flatnonzero(bad))).tolist()
                    if sol.solve(assumptions=ass):
                        accepted.append(i)
                assert pos[j] in accepted
                supported.append(accepted)
            rectangle(*supported)
            profiles+=1
        print("MATCHING UNSAT cut",h,"quotient",vs,"labelled",num,
              "half layouts",ns,"full matchings tested",count,"profile rectangles",profiles,
              flush=True)
        return True
    finally:
        master.delete()
        for side in sides:
            for _,_,_,s in side:
                s.delete()

covered=Counter()
for item in Q:
    if item[0]>5 or monotonic()-start>257:
        break
    if not run(item,start+265):
        break
    covered[item[0]]+=1
print("New quotient types exhausted by cut size",sorted(covered.items()),flush=True)
```
