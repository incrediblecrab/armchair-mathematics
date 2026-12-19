```python
from pathlib import Path
from tempfile import mkdtemp
import runpy

work = Path(mkdtemp(prefix="sat20-k55-", dir=".")).resolve()
script = work / "search.py"
script.write_text(r'''
from itertools import combinations
from functools import lru_cache
from math import comb
from pathlib import Path
from time import monotonic
import gzip, hashlib, threading
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def search(n, directory, seconds=225):
    start=monotonic()
    V=tuple(range(n)); U=set(V); pairs=list(combinations(V,2))
    F=((3,7),(5,5),(1,1,7),(1,3,5),(3,3,3),(1,1,1,5),
       (1,1,3,3),(1,1,1,1,3),(1,1,1,1,1,1))
    # This branch assumes no hole uses (3,7). At n=20 the preceding run
    # excluded the complementary branch. F-freeness still uses the full F.
    modes=set()
    for f in F[1:]:
        for i in range(len(f)):
            for j in range(len(f)):
                if i==j: continue
                r=tuple(f[h] for h in range(len(f)) if h not in (i,j))
                degrees=[sum(f)-s for s in r]
                degrees += [sum(f)-f[i]]*(f[i]-1)+[sum(f)-f[j]]*(f[j]-1)
                if max(degrees,default=0)<=7:
                    modes.add((f[i],f[j],r))
    modes=sorted(modes)
    assert all(sum(r)>2 or (not r) or r==(1,1) for a,b,r in modes)
    assert all(sum((a,b)+r)==8 for a,b,r in modes if sum(r)==2)
    A=set(range(5)); B=set(range(5,10)); R=set(range(10,n))
    pos={(a,b) for a in A for b in B}-{(4,9)}
    P=IDPool(); T=P.id(); cs=[[T]]
    def add(c):
        q=set(c)
        if T in q or any(-i in q for i in q): return
        cs.append(sorted(q-{-T},key=lambda i:(abs(i),i)))
    def edge(i,j):
        if i>j: i,j=j,i
        assert i!=j
        if (i,j) in pos: return T
        if (i,j)==(4,9): return -T
        return P.id(('e',i,j))
    # All gates below are existential certificates (only their positive
    # direction is needed). Underlying edge variables retain both polarities.
    @lru_cache(None)
    def conjunction(q):
        if -T in q: return -T
        q=tuple(x for x in q if x!=T)
        if not q: return T
        if len(q)==1: return q[0]
        h=P.id()
        for x in q: add([-h,x])
        return h
    def both(*ls): return conjunction(tuple(sorted(set(ls))))
    def gated_atleast(ls,k,h):
        k-=ls.count(T)
        ls=[l for l in ls if abs(l)!=T]
        if k<=0: return
        if len(ls)<k: add([-h]); return
        if k==1: add([-h]+ls); return
        if k==len(ls):
            for l in ls: add([-h,l])
            return
        for c in CardEnc.atleast(ls,k,vpool=P,encoding=EncType.seqcounter).clauses:
            add([-h]+c)
    @lru_cache(None)
    def atleast(q,k):
        if q.count(T)>=k: return T
        if len(q)-q.count(-T)<k: return -T
        h=P.id(); gated_atleast(list(q),k,h); return h
    def threshold(ls,k): return atleast(tuple(sorted(ls)),k)
    for i in V:
        gated_atleast([-edge(i,j) for j in V if i!=j],n-1-7,T)

    # Lex-maximal upper triangle under the three sets of freely permutable
    # vertices. Each comparison is against an adjacent transposition.
    for cell in (range(4),range(5,9),range(10,n)):
        for i,j in zip(cell,cell[1:]):
            equal=[]
            for z in V:
                if z in (i,j): continue
                a,b=edge(i,z),edge(j,z)
                if a==b: continue
                add([-p for p in equal]+[a,-b])
                p=P.id()
                add([-a,-b,p]); add([a,b,p]); equal.append(p)

    @lru_cache(None)
    def twins(i,j):
        h=P.id(); add([-h,edge(i,j)])
        for z in U-{i,j}:
            a,b=edge(i,z),edge(j,z)
            add([-h,-a,b]); add([-h,a,-b])
        gated_atleast([edge(i,z) for z in U-{i}],7,h)
        return h

    # For a regular planted vertex x and external y, a (5,5) witness
    # requires y to see at least two vertices of x's planted shore:
    # among the four supporters adjacent to x, at least two belong to
    # the opposite planted shore, one of them already seeing all five
    # of x's shore. That vertex can see at most two new supporters.
    # A nonrectangle with just two common neighbors needs two singleton
    # parts universal on eight vertices: an adjacent degree-seven twin pair.
    for S,regular in ((A,A-{4}),(B,B-{9})):
        for x in sorted(regular):
            for y in sorted(R):
                Z=sorted(U-{x,y})
                common={z:both(edge(x,z),edge(y,z)) for z in Z}
                opts=[edge(x,y),threshold([edge(y,z) for z in S-{x}],2),
                      threshold(list(common.values()),3)]
                for u,v in combinations([z for z in Z if common[z]!=-T],2):
                    opts.append(both(common[u],common[v],twins(u,v)))
                add(opts)

    def full_hole(x,y):
        Z=sorted(U-{x,y}); L={}; used={}; bits={}
        for z in Z:
            used[z]=P.id(); bits[z]=[P.id() for _ in range(3)]
            for s in range(6):
                req=([edge(x,z)] if s!=0 else [])+([edge(y,z)] if s!=1 else [])
                if -T in req: continue
                l=P.id(); L[z,s]=l
                for a in req+[used[z]]: add([-l,a])
                for i,b in enumerate(bits[z]): add([-l,b if (s>>i)&1 else -b])
        for u,v in combinations(Z,2):
            stem=[-used[u],-used[v],edge(u,v)]
            for a,b in zip(bits[u],bits[v]):
                add(stem+[a,-b]); add(stem+[-a,b])
        options=[]
        for a,b,r in modes:
            tests=[]
            for s,k in enumerate((a-1,b-1)+r):
                if k: tests.append(threshold([l for (z,j),l in L.items() if j==s],k))
            options.append(both(*tests))
        add([edge(x,y)]+options)

    def findcopy(adj,hole=None):
        def go(f,parts):
            taken=set().union(*parts); choices=[]
            for i,s in enumerate(f):
                need=s-len(parts[i])
                if not need: continue
                D=U-taken
                for j,p in enumerate(parts):
                    if i!=j:
                        for z in p: D=D&adj[z]
                D={z for z in D if len(adj[z])>=sum(f)-s}
                if len(D)<need: return
                choices.append((comb(len(D),need),i,need,sorted(D)))
            if not choices: return parts
            _,i,k,D=min(choices)
            for W in combinations(D,k):
                p=parts.copy(); p[i]=p[i]|set(W)
                q=go(f,p)
                if q is not None: return q
        if hole is None:
            for f in F:
                if max(sum(f)-s for s in f)>max(map(len,adj)): continue
                w=go(f,[set() for _ in f])
                if w is not None: return w
        else:
            x,y=hole
            for a,b,r in modes:
                f=(a,b)+r
                if len(adj[x])<sum(f)-a or len(adj[y])<sum(f)-b: continue
                w=go(f,[{x},{y}]+[set() for _ in r])
                if w is not None: return w

    def certify(edges):
        full=(1<<n)-1; G=[0]*n
        for i,j in set(pairs)-edges: G[i]|=1<<j; G[j]|=1<<i
        @lru_cache(None)
        def pm(s):
            if not s: return 1
            b=s&-s; t=s^b; w=t&G[b.bit_length()-1]; total=0
            while w:
                a=w&-w; w-=a; total+=pm(t^a)
            return total
        W={}; bad=0; least=None; has=False
        for t in combinations(V,10):
            s=sum(1<<i for i in t); p=pm(s); q=pm(full^s)
            least=p if least is None else min(least,p)
            has |= q>0
            if q and not p: bad+=1
            if p and q:
                for i,j in combinations(t,2):
                    if (i,j) not in edges and (i,j) not in W and pm(s^(1<<i)^(1<<j))==p:
                        W[i,j]=(s,p,q)
        print("H",sorted(edges),"delta",min(g.bit_count() for g in G),
              "has k-matching",has,"min P",least,"bad",bad,"deletions",sorted(W.items()),
              flush=True)

    solver=Glucose4(bootstrap_with=cs,with_proof=True)
    added=len(cs); seen=set(); blocks=models=0
    print("order",n,"K55-e without K37 witnesses","initial vars/clauses",P.top,added,
          "directory",directory,flush=True)
    while monotonic()<start+seconds:
        timer=threading.Timer(max(.05,start+seconds-monotonic()),solver.interrupt)
        timer.start()
        try: sat=solver.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        if sat is None: break
        if not sat:
            path=Path(directory)
            with gzip.open(path/"instance.cnf.gz","wt",compresslevel=2) as f:
                f.write(f"p cnf {P.top} {len(cs)}\n")
                for c in cs: f.write(" ".join(map(str,c))+" 0\n")
            proof=solver.get_proof()
            with gzip.open(path/"proof.drup.gz","wt",compresslevel=2) as f:
                for line in proof: f.write(line+"\n")
            print("UNSAT branch",models,blocks,len(seen),len(cs),"proof",len(proof),
                  proof[-1:] if proof else [],flush=True)
            for p in sorted(path.glob("*.gz")):
                print(p.name,p.stat().st_size,hashlib.sha256(p.read_bytes()).hexdigest())
            solver.delete()
            return
        models+=1
        val=set(solver.get_model()); edges={p for p in pairs if edge(*p) in val}
        adj=[set() for _ in V]
        for i,j in edges: adj[i].add(j); adj[j].add(i)
        w=findcopy(adj)
        if w is not None:
            add([-edge(i,j) for s,g in enumerate(w) for h in w[s+1:] for i in g for j in h])
            blocks+=1
        else:
            failed=[]
            for x,y in sorted(set(pairs)-edges,
                              key=lambda p:(not(p[0]<10<=p[1]),-sum(len(adj[z]) for z in p),p)):
                adj[x].add(y); adj[y].add(x)
                wit=findcopy(adj,(x,y))
                adj[x].remove(y); adj[y].remove(x)
                if wit is None:
                    assert (x,y) not in seen
                    failed.append((x,y))
                    if len(failed)==3: break
            if not failed:
                certify(edges); solver.delete(); return
            for x,y in failed: full_hole(x,y); seen.add((x,y))
        for c in cs[added:]: solver.add_clause(c)
        added=len(cs)
        if models<=3 or models in (5,10,20,50,100):
            print("models/blocks/exact holes/clauses",models,blocks,len(seen),added,
                  "time",round(monotonic()-start,2),flush=True)
    print("TIMEOUT; branch open",models,blocks,len(seen),solver.accum_stats(),flush=True)
    solver.delete()
''')
runpy.run_path(str(script))["search"](20, work)
```
