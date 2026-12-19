```python
from collections import Counter
from itertools import combinations, product
from time import monotonic
from tempfile import NamedTemporaryFile
import json
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Independent check: encode the definition on the original digraph, without
# rectangle templates, degree-based pruning of cuts, or fragment disjointness.
def mask(seq):
    return sum(1 << v for v in seq)

def vertices(a):
    while a:
        b = a & -a
        yield b.bit_length() - 1
        a ^= b

def reach(rows, u, live):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = rows[b.bit_length()-1] & live & ~seen
        todo |= new
        seen |= new
    return seen

def orbits(k):
    m = k+4
    perms = []
    for a,b in product((1,-1), repeat=2):
        f, g = list(range(4))[::a], list(range(4,m))[::b]
        perms.append(f+g)
        if k == 4:
            perms.append(g+f)
    return sorted(Counter(min(mask(f[i] for i in p) for f in perms)
                          for p in combinations(range(m),k)).items())

class Search:
    def __init__(self,k):
        self.k, self.m, self.n = k, k+4, 2*(k+4)
        m,n = self.m,self.n
        self.full = (1<<n)-1
        self.E = [(i,i+1) for i in range(m-1) if i!=3]
        self.fixed = [(m+i,j) for e in self.E for i,j in (e,e[::-1])]
        self.deletions = [mask(s) for d in range(k) for s in combinations(range(n),d)]
        assert len(self.deletions)=={3:106,4:697}[k]
        pool = IDPool()
        var = pool.id
        C = []
        def exact(xs,d):
            C.extend([ -v for v in t ] for t in combinations(xs,d+1))
            C.extend(list(t) for t in combinations(xs,len(xs)-d+1))
        self.p = [var(('port',i)) for i in range(m)]
        self.u = {(i,j):var(('arc',i,j)) for i in range(m) for j in range(m) if i!=j}
        self.possible = [(i,m+i,z) for i,z in enumerate(self.p)]
        for (i,j),z in self.u.items():
            self.possible.extend(((i,j,z),(m+j,m+i,z)))
        for i in range(m):
            deg = sum(i in e for e in self.E)
            exact([self.p[i]]+[self.u[i,j] for j in range(m) if i!=j],k)
            exact([self.u[j,i] for j in range(m) if i!=j],k+1-deg)

        on = []
        for h,(i,j) in enumerate(self.E):
            z = var(('on',h))
            on.append(z)
            L,R,S = [[var((h,t,v)) for v in range(n)] for t in ('L','R','S')]
            for l,r,s in zip(L,R,S):
                C.extend(([l,r,s],[-l,-r],[-l,-s],[-r,-s],[z,l]))
            C.extend(CardEnc.atmost(S,k-1,vpool=pool,encoding=EncType.seqcounter).clauses)
            C.extend(([-z,L[m+i]],[-z,R[j]]))
            for a,b in self.fixed:
                if (a,b)!=(m+i,j):
                    C.append([-L[a],-R[b]])
            for a,b,arc in self.possible:
                C.append([-L[a],-R[b],-arc])
        self.threshold = [var(('threshold',q)) for q in range(len(on)+1)]
        for q in range(1,len(on)+1):
            C.extend([-self.threshold[q],*t] for t in combinations(on,len(on)-q+1))
        self.sat = Solver(name='g4',bootstrap_with=C)
        self.lazy = set()
        self.best = -1

    def audit(self,model):
        k,m,n = self.k,self.m,self.n
        arcs = self.fixed + [(a,b) for a,b,z in self.possible if z in model]
        rows,back = [0]*n,[0]*n
        for a,b in arcs:
            assert a!=b and not (rows[a]>>b)&1
            rows[a] |= 1<<b
            back[b] |= 1<<a
        assert [(a.bit_count(),b.bit_count()) for a,b in zip(rows,back)] == (
            [(k,k+1)]*m+[(k+1,k)]*m)
        bad = set()
        for S in self.deletions:
            live = self.full^S
            root = (live & -live).bit_length()-1
            for rr in (rows,back):
                A = reach(rr,root,live)
                if A==live:
                    continue
                B = live^A
                if rr is back:
                    A,B = B,A
                assert not any((A>>a)&(B>>b)&1 for a,b in self.fixed)
                c = tuple(sorted({z for a,b,z in self.possible if (A>>a)&(B>>b)&1}))
                assert not any(z in model for z in c)
                bad.add(c)
        if bad:
            assert bad.isdisjoint(self.lazy)
            for c in sorted(bad):
                self.sat.add_clause(list(c))
            self.lazy.update(bad)
            return None

        # Independently determine exactly which arcs are critical in this model.
        cert, disp = [], []
        for a,b in sorted(arcs):
            rr = rows.copy()
            rr[a] ^= 1<<b
            for S in self.deletions:
                if S & ((1<<a)|(1<<b)):
                    continue
                A = reach(rr,a,self.full^S)
                if not A>>b&1:
                    cert.append((a,b,S,A))
                    break
            else:
                disp.append((a,b))
        assert set(disp)<=set(self.fixed)
        assert all(((m+i,j) in disp)==((m+j,i) in disp) for i,j in self.E)
        q = len(self.E)-len(disp)//2
        if q>self.best:
            self.best=q
            obj=dict(k=k,numbering="x_i=i, y_i=m+i, zero-based",path_edges=self.E,
                     ports=[i for i,z in enumerate(self.p) if z in model],
                     U_rows=[r & ((1<<m)-1) for r in rows[:m]],
                     passed=len(self.deletions),critical_arcs=len(cert),dispensable=disp)
            print("BEST",json.dumps(obj),flush=True)
            if not disp:
                obj['certificates_tail_head_deleted_reachable']=cert
                with NamedTemporaryFile(mode='w',prefix='self_converse_',suffix='.json',
                                        delete=False) as f:
                    json.dump(obj,f)
                    print("HIT",f.name,json.dumps(obj),flush=True)
        return q

    def optimum(self,P,top,deadline):
        a = [z if P>>i&1 else -z for i,z in enumerate(self.p)]
        for q in range(top,-1,-1):
            while monotonic()<deadline:
                self.sat.conf_budget(1800)
                ans=self.sat.solve_limited(assumptions=a+[self.threshold[q]])
                if ans is None:
                    continue
                if not ans:
                    break
                actual=self.audit(set(self.sat.get_model()))
                if actual is not None:
                    assert actual==q,(q,actual)
                    return 'exact',q
            else:
                return 'unknown',q
        return 'no-strong-completion',-1

def run():
    start=monotonic()
    jobs=[]
    searches={}
    hist={3:Counter(),4:Counter()}
    for k in (3,4):
        searches[k]=Search(k)
        for P,w in orbits(k):
            jobs.append((k,P,w,len(searches[k].E)))
    for phase in (1,2):
        pending=[]
        for t,(k,P,w,top) in enumerate(jobs):
            s=searches[k]
            now=monotonic()
            budget=min(6,(start+265-now)/max(1,len(jobs)-t)) if phase==1 else (
                (start+275-now)/max(1,len(jobs)-t))
            status,q=s.optimum(P,top,now+max(0,budget))
            print("k",k,"ports",tuple(i+1 for i in vertices(P)),"weight",w,status,q,
                  "shared lazy clauses",len(s.lazy),flush=True)
            if status=='unknown':
                pending.append((k,P,w,q))
            else:
                hist[k][q]+=w
                if q==len(s.E):
                    return
        jobs=pending
        if not jobs:
            break
    print("EXACT HISTOGRAM: k -> {max critical heavy pairs: labelled port sets}",
          {k:dict(sorted(c.items())) for k,c in hist.items()},
          "unresolved",jobs,"seconds",round(monotonic()-start,2),flush=True)
    for s in searches.values():
        s.sat.delete()

run()
```
