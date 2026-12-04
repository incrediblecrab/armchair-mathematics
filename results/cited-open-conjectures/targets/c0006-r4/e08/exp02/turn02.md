```python
from pathlib import Path
import sys
work = Path("/tmp/mc3-ap14-1w2omx2p")
sys.path.insert(0,str(work))
from experiment import *

src = r'''
from experiment import *
from threading import Timer

class Ordered:
    def __init__(self,d):
        self.d=d; self.pool=p=IDPool(); self.cl=[]; add=self.cl.append
        V=range(32)
        self.E={(i,j):p.id(("e",i,j)) for i,j in it.combinations(V,2)}
        for i,j,k in it.combinations(V,3):
            add([-self.E[i,j],-self.E[i,k],-self.E[j,k]])
        # F(k,i,j) means that if ij is blue it can be traversed as the
        # kth edge. Odd k traverses i -> j; even k traverses j -> i.
        # Discard states whose interval cannot fit the remaining edges.
        F={}
        for k in range(1,14):
            for i,j in self.E:
                if i>=k//2 and j<=31-(k-1)//2 and j-i>=14-k:
                    F[k,i,j]=p.id(("f",k,i,j)) if k>1 else 0
        for (k,i,j),v in F.items():
            if k>1:
                nxt=(k,i,j-1) if k%2 else (k,i+1,j)
                if nxt in F:add([-v,F[nxt]])
            cond=([-v] if k>1 else [])+[self.E[i,j]]
            if k==13:add(cond)
            else:
                nxt=(k+1,i+1,j) if k%2 else (k+1,i,j-1)
                if nxt in F:add(cond+[F[nxt]])
        # Root now ranges over actual positions; this encoding does not
        # prescribe the locations of any clique vertices or outsiders.
        roots=[]
        for i in V:
            es=[self.E[min(i,j),max(i,j)] for j in V if i!=j]
            c=CardEnc.atmost(es,d,vpool=p,encoding=EncType.seqcounter)
            self.cl.extend(c.clauses)
            if d==13 or i<5:
                r=p.id(("root",i)); roots.append(r)
                c=CardEnc.atleast(es,d,vpool=p,encoding=EncType.seqcounter)
                self.cl.extend([[-r]+row for row in c.clauses])
        add(roots)
    def matrix(self,m):
        pos=set(m);a=np.zeros((32,32),dtype=bool)
        for (i,j),v in self.E.items():a[i,j]=a[j,i]=v in pos
        return a

def count_direct(a,k):
    # Independent DP: advance all last-edge multiplicities from the outside
    # towards the inside. Coordinates of nonzeros are always i<j.
    b=np.triu(~a,1); X=b.astype(np.int64)
    for t in range(2,k):
        if t%2==0:
            X=b*(X.cumsum(axis=0)-X)
        else:
            X=b*(X[:,::-1].cumsum(axis=1)[:,::-1]-X)
    return int(X.sum())

def ordered_run(o,base,seconds):
    start=time.monotonic();rng=random.Random(125+o.d)
    full=np.triu(np.ones((32,32),dtype=bool),1)
    results={}; bestcore=None
    def bounded(s,ass,conf,secs):
        s.conf_budget(conf)
        timer=Timer(secs,s.interrupt);timer.start()
        try:return s.solve_limited(assumptions=ass,expect_interrupt=True)
        finally:timer.cancel();timer.join();s.clear_interrupt()
    # Persist a clean formula: assumptions in the accelerated runs are
    # temporary, never part of a global exclusion.
    path=Path(__file__).parent/("ordered%d.cnf"%o.d)
    CNF(from_clauses=o.cl).to_file(str(path))
    print("ORDERED",o.d,o.pool.top,len(o.cl),hashlib.sha256(path.read_bytes()).hexdigest(),flush=True)
    s=Solver(name="g4",bootstrap_with=o.cl)
    try:
        # First allow every embedding of the seed suggested by jittering
        # its five extra positions. Only a subset of its edge colours is
        # pinned. A negative restricted answer is not an upper bound.
        rnd=0
        while time.monotonic()-start<seconds:
            rnd+=1
            if rnd==1 or rnd%4==0:
                ext=sorted(rng.sample(range(27),5))
                idx=[x for x in range(27) for _ in range(1+(x in ext))]
                template=base[np.ix_(idx,idx)].copy()
                s.set_phases([v if template[i,j] else -v for (i,j),v in o.E.items()])
            mode=(rnd-1)%8
            if mode==7 or rnd==1:
                ass=[]; label="unrestricted"
            elif mode in (0,1,2):
                pct={0:.40,1:.63,2:.82}[mode]
                keep=rng.sample(range(32),round(32*pct))
                ass=[v if template[i,j] else -v for (i,j),v in o.E.items() if i in keep and j in keep]
                label="induced"
            elif mode in (3,4):
                pct=.50 if mode==3 else .25
                ass=[v if template[i,j] else -v for (i,j),v in o.E.items() if rng.random()<pct]
                label="edge"
            else:
                # The band is extremal for the path alone; free all long
                # edges and prescribe only a random subset of its interior.
                cutoff=rng.choice([5,7,9,10])
                ass=[-v for (i,j),v in o.E.items() if j-i<=cutoff and rng.random()<.93]
                label="near-band"
            rem=seconds-(time.monotonic()-start)
            if rem<=0:break
            ans=bounded(s,ass,18000 if ass else 75000,min(rem,2.1 if ass else 9.0))
            results[label,str(ans)]=results.get((label,str(ans)),0)+1
            if ans is True:
                a=o.matrix(s.get_model())
                assert max(a.sum(1))==o.d and count_direct(a,14)==0 and certificate(a)
                print("ORDERED WITNESS",o.d,label,flush=True)
                return True
            if ans is False:
                if not ass:
                    print("ORDERED GLOBAL UNSAT; get proof",o.d,flush=True);break
                core=s.get_core()
                if core is not None:bestcore=min(len(core),bestcore if bestcore is not None else 497)
        print("ORDERED RUN",o.d,results,"smallest restricted core",bestcore,
              "conflicts",s.accum_stats()["conflicts"],flush=True)
    finally:s.delete()
    return False
'''
(work/"ordered.py").write_text(src)
from ordered import *
base=decode(27,seed27)
print("SEED (rows in paper order, R=red)",flush=True)
for i in range(27):
    print("".join("-" if i==j else "R" if base[i,j] else "." for j in range(27)))
print("SEED max independent size / maximal independent set size histogram",flush=True)
import networkx as nx
from collections import Counter
print(sorted(Counter(map(len,nx.find_cliques(nx.from_numpy_array(np.triu(~base,1))))).items()),flush=True)
for n in [14,18,25,32]:
    g=np.random.default_rng(n)
    for _ in range(8):
        a=np.triu(g.random((n,n))<.32,1);a=a|a.T
        assert count_direct(a,14)==int(tables(a,14)[0][14].sum())
for d in (13,12):
    if ordered_run(Ordered(d),base,113):break
```
