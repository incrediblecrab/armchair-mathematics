```python
from pathlib import Path
from time import monotonic
import sys
work=Path("/tmp/three_block_claws_xrd87nh2")
sys.path.insert(0,str(work))
from claw import *

source=r'''
from claw import *
INC=[mask(j for j,f in enumerate(F) if v in f) for v in range(36)]
FULL=(1<<len(F))-1

class Cover:
    def __init__(self,h):
        self.h=h
        self.n=verify_disk(h)
        self.e=Engine()
        self.s=self.e.s
        self.gs=self.e.prepare(h)
        self.fi={l:i for i,l in enumerate(self.e.faces)}
        self.vi=defaultdict(int)
        for v,l in enumerate(self.gs): self.vi[l]|=1<<v
        # First-occurrence color order removes only global color permutations.
        for v in range(36):
            for c in (1,2,3):
                self.s.add_clause([-(4*v+c+1)]+[4*w+c for w in range(v)])
        self.models=[]
        self.stats=Counter()
    def close(self):
        self.s.delete()
    def get(self,r,t):
        for br,bt,col in self.models:
            if not (br&r or bt&t):
                self.stats['reuse']+=1
                return True
        a=[self.e.faces[j] for j in bits(r)]+[self.gs[v] for v in bits(t)]
        if self.s.solve(assumptions=a):
            mod=set(self.s.get_model())
            co=tuple(next(c for c in range(4) if 4*v+c+1 in mod) for v in range(36))
            br=mask(j for j in bits(FULL^self.h) if len({co[v] for v in F[j]})!=3)
            bt=mask(v for v,ns in enumerate(self.n)
                    if len({co[w] for w in bits(ns)})<min(3,ns.bit_count()))
            assert not (br&r or bt&t)
            self.models.insert(0,(br,bt,co))
            self.stats['sat']+=1
            return True
        cf=cv=0
        for l in self.s.get_core():
            if l in self.fi: cf|=1<<self.fi[l]
            else: cv|=self.vi[l]&t
        self.stats['unsat']+=1
        return cf,cv
    def prove(self,P=0,limit=50000):
        r=FULL^self.h
        for v in bits(P): r &= ~INC[v]
        stack=[(r,ALL)]
        nodes=0
        while stack and nodes<limit:
            r,t=stack.pop()
            nodes+=1
            ans=self.get(r,t)
            if ans is True: continue
            cf,cv=ans
            # Every marking asks for each marked face and every actually
            # untouched vertex. No feasible request asks for both endpoints
            # of an incidence. A split below preserves all feasible requests.
            options=[]
            for v in bits(cv):
                if not INC[v]&cf: continue
                options.append(((INC[v]&cf).bit_count(),(INC[v]&r).bit_count(),0,v))
            for j in bits(cf):
                if not FM[j]&cv: continue
                options.append(((FM[j]&cv).bit_count(),(FM[j]&t).bit_count(),1,j))
            if not options:
                # Take exactly the core's face guards and independently
                # reconstruct and solve the full graph before reporting.
                self.check_negative(cf)
                raise SystemExit
            _,_,kind,x=max(options)
            if kind:
                stack.extend([(r & ~(1<<x),t),(r,t & ~FM[x])])
            else:
                stack.extend([(r & ~INC[x],t),(r,t & ~(1<<x))])
        return not stack,nodes
    def check_negative(self,r):
        n=[set(bits(ns)) for ns in self.n]
        for j in bits(r):
            idx=len(n); n.append(set(F[j]))
            for v in F[j]: n[v].add(idx)
        clauses=[]
        for v,ns in enumerate(n):
            xx=[4*v+c+1 for c in range(4)]
            clauses.append(xx)
            clauses.extend([-a,-b] for a,b in combinations(xx,2))
            if ns:
                for p in combinations(range(4),min(3,len(ns))-1):
                    clauses.append([4*w+c+1 for w in sorted(ns) for c in range(4) if c not in p])
        with Solver(name='g4',bootstrap_with=clauses,with_proof=True) as s:
            assert not s.solve()
            proof=s.get_proof()
        print("COUNTEREXAMPLE h",list(bits(self.h)),"marks",list(bits(r)),
              "final order",len(n),"clauses",len(clauses),"proof length",len(proof),
              "proof",proof,flush=True)
'''
(work/"cover.py").write_text(source)
from cover import *
rows={h:(ts,loss) for h,ts,loss in claws()}
by=defaultdict(list)
for h,(ts,loss) in rows.items():
    by[ts,tuple(w!=-1 for w in loss)].append(h)
mins={h for hs in by.values() for h in hs if h.bit_count()==min(x.bit_count() for x in hs)}
def order(h):
    ts,loss=rows[h]
    return (h not in mins,-sum(w!=-1 for w in loss),h.bit_count(),h)
todo=sorted(rows,key=order)
stats=defaultdict(Counter)
hard=(0,)
completed=[]
start=monotonic()
for i,h in enumerate(todo):
    if monotonic()-start>235: break
    c=Cover(h)
    done,nodes=c.prove(limit=2000)
    k=sum(w!=-1 for w in rows[h][1])
    s=stats[h in mins,k]
    s['attempted']+=1; s['proved']+=done; s['one']+=done and nodes==1
    s['nodes']+=nodes; s.update(c.stats)
    if done: completed.append(h)
    if nodes>hard[0]:
        hard=(nodes,h,len(c.models),done,list(bits(h)),rows[h])
    if i in (0,35,143,238,263,500,900):
        print("progress",i+1,"seconds",round(monotonic()-start,1),
              "hardest so far",hard[:4],flush=True)
    c.close()
(work/"completed3.txt").write_text(''.join(f"{h}\n" for h in completed))
print("all-marking coverage, by (shortest, number reduced)")
for k,s in sorted(stats.items()): print(k,dict(s))
print("proved",len(completed),"of",len(todo),"hardest",hard,"elapsed",round(monotonic()-start,2))
```
