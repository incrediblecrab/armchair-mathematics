```python
from pathlib import Path
import subprocess, sys

base = Path("/home/runner/work/_temp/w/mc4-ap8-eiip64k0/experiment.py")
assert base.is_file(), "The turn-1 experiment is unavailable"
p = base.with_name("ranked_peels.py")
src = base.read_text().replace("self.schedules(129-m)", "self.A=A\n        self.schedules(129-m)")
src = src[:src.index('if __name__=="__main__":')]
p.write_text(src + r'''
import numpy as np
from functools import lru_cache
from pysat.solvers import Cadical195

def make_tables():
    tables={}
    for q in (14,13,12):
        words=np.array([w for w in range(1<<q) if max(w.bit_count(),q-w.bit_count())<=7],
                       dtype=np.uint16)
        O=[((words>>k)&1).astype(bool) for k in range(q)]
        for cut in range(q+1):
            # Clockwise red-neighbour indices, rotated into the paper's linear order.
            order=list(range(cut,q))+list(range(cut))
            one=np.ones(len(words),dtype=np.int8)
            L=[one]*q
            R=[one]*q
            bad=np.zeros(len(words),dtype=bool)
            for span in range(1,q):
                LL=[]; RR=[]
                for i in range(q-span):
                    a,b=sorted((order[i],order[i+span]))
                    forced=~(O[a] & ~O[b])
                    LL.append(np.maximum(L[i],forced*(1+R[i+1])))
                    RR.append(np.maximum(R[i+1],forced*(1+L[i])))
                    bad|=LL[-1]>=8
                L,R=LL,RR
            tables[q,cut]=tuple(map(int,words[~bad]))
        union=set().union(*(tables[q,c] for c in range(q+1)))
        print("neighbour count",q,"cut-marked words",
              sum(len(tables[q,c]) for c in range(q+1)),"union",len(union),flush=True)
    return tables

class Ranked(Formula):
    def ranks(self,tables):
        n=self.n
        for v in range(n):
            bits=[self.var() for _ in range(14)]
            @lru_cache(None)
            def bdd(k,q,words):
                if not words: return self.F
                if len(words)==1<<(q-k): return self.T
                lo=bdd(k+1,q,tuple(w>>1 for w in words if not w&1))
                hi=bdd(k+1,q,tuple(w>>1 for w in words if w&1))
                if lo==hi: return lo
                return self.OR(self.AND(-bits[k],lo),self.AND(bits[k],hi))
            h=[self.T]+[self.F]*15
            cut=h if v==n-1 else None
            for t in range(1,n):
                j=(v+t)%n
                red=-self.E[edge(v,j)]
                for k in range(14):
                    if h[k]==self.F: break
                    exact=self.AND(h[k],-h[k+1])
                    if exact!=self.F:
                        self.C.append([-exact,-self.A[v,j],bits[k]])
                        self.C.append([-exact,-self.A[j,v],-bits[k]])
                h=[self.T]+[self.OR(h[k],self.AND(red,h[k-1])) for k in range(1,16)]
                if j==n-1: cut=h
            assert cut is not None
            self.C.append([-h[15]])
            for q in (14,13,12):
                g=self.AND(h[q],-h[q+1])
                feasible=range(max(0,q-v),min(q,n-1-v)+1)
                union=tuple(sorted(set().union(*(tables[q,c] for c in feasible))))
                self.C.append([-g,bdd(0,q,union)])
                for c in feasible:
                    self.C.append([-g,-cut[c],cut[c+1],bdd(0,q,tables[q,c])])
            bdd.cache_clear()

def main(m,engine,limit):
    start=time.monotonic()
    tables=make_tables()
    f=Ranked(25)
    f.ramsey(m)
    f.ranks(tables)
    digest=hashlib.sha256()
    for c in f.C: digest.update((" ".join(map(str,c))+" 0\n").encode())
    print(m,engine,"shared-prefix peel + rank base",f.nv,len(f.C),
          digest.hexdigest(),"build seconds",round(time.monotonic()-start,2),flush=True)
    cls=Cadical195 if engine=="cadical" else Glucose3
    with cls(with_proof=True) as s:
        if engine=="cadical":
            s.configure(dict(elim=0,block=0,cover=0,condition=0,lucky=0))
        s.append_formula(f.C)
        s.conf_budget(limit)
        ans=s.solve_limited()
        print(m,engine,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "elapsed",round(time.monotonic()-start,2),flush=True)
        if ans is True:
            recount(f,s.get_model(),m)
        if ans is not False: return
        proof=s.get_proof() or []
    data=("\n".join(proof)+"\n").encode()
    out=Path(__file__).with_name(f"rank-{m}-{engine}.drup")
    out.write_bytes(data)
    print("saved proof",out,"bytes",len(data),flush=True)
    used=rup(f.C,proof)
    print("PROOF-CHECKED",m,engine,"RUP additions",used,"sha256",
          hashlib.sha256(data).hexdigest(),flush=True)

if __name__=="__main__":
    main(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]))
''', encoding="ascii")

for m, engine, limit, seconds in [(129,"cadical",240000,178),(129,"glucose",120000,108)]:
    try:
        r=subprocess.run([sys.executable,"-u",str(p),str(m),engine,str(limit)],timeout=seconds)
    except subprocess.TimeoutExpired:
        print(m,engine,"timeout; no exclusion",flush=True)
        continue
    if r.returncode:
        print(m,engine,"incomplete; no exclusion",flush=True)
```
