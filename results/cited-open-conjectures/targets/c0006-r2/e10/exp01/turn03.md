```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from threading import Timer
from hashlib import sha256
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = monotonic()
GOOD = {m: set(range(1 << m)) for m in range(9)}
path = (0, 8, 1, 7, 2, 6, 3, 5, 4)
pairs = [tuple(sorted(ab)) for ab in zip(path, path[1:])]
GOOD[9] = {w for w in range(512)
           if any(not (w >> a & 1) and (w >> b & 1) for a,b in pairs)}
for m in range(10,17):
    GOOD[m] = {w for w in range(1 << m)
               if all((w % (1 << i) | ((w >> (i+1)) << i)) in GOOD[m-1]
                      for i in range(m))}
print("Compatible forced-prefix words:", [(m,len(GOOD[m])) for m in range(9,17)], flush=True)

class CoreSearch:
    def __init__(self,n,q,word=True):
        self.n=n
        V=range(1,n+1)
        self.e=e={ab:i for i,ab in enumerate(combinations(V,2),1)}
        self.top=T=len(e)+1
        self.cl=[[T]]
        def fresh():
            self.top+=1
            return self.top
        def add(*ls):
            if T not in ls and not any(-a in ls for a in ls):
                self.cl.append(list(dict.fromkeys(a for a in ls if a!=-T)))
        def OR_AND(a,b,c):
            if a==T: return T
            if -T in (b,c) or b==-c: return a
            if b==T: b,c=c,b
            if c==T or b==c:
                if a==-T or a==b: return b
                if a==-b: return T
            x=fresh()
            add(-a,x); add(-b,-c,x); add(-x,a,b); add(-x,a,c)
            return x
        @lru_cache(None)
        def dp(left,m,i,j):
            if j-i+1<m: return -T
            if m==1: return T
            a=dp(left,m,i,j-1) if left else dp(left,m,i+1,j)
            c=dp(False,m-1,i+1,j) if left else dp(True,m-1,i,j-1)
            return OR_AND(a,-e[i,j],c)
        def cap(xs,b):
            if b<0: add(); return
            if b>=len(xs): return
            enc=CardEnc.atmost(lits=xs,bound=b,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,enc.nv); self.cl.extend(enc.clauses)
        add(-e[1,2])
        for i in range(1,q): add(e[i,n])
        add(-e[q,n])
        cap([e[i,n] for i in range(q+1,n)],17-q)
        for i in range(max(q+1,3),n):
            h=dp(True,7,i,n-1)
            add(-e[i,n],h); add(e[i,n],-h)
        for i in range(3,n+1): add(-dp(True,9,i,n))
        for a,b,c,d in combinations(V,4):
            if (a,b)!=(1,2): add(-e[a,b],-e[b,c],-e[c,d],-e[a,d])
        self.units={}
        seen=-T
        for j in range(3,n+1):
            h6=dp(False,6,3,j); h8=dp(False,8,3,j)
            x,y=e[1,j],e[2,j]
            add(-h8,x); add(-h8,y); add(-seen,x,y)
            if j<n:
                # For j<=p only H8 needs x, and only H6 needs y.
                # For j>p a double red outside H8 can drop x.
                # All these deletions preserve p, q and the suffix.
                add(-x,h8,seen); add(-y,h6,seen); add(-x,-y,h8)
            hit=OR_AND(-T,h6,-y)
            self.units[j]=[hit,-seen]
            seen=OR_AND(seen,hit,T)
        add(seen)
        def edge(a,b): return e[min(a,b),max(a,b)]
        for v in (n,1,2):
            U=list(range(v+1,n+1))+list(range(1,v))
            sink={i:fresh() for i in U}
            for a,b in combinations(U,2):
                add(-edge(v,a),-edge(a,b),sink[b])
                add(-edge(v,b),-edge(a,b),-sink[a])
            for s in (-1,1):
                cap([OR_AND(-T,edge(v,i),s*sink[i]) for i in U],8)
            if v!=n or not word or q<10: continue
            # Reuse the same source/sink bits. On the forced prefix only
            # earlier-source -> later-sink can be red.
            m=q-1; nodes={}
            def trie(i,ws):
                if not ws: return -T
                if len(ws)==1<<(m-i): return T
                lo=trie(i+1,[w>>1 for w in ws if not w&1])
                hi=trie(i+1,[w>>1 for w in ws if w&1])
                if lo==hi: return lo
                key=i,lo,hi
                if key not in nodes:
                    z=nodes[key]=fresh(); b=sink[i+1]
                    add(-z,b,lo); add(-z,-b,hi)
                    add(z,b,-lo); add(z,-b,-hi)
                return nodes[key]
            add(trie(0,sorted(GOOD[m])))
        dp.cache_clear()
    def rows(self,model):
        pos=set(model)
        return [sum(1<<(j-i-1) for j in range(i+1,self.n+1) if self.e[i,j] in pos)
                for i in range(1,self.n+1)]

def certificate(rows):
    V=range(1,len(rows)+1)
    def r(i,j): return rows[i-1]>>(j-i-1)&1
    mc=sum(r(a,b) and r(b,c) and r(c,d) and r(a,d) for a,b,c,d in combinations(V,4))
    ap=sum(not(r(a,i) or r(b,i) or r(b,h) or r(c,h) or r(c,g) or r(d,g) or r(d,f) or r(e,f))
           for a,b,c,d,e,f,g,h,i in combinations(V,9))
    return sum(x.bit_count() for x in rows),mc,ap

def verify(clauses,proof,deadline):
    k=0
    with Solver(name='m22',bootstrap_with=clauses) as ck:
        for line in proof+['0']:
            if line.startswith('d '): continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            ok,_=ck.propagate(assumptions=[-u for u in c])
            if ok: return ("NOT-RUP",k,c[:8])
            k+=1
            if not c: return ("CHECKED-EMPTY",k)
            ck.add_clause(c)
            if k%1024==0 and monotonic()>deadline: return ("UNCHECKED-TIMEOUT",k)

w=[int(s,16) for s in "1253f80 1efe000 69efe0 7ffe80 1a7ff8 1fff80 fffc0 34fff 3fec0 1ffe0 fff0 7f00 3fb0 1fc0 fe0 4b0 258 12c 96 4b 0 0 0 0 0 0 0".split()]
f=CoreSearch(27,1)
fixed=[v if (w[a-1]>>(b-a-1))&1 else -v for (a,b),v in f.e.items() if 3<=a<b<27]
with Solver(name='g4',bootstrap_with=f.cl) as s:
    assert s.solve(assumptions=fixed+f.units[8])
    counts=certificate(f.rows(s.get_model()))
    print("Known core, normalized and canonically re-extended on 27:",counts,flush=True)
    assert counts[1:]==(0,0)

cases=[(17,None,250000,14),(16,None,650000,30),(15,None,400000,18),
       (16,27,120000,7),(15,27,120000,7),(14,27,120000,7),
       (13,27,120000,7),(12,27,120000,7),(17,8,120000,7),
       (16,26,150000,8),(15,26,150000,8),(2,28,400000,18),(1,28,400000,18)]
for q,p,budget,seconds in cases:
    if monotonic()-start>242: break
    f=CoreSearch(28,q)
    cl=f.cl+([] if p is None else [[lit] for lit in f.units[p]])
    with Solver(name='g4',bootstrap_with=cl,with_proof=True) as s:
        timer=Timer(seconds,s.interrupt); s.conf_budget(budget); timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join(); s.clear_interrupt()
        print("q",q,"p",p if p is not None else "ANY-FINITE",
              {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[ans],
              "conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans:
            rows=f.rows(s.get_model()); counts=certificate(rows)
            print("ROWS"," ".join(f"{r:x}" for r in rows),"red,MC4,AP9",counts,flush=True)
            assert counts[1:]==(0,0)
            break
        if ans is False:
            proof=s.get_proof()
            cnf=(f"p cnf {f.top} {len(cl)}\n"+"".join(" ".join(map(str,c))+" 0\n" for c in cl))
            ph=sha256(("\n".join(proof)+"\n").encode()).hexdigest()
            print("audit",verify(cl,proof,min(start+270,monotonic()+18)),
                  "CNF",sha256(cnf.encode()).hexdigest(),"proof",ph,flush=True)
```
