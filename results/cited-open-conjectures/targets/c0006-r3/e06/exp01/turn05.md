```python
from itertools import combinations
from functools import lru_cache
import hashlib, time, threading
import numpy as np
from pysat.solvers import Glucose4, Minisat22

N=25
V=range(N)
E=list(combinations(V,2))
def key(a,b): return (a,b) if a<b else (b,a)

def words():
    tab={}
    for q in (14,13,12):
        W=np.array([w for w in range(1<<q) if q-7<=w.bit_count()<=7],dtype=np.uint16)
        O=[((W>>i)&1).astype(bool) for i in range(q)]
        for c in range(q+1):
            order=list(range(c,q))+list(range(c))
            one=np.ones(len(W),dtype=np.int8)
            L,R=[one]*q,[one]*q
            bad=np.zeros(len(W),dtype=bool)
            for d in range(1,q):
                ll,rr=[],[]
                for i in range(q-d):
                    a,b=sorted((order[i],order[i+d]))
                    blue=~(O[a] & ~O[b])
                    ll.append(np.maximum(L[i],blue*(1+R[i+1])))
                    rr.append(np.maximum(R[i+1],blue*(1+L[i])))
                    bad |= ll[-1]>=8
                L,R=ll,rr
            tab[q,c]=tuple(map(int,W[~bad]))
    return tab

class Formula:
    def __init__(self,n):
        self.n=n
        self.nv=1
        self.C=[[1]]
        self.cache={}
        self.B={e:self.new() for e in combinations(range(n),2)}
        self.lines={}
        for op in "TRLB":
            g={}
            for e in sorted(self.B,reverse=op in "RB"):
                g.setdefault(e[1] if op in "TB" else e[0],[]).append(e)
            self.lines[op]=list(g.values())

    def new(self):
        self.nv+=1
        return self.nv

    def c(self,*l):
        if 1 not in l: self.C.append([x for x in l if x!=-1])

    def both(self,a,b):
        if -1 in (a,b) or a==-b: return -1
        if a==1 or a==b: return b
        if b==1: return a
        k=(a,b) if a<b else (b,a)
        if k not in self.cache:
            z=self.cache[k]=self.new()
            self.C.extend(([-z,a],[-z,b],[z,-a,-b]))
        return self.cache[k]

    def either(self,a,b): return -self.both(-a,-b)
    def advance(self,h,x): return [1]+[self.either(h[k],self.both(x,h[k-1])) for k in range(1,len(h))]

    def scan(self,S,op):
        before,hit={},[]
        for line in self.lines[op]:
            h=-1
            for e in line:
                before[e]=h
                h=self.either(h,S.get(e,-1))
            if h!=-1: hit.append(h)
        return before,hit

    def extend(self,S,alphabet,start,r):
        avail=[{e:1 for e in S}]
        dp=S
        for t in range(r):
            before,_=self.scan(dp,alphabet[(start+t)%2])
            avail.append(before)
            dp={e:self.both(x,before[e]) for e,x in S.items()}
        return avail

    def width(self,S,o,i,h,budget):
        # If an absent cell cannot complete the residual forbidden chain,
        # it can be added. Cells strictly increasing in both coordinates
        # can all be added together: a nested zigzag uses at most one.
        r=6-o-i
        outer=self.extend(S,"TR",o,r)
        inner=self.extend(S,"LB",i,r)
        prev=[[-1]*(budget+1) for _ in range(self.n+1)]
        for a in range(self.n):
            cur=[[-1]*(budget+1)]
            for b in range(self.n):
                e=(a,b)
                z=-1
                if e in S:
                    z=-S[e]
                    for t in range(r+1):
                        z=self.both(z,-self.both(outer[t][e],inner[r-t][e]))
                cell=[]
                for k in range(budget+1):
                    reach=self.both(z,prev[b][k-1] if k else 1)
                    self.c(-reach,-h[budget-k])
                    cell.append(self.either(reach,self.either(cur[-1][k],prev[b+1][k]))
                                if k<budget else -1)
                cur.append(cell)
            prev=cur

    def peel(self,budget):
        def rec(S,o,i,h):
            depth=o+i
            if depth==6:
                for x in S.values(): self.c(-x)
                self.c(h[-1])
                return
            if depth<=4: self.width(S,o,i,h,budget)
            for op,p,q in (("TR"[o%2],o+1,i),("LB"[i%2],o,i+1)):
                before,hit=self.scan(S,op)
                assert len(hit)==self.n-1-depth
                child={}
                for e,x in S.items():
                    z=self.both(x,before[e])
                    if z!=-1: child[e]=z
                hh=h
                for z in hit:
                    self.c(z,-hh[-1])
                    if budget: hh=self.advance(hh,-z)
                rec(child,p,q,hh)
        rec(self.B,0,0,[1]+[-1]*budget)

    def degrees(self,m,tab):
        n=self.n
        B=lambda i,j:self.B[key(i,j)]
        A={(i,j):self.new() for i in V for j in V if i!=j}
        for (i,j),b in self.B.items():
            x,y=A[i,j],A[j,i]
            self.C.extend(([b,x,y],[-x,-y],[-x,-b],[-y,-b]))
        for a,b,c,d in combinations(V,4): self.c(B(a,b),B(b,c),B(c,d),B(a,d))
        for a,b,c in combinations(V,3):
            cyc=(A[a,b],A[b,c],A[c,a])
            edges=(B(a,b),B(b,c),B(a,c))
            for z in cyc: self.c(*edges,z)
            for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                self.c(-A[k,j],B(i,k),B(i,j))
        D=m-125
        deficit=[[],[]]
        exc=[]
        for v in V:
            order=[(v+t)%n for t in range(1,n)]
            for side in range(2):
                arcs=[A[v,j] if not side else A[j,v] for j in order]
                for a,b in combinations(range(24),2):
                    self.c(-arcs[a],-arcs[b],B(order[a],order[b]))
                h=[1]+[-1]*8
                for x in arcs: h=self.advance(h,x)
                self.c(-h[8])
                deficit[side].extend(-h[k] for k in range(1,8))

            h=[1]+[-1]*15
            cut=h if v==24 else None
            bits=[self.new() for _ in range(14)]
            for j in order:
                for k in range(14):
                    if h[k]==-1: break
                    self.c(-h[k],h[k+1],-A[v,j],bits[k])
                    self.c(-h[k],h[k+1],-A[j,v],-bits[k])
                h=self.advance(h,-B(v,j))
                if j==24: cut=h
            self.c(-h[15])
            exc.append(-h[14])
            @lru_cache(None)
            def trie(k,q,ws):
                if not ws: return -1
                if len(ws)==1<<(q-k): return 1
                lo=trie(k+1,q,tuple(w>>1 for w in ws if not w&1))
                hi=trie(k+1,q,tuple(w>>1 for w in ws if w&1))
                if lo==hi: return lo
                return self.either(self.both(-bits[k],lo),self.both(bits[k],hi))
            for q in (14,13,12):
                g=self.both(h[q],-h[q+1])
                cuts=range(max(0,q-v),min(q,24-v)+1)
                ws=tuple(sorted(set().union(*(tab[q,c] for c in cuts))))
                self.c(-g,trie(0,q,ws))
                for c in cuts: self.c(-g,-cut[c],cut[c+1],trie(0,q,tab[q,c]))
            trie.cache_clear()
        for seq in deficit:
            h=[1]+[-1]*(D+1)
            for x in seq: h=self.advance(h,x)
            self.c(h[D]); self.c(-h[D+1])
        self.d=[1]+[-1]*10
        for x in exc: self.d=self.advance(self.d,x)
        outer=self.extend(self.B,"TR",0,6)
        for e,x in self.B.items(): self.c(-x,-outer[-1][e])

def ck(C,proof):
    with Minisat22() as s:
        for c in C:
            if not s.add_clause(c,no_return=False): return 0
        count=0
        for line in [*proof,"0"]:
            t=line.split()
            if not t or t[0]=="d": continue
            assert t[-1]=="0"
            c=list(map(int,t[:-1]))
            ok,_=s.propagate(assumptions=[-x for x in c])
            if ok: raise ValueError(("not RUP",count+1,c[:15]))
            count+=1
            if not c or not s.add_clause(c,no_return=False): return count
    raise ValueError("no contradiction")

def small():
    # Compare every addability circuit with direct ordered-chain insertion,
    # including internal residuals and both parities of starting operation.
    from random import Random
    rng=Random(1703)
    checked=0
    for _ in range(50):
        n=9
        original={e for e in combinations(range(n),2) if rng.random()<0.66}
        S=original.copy()
        o=i=0
        for depth in range(6):
            r=6-depth
            domain=set(combinations(range(n),2))
            def prior(s,op,e):
                a,b=e
                if op=="T": return any((j,b) in s for j in range(a))
                if op=="R": return any((a,j) in s for j in range(b+1,n))
                if op=="L": return any((a,j) in s for j in range(a+1,b))
                return any((j,b) in s for j in range(a+1,b))
            def avail(alpha,start):
                out=[domain]; z=S
                for t in range(r):
                    pot={e for e in domain if prior(z,alpha[(start+t)%2],e)}
                    out.append(pot); z=pot&S
                return out
            O,I=avail("TR",o),avail("LB",i)
            for e in domain-S:
                direct=False
                for vs in combinations(range(n),r+2):
                    a,b=0,len(vs)-1
                    chain=[(vs[a],vs[b])]
                    for t in range(r):
                        if (o+t)%2==0: a+=1
                        else: b-=1
                        chain.append((vs[a],vs[b]))
                    if e in chain and all(f==e or f in S for f in chain):
                        direct=True; break
                assert direct==any(e in O[t] and e in I[r-t] for t in range(r+1))
                checked+=1
            if rng.randrange(2): op="TR"[o%2]; o+=1
            else: op="LB"[i%2]; i+=1
            S={e for e in S if prior(S,op,e)}
    print("direct residual insertion comparisons",checked,flush=True)

def solve(f,m,dmax,seconds):
    extra=[] if dmax is None else [[-f.d[dmax+1]]]
    C=f.C+extra
    dig=hashlib.sha256()
    for c in C: dig.update((" ".join(map(str,c))+" 0\n").encode())
    tag=(m,dmax)
    print(tag,"variables",f.nv,"clauses",len(C),"base",dig.hexdigest(),flush=True)
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        timer=threading.Timer(seconds,s.interrupt)
        timer.start()
        try: ans=s.solve_limited(expect_interrupt=True)
        finally: timer.cancel(); timer.join()
        print(tag,"result",ans,"conflicts",s.accum_stats()["conflicts"],flush=True)
        if ans is None: return
        if ans:
            positive=set(s.get_model())
            blue={e for e,x in f.B.items() if x in positive}
            bits="".join("0" if e in blue else "1" for e in E)
            print("lex red=1 300-bit MSB-first",f"{int(bits,2):075x}",flush=True)
            red=sum(not any(x in blue for x in ((a,b),(b,c),(c,d),(a,d)))
                    for a,b,c,d in combinations(V,4))
            paths=sum(all(x in blue for x in ((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e)))
                      for a,b,c,d,e,f,g,h in combinations(V,8))
            print("exact recount",len(blue),red,"/12650",paths,"/1081575",flush=True)
            assert (len(blue),red,paths)==(m,0,0)
            return
        proof=s.get_proof() or []
    count=ck(C,proof)
    print("PROOF-CHECKED",tag,"RUP additions",count,"proof SHA256",
          hashlib.sha256(("\n".join(proof)+"\n").encode()).hexdigest(),flush=True)

small()
tab=words()
for m,cases in [(129,[(None,52),(4,95)]),(128,[(None,35)]),(127,[(None,35)])]:
    f=Formula(N)
    f.peel(129-m)
    f.degrees(m,tab)
    for d,sec in cases: solve(f,m,d,sec)
    del f
```
