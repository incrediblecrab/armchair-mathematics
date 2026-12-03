```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def extend(A,t):
    return tuple(z|(((t>>i)&1)<<len(A)) for i,z in enumerate(A))+(t,)

def sig(A,I):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(comb(I,2)))

bad={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]):
        E[i]|=1<<j; E[j]|=1<<i
    bad.setdefault(sig(E,range(5)),set()).add(E[5])

@lru_cache(None)
def col(n,j):
    b=1<<j
    return (((1<<(1<<n))-1)//((1<<(2*b))-1))*(((1<<b)-1)<<b)

@lru_cache(None)
def forbid(n,I,s):
    F=(1<<(1<<n))-1
    U=0
    for z in bad.get(s,()):
        v=F
        for j,i in enumerate(I):
            c=col(n,i)
            v &= c if z>>j&1 else ~c
        U|=v
    return U

def options(A):
    n=len(A); G=(1<<(1<<n))-1
    for I in comb(range(n),5):
        G &= ~forbid(n,I,sig(A,I))
    return G

root=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
anchors={(0,1,3):6,(0,3,6):7}
cases=[(a,b,extend(extend(root,a),b))
       for a in bits(options(root)) if not a&11
       for b in bits(options(extend(root,a))) if not b&73]
assert len(cases)==40

class Frame:
    def __init__(self,A):
        self.A=A; self.n=n=len(A); self.H=(1<<n)-1; self.G=options(A)
        self.B=B=tuple(a|1<<v for v,a in enumerate(A))
        self.avoid={0:self.G}; self.cover={0:0}; self.dests={}; self.needs={}
        self.Cs=list(cwr(range(n),3))
        for C in self.Cs:
            cm=sum(1<<i for i in set(C))
            if cm not in self.avoid:
                p=self.G; cover=0
                for c in set(C): p&=~col(n,c); cover|=B[c]
                self.avoid[cm]=p; self.cover[cm]=cover
    def proj(self,X):
        return X if self.n==8 else (X&((1<<256)-1))|(X>>256)
    def dest(self,C):
        if C not in self.dests:
            ds={sum(1<<i for i in set(D)) for D in product(*(bits(self.B[c]) for c in C))}
            self.dests[C]=[d for d in ds if d.bit_count()==3 or not any(d!=e and d&e==d for e in ds)]
        return self.dests[C]
    def req(self,C,r):
        key=(C,r)
        if key not in self.needs:
            R={self.proj(self.avoid[d]&col(self.n,r)) for d in self.dest(C)
               if self.B[r]&~self.cover[d]==0}
            L=[]
            for z in sorted(R,key=int.bit_count):
                if not any(w&z==w for w in L): L.append(z)
            self.needs[key]=L
        return self.needs[key]
    def obligations(self):
        n=self.n; B=self.B; A=self.A
        for i,j in permutations(range(n),2):
            if not A[i]&~B[j]:
                yield self.proj(self.G&col(n,i)&~col(n,j))
        for C in comb(range(n),3):
            cm=sum(1<<i for i in C)
            if self.cover[cm]==self.H: yield self.proj(self.avoid[cm])
        for C,r in anchors.items(): yield from self.req(C,r)
        remaining=self.H
        while remaining:
            cc=remaining&-remaining
            while True:
                u=cc
                for i in bits(cc): u|=B[i]
                if u==cc: break
                cc=u
            if cc!=self.H:
                adj=0
                for i in bits(cc): adj|=col(n,i)
                yield self.proj(adj&self.G)
            remaining^=cc

class Test:
    def __init__(self,A):
        self.root=F=Frame(A); self.G=F.G; self.types=tuple(bits(F.G))
        self.child={t:Frame(extend(A,t)) for t in self.types}
        self.s=Cadical195(); self.top=0
        self.x={t:self.fresh() for t in self.types}
        self.ors={}; self.learned=set(); self.stats=Counter()
        self.graph=[0]*(8+256)
        for i in range(8): self.graph[i]=A[i]
        for t in self.types:
            f=self.child[t]
            for i in bits(t): self.graph[i]|=1<<(8+t)
            self.graph[8+t]=t
            support=f.proj(f.G)
            for u in self.types:
                if support>>u&1:
                    if f.G>>(256+u)&1: self.graph[8+t]|=1<<(8+u)
                elif u<t: self.s.add_clause([-self.x[t],-self.x[u]])
        for i in bits(255|(self.G<<8)):
            assert all((self.graph[j]>>i)&1 for j in bits(self.graph[i]))
        for tag,f in [(None,F),*self.child.items()]:
            sets=[]
            for z in sorted(set(f.obligations()),key=int.bit_count):
                if not any(w&z==w for w in sets): sets.append(z)
            for z in sets:
                self.s.add_clause(([] if tag is None else [-self.x[tag]])+[self.occ(z)])
        self.tot=ITotalizer(lits=list(self.x.values()),ubound=16,top_id=self.top)
        self.top=self.tot.top_id
        for L in self.tot.cnf.clauses: self.s.add_clause(L)
    def fresh(self): self.top+=1; return self.top
    def occ(self,z):
        if z not in self.ors:
            L=[self.x[t] for t in bits(z)]
            if len(L)==1: v=L[0]
            else:
                v=self.fresh(); self.s.add_clause([-v,*L])
            self.ors[z]=v
        return self.ors[z]
    def cut(self,guard,pos,T,kind):
        neg=tuple(sorted(set(guard)))
        assert all((T>>i)&1 for i in neg) and not pos&T
        key=(neg,pos)
        assert key not in self.learned
        self.learned.add(key); self.stats[kind]+=1
        self.s.add_clause([-self.x[t] for t in neg]+[self.occ(pos)])
    def separate_diameter(self,T):
        active=255|(T<<8)
        for i in bits(active):
            ball=1<<i
            for _ in range(4):
                z=ball
                for v in bits(ball): z|=self.graph[v]
                ball=z&active
            missing=active&~ball
            if missing:
                j=next(bits(missing))
                # Every path of length <=4 in any real graph projects to a
                # walk here. Its first unselected type must be within one
                # step of a currently reachable vertex at distance <=3.
                near=1<<i
                for _ in range(3):
                    z=near
                    for v in bits(near): z|=self.graph[v]
                    near=z&active
                boundary=0
                for v in bits(near): boundary|=self.graph[v]
                self.cut([k-8 for k in (i,j) if k>=8],(boundary>>8)&~T,T,"diameter")
                return True
        return False

    def missing(self,C,r,frame,T):
        return next((z for z in frame.req(C,r) if not z&T),None)

    def separate_openings(self,T):
        root=self.root
        # Tie each original opening to ONE safe start across one-vertex
        # extensions. For a core start r, even a single present exterior
        # vertex can enable a trapping cop move; its type guards the cut.
        for C in root.Cs:
            cm=sum(1<<i for i in set(C))
            cand=root.avoid[cm]; pos=cand&~T; guards=set()
            for r in bits(root.H&~root.cover[cm]):
                z=self.missing(C,r,root,T)
                if z is None:
                    for t in bits(T):
                        z=self.missing(C,r,self.child[t],T)
                        if z is not None:
                            guards.add(t); break
                if z is None: break
                pos|=z
            else:
                for t in bits(cand&T):
                    z=self.missing(C,8,self.child[t],T)
                    if z is None: break
                    pos|=z
                else:
                    self.cut(guards,pos,T,"core_opening"); return True
        for t in bits(T):
            f=self.child[t]
            for C in f.Cs:
                if C[-1]!=8: continue
                cm=sum(1<<i for i in set(C))
                pos=f.proj(f.avoid[cm])
                if pos&T: continue
                for r in bits(f.H&~f.cover[cm]):
                    z=self.missing(C,r,f,T)
                    if z is None: break
                    pos|=z
                else:
                    self.cut([t],pos,T,"new_opening"); return True
        return False

    def solve(self,k,stop):
        ass=[] if k is None else [-self.tot.rhs[k]]
        while time.monotonic()<stop:
            self.s.conf_budget(600); ok=self.s.solve_limited(assumptions=ass)
            self.stats["SAT calls"]+=1
            if ok is None: continue
            if not ok: return False,None
            M=self.s.get_model(); T=sum(1<<t for t,v in self.x.items() if M[v-1]>0)
            if k is not None: assert T.bit_count()<=k
            if self.separate_diameter(T): continue
            if self.separate_openings(T): continue
            return True,tuple(bits(T))
        return None,None
    def close(self):
        self.tot.delete(); self.s.delete()

start=time.monotonic(); results=[]; totals=Counter(); samples={}
for i,(a,b,A) in enumerate(cases):
    q=Test(A)
    try:
        cap=min(start+272,time.monotonic()+max(2,(263-time.monotonic()+start)/(len(cases)-i)))
        ok,w=q.solve(None,cap)
        if ok is False: status="UNSAT at all orders"
        elif ok is None: status="bounded"
        else:
            lo=0; hi=min(17,len(w)); best=w
            while lo<hi:
                m=(lo+hi)//2
                sat,w=q.solve(m,cap)
                if sat is None: break
                if sat: hi=min(m,len(w)); best=w
                else: lo=m+1
            status=("min " if lo==hi==len(best) else "at least ")+str(lo)
            if status not in samples: samples[status]=(a,b,best)
        totals.update(q.stats); results.append((a,b,status))
        if (i+1)%5==0:
            print("processed",i+1,"seconds",round(time.monotonic()-start,1),
                  "counts",dict(Counter(z for _,_,z in results)),flush=True)
    finally: q.close()
    if time.monotonic()>start+272: break
print("relaxation results",results,"cut statistics",dict(totals),flush=True)
print("sample occupied types by category (not graphs)",samples,flush=True)
```
