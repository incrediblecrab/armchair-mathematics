```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import Counter
import time
from pysat.solvers import Solver
from pysat.card import CardEnc

# All outside neighbors of x must occur in the same explicitly realized slots.
# For an outside vertex missing x, still grant independent, uncharged escape.
# UNSAT here rules out a common realization even at the two-round horizon.
def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m-=t

pairs=list(combinations(range(5),2))
F={}
for p in permutations(range(6)):
    if p[0]>p[-1]:continue
    e={tuple(sorted(q)) for q in zip(p,p[1:])}
    g=sum(1<<j for j,q in enumerate(pairs) if q in e)
    F.setdefault(g,set()).add(sum(1<<j for j in range(5) if (j,5) in e))

@lru_cache(None)
def tables(n):
    C=list(combinations_with_replacement(range(n),3))
    ix={c:k for k,c in enumerate(C)}
    perm=[tuple(sorted(set(permutations(c)))) for c in C]
    dom=sum(1<<m for m in range(1,1<<n) if not m&10 and m.bit_count()<=10)
    col=[((1<<(1<<n))-1)//((1<<(1<<j))+1)<<(1<<j) for j in range(n)]
    db=[dom&~(col[a]|col[b]|col[c]) for a,b,c in C]
    five=[]
    for T in combinations(range(n),5):
        d={}
        for t in range(1,32):
            if t.bit_count()>2:continue
            f=dom
            for j,p in enumerate(T):f &= col[p] if t>>j&1 else ~col[p]
            d[t]=f
        five.append((T,d))
    return C,ix,perm,col,db,five

def paths(A,vs,lim=64):
    out=[]
    def visit(P,allow):
        for j in bits(A[P[-1]]&allow):
            if len(P)==5:
                if P[0]<j:
                    out.append(P+(j,))
                    if len(out)==lim:return True
            elif visit(P+(j,),allow&~(A[P[-1]]|1<<j)):return True
    for j in bits(vs):
        if visit((j,),vs^(1<<j)):break
    return out

class Test:
    def var(self):
        self.top+=1
        return self.top
    def add(self,*c):
        if 1 not in c:self.s.add_clause(sorted(set(c)-{-1}))
    def mv(self,p,q):return 1 if p==q else self.E[p][q]
    def __init__(self,sig):
        self.s=Solver(name="g4");self.top=1;self.s.add_clause([1])
        self.n=n=4+sum(sig)
        self.C,self.ix,self.perm,self.col,self.db,fives=tables(n)
        B,J,Y,U=[list(range(4+sum(sig[:a]),4+sum(sig[:a+1]))) for a in range(4)]
        self.nn=nn=n+8-len(J)
        Z=list(range(n,nn))
        self.E=E=[[0]*nn for _ in range(nn)]
        def fix(p,q,val):E[p][q]=E[q][p]=1 if val else -1
        for p in range(nn):fix(p,p,False)
        for p,q in combinations(range(4),2):fix(p,q,(p,q) in ((0,1),(1,2)))
        for p in range(4,n):
            fix(3,p,True);fix(0,p,p in Y)
            if p not in Y:fix(1,p,p in J)
            if p in B+U:fix(2,p,p in B)
        for p,q in product(B,U):fix(p,q,True)
        for p in (1,2,B[0]):fix(p,Y[0],False)
        for z in Z:fix(3,z,False)
        for p,q in combinations(range(nn),2):
            if not E[p][q]:E[p][q]=E[q][p]=self.var()
        for row in E:
            vs=[e for e in row if e>1];cap=10-row.count(1)
            if len(vs)>cap:
                enc=CardEnc.atmost(vs,bound=cap,top_id=self.top)
                self.top=max(self.top,enc.nv);self.s.append_formula(enc.clauses)
        for z in Z:
            for j in range(nn):self.add(-E[z][j],E[z][1])
        for group in (B[1:],J,Y[1:],U,Z):
            for p,q in zip(group,group[1:]):
                pre=1
                order=(list(range(n)) if group is not Z else [1]+[i for i in range(nn) if i!=1])
                for z in order:
                    if z in (p,q) or E[p][z]==E[q][z]:continue
                    a,h=E[p][z],E[q][z];self.add(-pre,-a,h)
                    t=self.var();self.add(-pre,a,h,t);self.add(-pre,-a,-h,t);pre=t
        self.fives=[]
        for T,tbl in fives:
            pp=[(a,b,E[a][b]) for a,b in combinations(T,2)]
            fixed=sum((e==1)<<k for k,(a,b,e) in enumerate(pp))
            free=tuple((a,b,e,1<<k) for k,(a,b,e) in enumerate(pp) if e>1)
            variable=sum(t for a,b,e,t in free)
            forms={g:reduce(or_,(tbl[r] for r in rr),0) for g,rr in F.items() if g&~variable==fixed}
            if forms:self.fives.append((fixed,free,forms))
        self.first={};self.targets={};self.links=set();self.cores=set();self.gates={}
        for d in product(*(tuple(q for q in range(n) if self.mv(p,q)!=-1) for p in range(3))):
            i=self.ix[tuple(sorted(d))]
            if i not in self.first:
                choices={}
                for w in range(3,n):
                    near=[self.mv(p,w) for p in d]
                    if 1 in near:continue
                    g=choices[w]=self.var()
                    for e in near:self.add(-g,-e)
                self.first[i]=choices
            self.add(*(-self.mv(p,q) for p,q in enumerate(d)),*self.first[i].values())
        self.count=Counter()
    def target(self,t,w):
        k=t,w
        if k not in self.targets:
            out=self.var() if self.db[t]&self.col[w] else -1
            h=self.var()
            opts=[out]
            for j in range(self.nn):
                c={self.mv(w,j)}|{-self.mv(p,j) for p in self.C[t]}
                if -1 in c:continue
                cc=tuple(sorted(c-{1}))
                if cc not in self.gates:
                    g=self.gates[cc]=self.var()
                    for e in cc:self.add(-g,e)
                opts.append(self.gates[cc])
            self.add(-h,*opts);self.targets[k]=h,out
        return self.targets[k]
    def refine(self,A,M):
        n=self.n;C=self.C
        N=[a|1<<j for j,a in enumerate(A)]
        rules=[]
        for j in range(n):
            if A[j].bit_count()==10:
                rules.append((tuple(self.E[j][p] for p in bits(A[j]) if self.E[j][p]>1),self.col[j]))
        for fixed,free,forms in self.fives:
            pat=fixed+sum(t for a,b,e,t in free if A[a]>>b&1)
            f=forms.get(pat,0)
            if f:rules.append((tuple(e if pat&t else -e for a,b,e,t in free),f))
        rules.sort(key=lambda t:len(t[0]))
        blocked=reduce(or_,(f for c,f in rules),0)
        fail=[[] for j in range(n)]
        for t,(a,b,c) in enumerate(C):
            dom=N[a]|N[b]|N[c];avail=self.db[t]&~blocked
            for w in range(3,n):
                if not(N[w]&~dom or self.col[w]&avail):fail[w].append(t)
        count=0
        for d,opts in self.first.items():
            if not any(all(N[p]>>q&1 for p,q in enumerate(ds)) for ds in self.perm[d]):continue
            for w,g in opts.items():
                if g not in M:continue
                for t in fail[w]:
                    ds=next((ds for ds in self.perm[t] if all(N[p]>>q&1 for p,q in zip(C[d],ds))),None)
                    if ds is None:continue
                    h,z=self.target(t,w)
                    move=tuple(sorted({self.mv(p,q) for p,q in zip(C[d],ds)}-{1}))
                    if (g,h,move) not in self.links:
                        self.links.add((g,h,move));self.add(-g,h,*(-e for e in move))
                    if z!=-1:
                        rem=self.db[t]&self.col[w];used=[]
                        for cl,f in rules:
                            if rem&f:
                                used.append((rem,cl,f));rem &= ~f
                                if not rem:break
                        assert not rem
                        rem=self.db[t]&self.col[w];reason=set()
                        for before,cl,f in reversed(used):
                            if rem&before:reason.update(cl);rem &= ~f
                        assert not rem
                        cc=tuple(sorted(reason))
                        if (z,cc) not in self.cores:
                            self.cores.add((z,cc));self.add(-z,*(-e for e in cc))
                    count+=1
                    break
        return count
    def solve(self,deadline):
        while time.monotonic()<deadline:
            self.s.conf_budget(18000)
            sat=self.s.solve_limited()
            if sat is None:continue
            if not sat:return "UNSAT",None
            M={e for e in self.s.get_model() if e>0}
            A=[sum(1<<j for j,e in enumerate(row) if e in M) for row in self.E]
            self.count["models"]+=1
            base=(1<<self.n)-1
            pp=paths(A,base)
            if not pp:
                # A cut involving just one outside slot applies equally to every slot.
                for z in range(self.n,self.nn):
                    if A[z]:pp.extend(paths(A,base|1<<z,16))
            if not pp:
                if self.refine(A,M):
                    self.count["refinements"]+=1;continue
                pp=paths(A,(1<<self.nn)-1)
                if not pp:return "SAT",A
            for P in pp:
                out=[z for z in P if z>=self.n]
                transforms=([tuple(z2 if p==out[0] else p for p in P) for z2 in range(self.n,self.nn)]
                            if len(out)==1 else [P])
                for T in transforms:
                    self.count["pathcuts"]+=1
                    self.add(*(-self.E[a][b] if j==i+1 else self.E[a][b]
                               for i,a in enumerate(T) for j,b in enumerate(T) if i<j))
        return "UNKNOWN",None

S=sorted((s for s in product(range(2,7),range(3,7),range(3,7),range(5))
          if sum(s)<=10),key=lambda s:(sum(s),s))
assert len(S)==15
start=time.monotonic()
for sig in S:
    if time.monotonic()-start>235:break
    p=Test(sig)
    result,A=p.solve(min(start+245,time.monotonic()+14))
    print(sig,result,dict(p.count),len(p.links),len(p.cores),A,flush=True)
    p.s.delete()
print("seconds",round(time.monotonic()-start,1))
```
