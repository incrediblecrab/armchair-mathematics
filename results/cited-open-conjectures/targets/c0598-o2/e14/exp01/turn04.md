```python
from itertools import combinations as comb, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

def bits(x):
    while x:
        h=x&-x; yield h.bit_length()-1; x^=h

@lru_cache(None)
def tables(n):
    m=1<<n
    allrows=(1<<m)-1
    yes=[(allrows//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    small={}
    pairs=list(comb(range(5),2))
    for e in range(1024):
        A=[0]*5
        for h,(i,j) in enumerate(pairs):
            if (e>>h)&1: A[i]|=1<<j; A[j]|=1<<i
        ans=[]
        for row in range(1,32):
            if row.bit_count()+e.bit_count()!=5: continue
            B=[z|(((row>>i)&1)<<5) for i,z in enumerate(A)]+[row]
            if sorted(a.bit_count() for a in B)!=[1,1,2,2,2,2]: continue
            seen=1
            for _ in range(5): seen |= sum(0 for _ in ()) | __import__('functools').reduce(int.__or__,(B[i] for i in bits(seen)),0)
            if seen==63: ans.append(row)
        if ans: small[e]=ans
    return allrows,yes,small

class Search:
    def __init__(self,sig):
        self.s=Solver(name="g4"); self.s.add_clause([1]); self.top=1; self.cache={}
        L=list("vxir")+[c for c,k in zip("BJYU",sig) for _ in range(k)]
        self.n=n=len(L); self.E=E=[[1]*n for _ in L]; self.sig=sig
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU".split()
        for a,b in comb(range(n),2):
            t=L[a]+L[b]
            E[a][b]=E[b][a]=1 if t in yes else -1 if t in no else self.new()
        self.all,self.y,self.small=tables(n)
        self.subs=[(p,tuple(E[i][j] for i,j in comb(p,2))) for p in comb(range(n),5)]
        for a in range(n):
            col=[l for j,l in enumerate(E[a]) if j!=a]
            cap=11-col.count(1); lits=[l for l in col if abs(l)>1]
            if len(lits)>cap:
                f=CardEnc.atmost(lits,bound=cap,top_id=self.top); self.top=f.nv; self.s.append_formula(f.clauses)
        for a in range(4,n-1):
            if L[a]!=L[a+1]: continue
            eq=1
            for j in range(n):
                if j in (a,a+1): continue
                u,v=E[a][j],E[a+1][j]
                if u==v: continue
                self.add([-eq,u,-v]); eq=self.And((eq,-self.And((u,-v)),-self.And((v,-u))))
        self.W={}; self.D={}
        for d in product(*[[i for i,l in enumerate(E[c]) if l!=-1] for c in range(3)]):
            D=tuple(sorted(d)); self.D.setdefault(D,[]).append(d)
        for D,ds in self.D.items():
            W=[]
            for z in range(3,n):
                safe=self.And(-E[z][c] for c in D)
                if safe==-1: continue
                w=self.new(); self.W[D,z]=w; self.add([-w,safe]); W.append(w)
            for d in ds: self.add([-E[c][i] for c,i in enumerate(d)]+W)
        self.iter=0; self.pathct=0; self.winclauses=0
    def new(self):
        self.top+=1; return self.top
    def add(self,l):
        l=set(l)
        if 1 not in l and not any(-a in l for a in l): self.s.add_clause(sorted(l-{-1}))
    def And(self,l):
        l=frozenset(set(l)-{1})
        if -1 in l or any(-a in l for a in l): return -1
        if not l:return 1
        if len(l)==1:return next(iter(l))
        if l not in self.cache:
            w=self.new()
            for a in l:self.add([-w,a])
            self.add([w]+[-a for a in l]); self.cache[l]=w
        return self.cache[l]
    def pathcuts(self,A):
        E=self.E; num=0
        def walk(p,ban):
            a=p[-1]
            if len(p)==6:
                if p[0]<a: yield p
            else:
                for b in bits(A[a]&~ban): yield from walk(p+(b,),ban|A[a]|(1<<b))
        for a in range(self.n):
            for p in walk((a,),1<<a):
                self.add([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in comb(range(6),2)])
                num+=1
                if num==48: return num
        return num
    def rowdata(self,M,A):
        allr,Y,n=self.all,self.y,self.n
        good=allr&~Y[3]; cons=[]
        for z,az in enumerate(A):
            if az.bit_count()==11:
                cons.append((Y[z],tuple(self.E[z][j] for j in bits(az) if self.E[z][j]!=1)))
                good &= ~Y[z]
        for p,ls in self.subs:
            e=sum((l in M)<<h for h,l in enumerate(ls))
            rows=self.small.get(e)
            if not rows:continue
            fact=tuple(l if l in M else -l for l in ls if abs(l)!=1)
            bad=0
            for r in rows:
                t=allr
                for j,q in enumerate(p): t &= Y[q] if r>>j&1 else ~Y[q]
                bad |= t
            cons.append((bad,fact)); good &= ~bad
        return good,cons
    def round2(self,M,A):
        E,n,Y=self.E,self.n,self.y
        C=[a|1<<j for j,a in enumerate(A)]
        good,cons=self.rowdata(M,A)
        failures=0; queried={}
        for (D,z),w in self.W.items():
            if w not in M or not any(all((1<<v)&C[c] for c,v in enumerate(d)) for d in self.D[D]):continue
            for F in product(*(bits(C[c]) for c in D)):
                if C[z]&~(C[F[0]]|C[F[1]]|C[F[2]]): continue
                key=(z,tuple(sorted(F)))
                if key not in queried:
                    rows=Y[z]&~(Y[3]|Y[F[0]]|Y[F[1]]|Y[F[2]])
                    if rows&good:
                        queried[key]=None
                    else:
                        remain=rows; core=set()
                        for bad,facts in sorted(cons,key=lambda t:len(t[1])):
                            if remain&bad:
                                remain &= ~bad; core.update(facts)
                                if not remain:break
                        assert not remain
                        inside=[self.And([E[z][q]]+[-E[c][q] for c in F]) for q in range(n)]
                        queried[key]=[-l for l in core]+inside
                cond=queried[key]
                if cond is None:continue
                self.add([-w]+[-E[a][b] for a,b in zip(D,F)]+cond)
                failures+=1
                break
        return failures
    def run(self,end):
        while monotonic()<end:
            self.s.conf_budget(2500); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok:return "U"
            M=set(self.s.get_model()); self.iter+=1
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(self.E)]
            pc=self.pathcuts(A); self.pathct+=pc
            if pc:continue
            hits=self.round2(M,A); self.winclauses+=hits
            if not hits:return "S"
        return "?"

ss=[(b,j,y,u) for b in range(2,10) for j in range(1,10) for y in range(1,10)
    for u in range(8) if b+j+y+u<=11]
run="UUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUSSSSSSSSSSSSSSSSSSSSSUUUUUUSSSSSSSSSSSSSSSUUUUUSSSSSSSSSSUUUUSSSSSSUUUSSSUUSUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUUSSSSSSSSSSSSSSSUUUUUSSSSSSSSSSUUUUSSSSSSUUUSSSUUSUUUUUUUUUUUUUUUUUUUUUUUUUUUSSSSSSSSSSUUUUSSSSSSUUUSSSUUSUUUUUUUUUUUUUUUUUUUUSSSSSSUUUSSSUUSUUUUUUUUUUUUUUSSSUUSUUUUUUUUUSUUUUUU"
assert len(run)==len(ss)==330
remaining=[s for s,a in zip(ss,run) if a=="S"]
assert len(remaining)==126
# This is a necessary projection: an arbitrary individually realizable outside
# row per second move, before imposing coexistence on one shared extension.
st=monotonic(); out=[]
for sig in remaining:
    P=Search(sig)
    try: ac=P.run(min(st+281,monotonic()+1.95))
    finally:P.s.delete()
    out.append(ac)
    if monotonic()-st>281:break
print("Among 126 one-round-feasible signatures, two-round independent-row projection:")
print("statuses in filtered order",''.join(out))
print("counts",Counter(out),"elapsed",round(monotonic()-st,2))
print("two-round feasible:",[s for s,a in zip(remaining,out) if a=="S"])
print("unknown:",[s for s,a in zip(remaining,out) if a=="?"]+remaining[len(out):])
```
