```python
from itertools import combinations as cb, product
from functools import lru_cache, reduce
from collections import Counter
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc

def bits(m):
    while m:
        h=m&-m
        yield h.bit_length()-1
        m^=h

small={}
for mask in range(1024):
    A=[0]*5
    for h,(i,j) in enumerate(cb(range(5),2)):
        if mask>>h&1: A[i]|=1<<j; A[j]|=1<<i
    rows=[]
    for r in range(1,32):
        if r.bit_count()+mask.bit_count()!=5: continue
        M=[a|((r>>i&1)<<5) for i,a in enumerate(A)]+[r]
        if sorted(a.bit_count() for a in M)!=[1,1,2,2,2,2]: continue
        seen=1
        for _ in range(5): seen|=reduce(int.__or__,(M[i] for i in bits(seen)),0)
        if seen==63: rows.append(r)
    if rows: small[mask]=rows

@lru_cache(None)
def tables(n):
    allr=(1<<(1<<n))-1
    Y=[(allr//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    return allr,Y

@lru_cache(12000)
def forbidden(n,p,e):
    allr,Y=tables(n); bad=0
    for r in small[e]:
        v=allr
        for i,j in enumerate(p): v &= Y[j] if r>>i&1 else ~Y[j]
        bad|=v
    return bad

class S:
    def __init__(self,sig):
        self.s=Solver(name="g4"); self.s.add_clause([1]); self.top=1; self.cache={}
        L=list("vxir")+[c for c,k in zip("BJYU",sig) for _ in range(k)]
        self.n=n=len(L); self.E=E=[[1]*n for _ in L]; self.sig=sig
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU".split()
        for a,b in cb(range(n),2):
            t=L[a]+L[b]
            E[a][b]=E[b][a]=1 if t in yes else -1 if t in no else self.new()
        self.all,self.y=tables(n)
        self.subs=[(p,tuple(E[i][j] for i,j in cb(p,2))) for p in cb(range(n),5)]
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
                self.add([(-1 if j==i+1 else 1)*E[p[i]][p[j]] for i,j in cb(range(6),2)])
                num+=1
                if num==48: return num
        return num
    def rowdata(self,M,A):
        n,Y=self.n,self.y
        good=self.all&~Y[3]; cons=[]
        for z,az in enumerate(A):
            if az.bit_count()==11:
                cons.append((Y[z],tuple(self.E[z][j] for j in bits(az) if self.E[z][j]!=1)))
                good &= ~Y[z]
        for p,ls in self.subs:
            e=sum((l in M)<<h for h,l in enumerate(ls))
            if e not in small:continue
            fact=tuple(l if l in M else -l for l in ls if abs(l)!=1)
            bad=forbidden(n,p,e); cons.append((bad,fact)); good &= ~bad
        cons.sort(key=lambda t:len(t[1]))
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
                        for bad,facts in cons:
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
        root=False
        while monotonic()<end:
            self.s.conf_budget(1800); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok:return "U2" if root else "U1"
            M=set(self.s.get_model())
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(self.E)]
            if self.pathcuts(A):continue
            root=True
            if not self.round2(M,A):return "S2"
        return "?2" if root else "?1"

ss=[(b,j,y,u) for b in range(2,10) for j in range(1,10) for y in range(1,10)
    for u in range(8) if b+j+y+u<=11]
assert len(ss)==330
st=monotonic(); out=[]
for sig in sorted(ss,key=lambda s:(sum(s),s)):
    P=S(sig)
    try: ac=P.run(min(st+279,monotonic()+1.20))
    finally:P.s.delete()
    out.append((sig,ac))
    if monotonic()-st>279:break
print("Independent-row necessary projection (S2 is not a shared extension).")
print("counts:",sorted(Counter((sum(s),a) for s,a in out).items()))
print("S2:",[s for s,a in out if a=="S2"])
print("unknown:",[s for s,a in out if a.startswith("?")])
print("unattempted:",len(ss)-len(out),"elapsed",round(monotonic()-st,2))
```
