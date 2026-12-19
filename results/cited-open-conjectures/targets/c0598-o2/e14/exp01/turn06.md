```python
from itertools import combinations as pairs, product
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

@lru_cache(None)
def tables(n):
    allr=(1<<(1<<n))-1
    Y=[(allr//((1<<(1<<i))+1))<<(1<<i) for i in range(n)]
    return allr,Y

small={}
for mask in range(1024):
    A=[0]*5
    for h,(i,j) in enumerate(pairs(range(5),2)):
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

@lru_cache(12000)
def forbidden(n,p,e):
    allr,Y=tables(n); bad=0
    for r in small[e]:
        v=allr
        for i,j in enumerate(p): v &= Y[j] if r>>i&1 else ~Y[j]
        bad|=v
    return bad

class Joint:
    def __init__(self,sig):
        self.s=Solver(name="g4"); self.s.add_clause([1]); self.top=1; self.cache={}
        L=list("vxir")+[c for c,k in zip("BJYU",sig) for _ in range(k)]
        self.n=n=len(L); self.sig=sig
        L+=["O"]*(9-sig[1]); self.N=N=len(L)
        self.E=E=[[1]*N for _ in L]
        yes="vx vY xi xJ iB BU rB rJ rY rU".split()
        no="vi vr vB vJ vU xr xB xU ir iU rO".split()
        for a,b in pairs(range(N),2):
            t=L[a]+L[b]
            E[a][b]=E[b][a]=1 if t in yes else -1 if t in no else self.new()
        # O is the shared roster of *all* outside neighbors of x. Empty
        # slots are isolated, not pendant vertices. Edges within O are free.
        for o in range(n,N):
            for a in range(N):
                if a!=o and a!=1: self.add([-E[o][a],E[1][o]])
        for a in range(N):
            ls=[l for j,l in enumerate(E[a]) if j!=a]
            cap=11-ls.count(1); lits=[l for l in ls if abs(l)>1]
            if len(lits)>cap:
                f=CardEnc.atmost(lits,bound=cap,top_id=self.top)
                self.top=f.nv; self.s.append_formula(f.clauses)
        for a in range(4,N-1):
            if L[a]!=L[a+1]: continue
            eq=1
            for j in range(N):
                if j in (a,a+1):continue
                u,v=E[a][j],E[a+1][j]
                if u==v:continue
                self.add([-eq,u,-v]); eq=self.And((eq,-self.And((u,-v)),-self.And((v,-u))))
        self.all,self.y=tables(n)
        self.subs=[(p,tuple(E[i][j] for i,j in pairs(p,2))) for p in pairs(range(n),5)]
        self.W={}; self.D={}
        for d in product(*[[i for i in range(n) if E[c][i]!=-1] for c in range(3)]):
            D=tuple(sorted(d)); self.D.setdefault(D,[]).append(d)
        for D,ds in self.D.items():
            W=[]
            for z in range(3,n):
                safe=self.And(-E[z][c] for c in D)
                if safe==-1:continue
                w=self.new(); self.W[D,z]=w; self.add([-w,safe]); W.append(w)
            for d in ds:self.add([-E[c][i] for c,i in enumerate(d)]+W)
        self.stats=[0,0,0]
    def new(self):
        self.top+=1; return self.top
    def add(self,l):
        l=set(l)
        if 1 not in l and not any(-a in l for a in l):self.s.add_clause(sorted(l-{-1}))
    def And(self,l):
        l=frozenset(set(l)-{1})
        if -1 in l or any(-a in l for a in l):return -1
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
                if p[0]<a:yield p
            else:
                for b in bits(A[a]&~ban):yield from walk(p+(b,),ban|A[a]|(1<<b))
        for a in range(len(A)):
            for p in walk((a,),1<<a):
                ends=[k for k,q in enumerate(p) if q>=self.n]
                if len(ends)==1:
                    k=ends[0]
                    variants=(p[:k]+(o,)+p[k+1:] for o in range(self.n,self.N))
                else:variants=(p,)
                for q in variants:
                    self.add([(-1 if j==i+1 else 1)*E[q[i]][q[j]] for i,j in pairs(range(6),2)])
                num+=1
                if num==48:return num
        return num
    def rowdata(self,M,A):
        n,Y=self.n,self.y
        good=self.all&~(Y[3]|Y[1]); cons=[]
        for z in range(n):
            if A[z].bit_count()==11:
                cons.append((Y[z],tuple(self.E[z][j] for j in bits(A[z]) if self.E[z][j]!=1)))
                good &= ~Y[z]
        for p,ls in self.subs:
            e=sum((l in M)<<h for h,l in enumerate(ls))
            if e not in small:continue
            fact=tuple(l if l in M else -l for l in ls if abs(l)!=1)
            bad=forbidden(n,p,e); cons.append((bad,fact)); good &= ~bad
        cons.sort(key=lambda t:len(t[1]))
        return good,cons
    def round2(self,M,A):
        E,n,Y=self.E,self.n,self.y; P=(1<<n)-1
        C=[a|1<<j for j,a in enumerate(A)]
        data=None; fails=0; memo={}
        for (D,z),w in self.W.items():
            if w not in M or not any(all((1<<v)&C[c] for c,v in enumerate(d)) for d in self.D[D]):continue
            for F in product(*(bits(C[c]&P) for c in D)):
                if C[z]&~(C[F[0]]|C[F[1]]|C[F[2]]):continue
                key=(z,tuple(sorted(F)))
                if key not in memo:
                    if data is None:data=self.rowdata(M,A)
                    good,cons=data
                    rows=Y[z]&~(Y[1]|Y[3]|Y[F[0]]|Y[F[1]]|Y[F[2]])
                    if rows&good:memo[key]=None
                    else:
                        rem=rows; core=set()
                        for bad,facts in cons:
                            if rem&bad:
                                rem &= ~bad; core.update(facts)
                                if not rem:break
                        assert not rem
                        opts=[self.And([E[z][q]]+[-E[c][q] for c in F]) for q in range(self.N)]
                        memo[key]=[-l for l in core]+opts
                if memo[key] is not None:
                    self.add([-w]+[-E[a][b] for a,b in zip(D,F)]+memo[key]); fails+=1
                    break
        return fails
    def run(self,end):
        while monotonic()<end:
            self.s.conf_budget(1800); ok=self.s.solve_limited()
            if ok is None:continue
            if not ok:return "U"
            M=set(self.s.get_model())
            A=[sum(1<<j for j,l in enumerate(row) if i!=j and l in M) for i,row in enumerate(self.E)]
            self.stats[0]+=1
            P=(1<<self.n)-1
            cuts=self.pathcuts([a&P for a in A[:self.n]])
            if cuts:self.stats[1]+=cuts;continue
            fails=self.round2(M,A)
            if fails:self.stats[2]+=fails;continue
            cuts=self.pathcuts(A)
            if cuts:self.stats[1]+=cuts;continue
            return "S"
        return "?"

# Precisely the S2 and ?2 signatures from turn 5.
raw="""2330 2331 2340 2430 3330 2332 2341 2350 2431 2530 3331 3340 3430
2333 2351 2432 2450 2630
2260 2440 3250 4240 4330 5230 5320
2252 2261 2270 2342 2360 2441 2531 2540 3242 3251 3260 3332 3341 3350
3431 3440 3530 3620 4232 4241 4250 4331 4340 4421 4430 4520 5231 5240
5321 5330 5420 6230 6320 7220"""
sigs=sorted({tuple(map(int,t)) for t in raw.split()},key=lambda s:(sum(s),s))
assert len(sigs)==59
st=monotonic(); ans=[]
for sig in sigs:
    p=Joint(sig)
    try: result=p.run(min(st+279,monotonic()+4.3))
    finally:p.s.delete()
    ans.append((sig,result))
    if monotonic()-st>279:break
print("Shared x-roster projection of two rounds; non-x rows still relaxed.")
print("Counts:",Counter((sum(s),v) for s,v in ans))
for v in "US?":
    print(v," ".join("".join(map(str,s)) for s,t in ans if t==v))
print("unattempted",sigs[len(ans):],"elapsed",round(monotonic()-st,2))
```
