```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Strengthening: once the unique vacancy is spent, every residual board
# is extremal for ITS OWN shorter staircase. Each of its absent cells
# must therefore have a completion witness on that board. At 210 this
# holds at every node, not just at the root. No degree/template assumptions
# are needed when checking whether a one-vacancy saturated board exists.

class Board:
    def __init__(self,n,e):
        self.n=n
        self.onehole=e==211
        self.v=range(1,n+1)
        self.P=IDPool()
        self.F=self.P.id()
        self.C=[[-self.F]]
        self.B={ij:self.P.id() for ij in combinations(self.v,2)}
        self.cache={}
        self.slots={}
        self.tree(self.B,'',self.F)

    def OR(self,*ls):
        f=self.F
        xs=tuple(sorted(set(x for x in ls if x!=f)))
        if not xs: return f
        if -f in xs or any(-x in xs for x in xs): return -f
        if len(xs)==1: return xs[0]
        if xs in self.cache:return self.cache[xs]
        x=self.P.id()
        self.C.append([-x,*xs])
        self.C.extend([[x,-a] for a in xs])
        self.cache[xs]=x
        return x

    def AND(self,*ls): return -self.OR(*(-a for a in ls))

    def am(self,X,k):
        if len(X)>k:
            self.C.extend(CardEnc.atmost(X,bound=k,vpool=self.P).clauses)

    def lines(self,A,col,desc):
        G={}
        for ij in A:G.setdefault(ij[int(col)],[]).append(ij)
        return [(v,sorted(G[v],reverse=desc)) for v in sorted(G)]

    def sweep(self,A,col,desc):
        B={}
        for _,line in self.lines(A,col,desc):
            z=self.F
            for ij in line:B[ij],z=z,self.OR(z,A[ij])
        return B

    def tree(self,A,w,spent):
        d=len(w)
        if d==4:
            self.C.extend([[-x] for x in A.values()])
            if self.onehole:self.C.append([spent])
            return
        k=5-d
        dirs=[(w.count('O')+r)%2==0 for r in range(k-1)]
        # Down in a column or left in a row, irrespective of how much
        # of the other endpoint has already been removed.
        pr=[dict.fromkeys(A,-self.F)]
        po=[None]*(k-1)+[dict.fromkeys(A,-self.F)]
        for r,col in enumerate(dirs):
            pr.append(self.sweep({ij:self.AND(b,pr[r][ij]) for ij,b in A.items()},
                                 col,not col))
        for r in reversed(range(k-1)):
            col=dirs[r]
            po[r]=self.sweep({ij:self.AND(b,po[r+1][ij]) for ij,b in A.items()},
                             col,col)
        full=(-self.F if not w or not self.onehole else spent)
        for ij,b in A.items():
            W=[self.AND(pr[r][ij],po[r][ij]) for r in range(k)]
            self.C.append([-b,-W[k//2]])
            self.C.append([-full,b,*W])
        for h in 'OI':
            col=dirs[0] if h=='O' else dirs[-1]
            desc=(not col) if h=='O' else col
            N={};T={}
            for v,line in self.lines(A,col,desc):
                z=self.F
                for j,ij in enumerate(line):
                    if j:N[ij]=self.AND(A[ij],z)
                    z=self.OR(z,A[ij])
                T[v]=z
            assert len(T)==self.n-d-1
            self.slots[w+h]=T
            miss=[-x for x in T.values()]
            if self.onehole:
                self.am(miss+([] if not w else [spent]),1)
                new=self.OR(spent,*miss)
            else:
                self.C.extend([[x] for x in T.values()])
                new=self.F
            self.tree(N,w+h,new)

    def holes(self):
        return {(r,v):x for r in range(1,5) for v,x in self.slots['O'*r].items()}

    def ramsey(self,e):
        ds=[]
        cap=425-2*e
        for i in self.v:
            X=[x for ij,x in self.B.items() if i in ij]
            E=[self.P.id() for _ in range(cap)]
            Y=X+[-z for z in E]
            k=7+cap
            self.am(Y,k);self.am([-y for y in Y],len(Y)-k)
            self.C.extend([[-b,a] for a,b in zip(E,E[1:])])
            ds+=E
        self.am(ds,cap)
        self.C.extend([[self.B[ij] for ij in combinations(Q,2)] for Q in combinations(self.v,5)])

    def template(self,seq):
        M=Counter(seq+(16,17,18,19))
        Y={(i,t):self.P.id() for i in self.v for t in M}
        for i in self.v:
            X=[Y[i,t] for t in M];self.C.append(X);self.am(X,1)
        for t,k in M.items():
            X=[Y[i,t] for i in self.v]
            self.am(X,k);self.am([-x for x in X],self.n-k)
        Z={(i,h):self.OR(*(Y[i,t] for t in M if t<16 and t>>h&1))
           for i in self.v for h in range(4)}
        for (i,j),b in self.B.items():
            for a,c in ((i,j),(j,i)):
                for h in range(4):
                    z=Y[a,16+h];u=Z[c,h]
                    self.C.extend([[-z,-u,b],[-z,u,-b]])
            for h in range(4):self.C.append([-Y[i,1<<h],-Y[j,1<<h],b])

    def audit(self,model):
        pos=set(model)
        R={ij for ij,b in self.B.items() if b not in pos}
        blocked=set();A=0
        for a,b,c,d,e,f in combinations(self.v,6):
            rr=R.intersection(((a,f),(b,f),(b,e),(c,e),(c,d)))
            A+=not rr
            if len(rr)==1:blocked.update(rr)
        K=sum(all(ij in R for ij in combinations(q,2)) for q in combinations(self.v,5))
        mask=sum(1<<j for j,ij in enumerate(self.B) if ij in R)
        holes=[k for k,x in self.holes().items() if x not in pos]
        assert A==0 and blocked==R and len(R)==210+self.onehole and len(holes)==self.onehole
        return hex(mask),K,A,holes

def templates():
    ans=[]
    maps=[[sum((1<<q[i]) for i in range(4) if (m>>i)&1) for m in range(16)]
          for q in permutations(range(4))]
    heavy=[m for m in range(1,16) if m.bit_count()>1]
    for sz in [(4,4,4,4),(4,4,4,3),(4,4,4,2),(4,4,3,3)]:
        sing=tuple(1<<i for i in range(4) for _ in range(sz[i]))
        S=set()
        for h in combinations_with_replacement(heavy,21-len(sing)):
            if all(sum((m>>i)&1 for m in h)==7-sz[i] for i in range(4)):
                S.add(min(tuple(sorted(a[m] for m in sing+h)) for a in maps))
        ans.extend(sorted(S))
    return ans

def check(g,units,budget):
    C=g.C+[[u] for u in units]
    with Glucose4(bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(budget)
        r=s.solve_limited()
        if r:
            obj=g.audit(s.get_model())
            print('SAT: red mask, K5, AP6, holes',obj,flush=True)
            if obj[1]==0:raise SystemExit
        if r is not False:return r,None
        lines=s.get_proof() or []
    h=sha256();n=0
    with Glucose4(bootstrap_with=C) as ck:
        for line in lines:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-x for x in c])[0],(n,line)
            ck.add_clause(c);n+=1
            h.update((line+'\n').encode())
        assert not ck.propagate()[0]
    return False,(n,h.hexdigest())

start=monotonic()
T=templates()
g=Board(25,211)
H=g.holes()
# Unsat checks at progressively narrower labels. Units name the hole; the
# explicit per-schedule exactly-one clauses already force all other slots.
remaining=list(H)
for level in ['no template or Ramsey constraints','degree and K5']:
    if level.startswith('degree'):g.ramsey(211)
    unresolved=[]
    for rnd in range(1,5):
        ks=[k for k in remaining if k[0]==rnd]
        if not ks:continue
        z=g.OR(*(-H[k] for k in ks))
        res,proof=check(g,[z],2500)
        if res is False:
            print(211,level,'all remaining round',rnd,'RUP',proof,flush=True)
            continue
        for k in ks:
            res,proof=check(g,[-H[k]],1800)
            if res is False:
                print(211,level,k,'RUP',proof,flush=True)
            else:unresolved.append(k)
    remaining=unresolved
    print('remaining at level',level,remaining,'elapsed',round(monotonic()-start,1),flush=True)
    if not remaining:break

if remaining and monotonic()-start<155:
    for t in (7,11,15):
        # Fresh instance keeps the gate cache local to this template.
        b=Board(25,211);b.ramsey(211);b.template(T[t])
        H=b.holes()
        tally=Counter()
        for k in remaining:
            res,proof=check(b,[-H[k]],3500)
            tally[str(res)]+=1
            if res is False:print('211 saturated',t,k,'RUP',proof,flush=True)
            if monotonic()-start>178:break
        print('211',t,dict(tally),flush=True)
        if monotonic()-start>178:break

for t in (3,4,7,8,9,11,14,15):
    if monotonic()-start>273:break
    b=Board(25,210);b.ramsey(210);b.template(T[t])
    res,proof=check(b,[],45000)
    print('210 full residual saturation',t,res,proof,'elapsed',round(monotonic()-start,1),flush=True)
```
