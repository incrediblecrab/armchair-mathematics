```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="twohole_"))
src = r'''
from itertools import combinations, permutations, combinations_with_replacement, product
from collections import Counter
from functools import lru_cache
import time
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def comp(A,S):
    seen=front=S&-S
    while front:
        z=0
        for i in bits(front): z |= A[i]
        front=z&S&~seen
        seen |= front
    return seen

def paths(A,k,limit=None):
    out=[]
    def dfs(p,avail):
        u=p[-1]
        if len(p)==k:
            if p[0]<u: out.append(p)
            return
        for v in bits(A[u]&avail):
            dfs(p+(v,),avail&~A[u]&~(1<<v))
            if limit and len(out)>=limit: return
    for v in range(len(A)):
        dfs((v,),((1<<len(A))-1)^(1<<v))
        if limit and len(out)>=limit: break
    return out

def chordal(A,S):
    while S:
        for i in bits(S):
            N=A[i]&S
            if all(N&~(A[j]|1<<j)==0 for j in bits(N)):
                S ^= 1<<i
                break
        else: return False
    return True

def guardwin(A,S):
    while S:
        R=comp(A,S); S ^= R
        while R&(R-1):
            for i in bits(R):
                N=(A[i]|1<<i)&R
                if any(N&~(A[j]|1<<j)==0 for j in bits(N^(1<<i))):
                    R ^= 1<<i
                    break
            else: return False
    return True

def trap(A):
    n=len(A); full=(1<<n)-1
    N=[m|1<<i for i,m in enumerate(A)]
    P=list(combinations_with_replacement(range(n),3)); idx={p:i for i,p in enumerate(P)}
    M=[{idx[tuple(sorted(t))] for t in product(*(bits(N[v]) for v in p))} for p in P]
    T=[full&~(N[a]|N[b]|N[c]) for a,b,c in P]
    rounds=0
    while True:
        @lru_cache(None)
        def reply(s):
            m=0
            for r in bits(s): m |= N[r]
            return m
        D=list(map(reply,T)); U=T[:]
        for i,js in enumerate(M):
            for j in js:
                U[i] &= D[j]
                if not U[i]: break
        if U==T: return T,rounds
        T=U; rounds+=1

class Search:
    def var(self):
        self.top+=1
        return self.top

    def add(self,*lits):
        L=set(lits)
        if 1 in L or any(-i in L for i in L): return
        L.discard(-1)
        self.s.add_clause(list(L))

    def AND(self,ls):
        L=set(ls); L.discard(1)
        if -1 in L or any(-i in L for i in L): return -1
        if not L: return 1
        if len(L)==1: return L.pop()
        v=self.var()
        for x in L: self.add(-v,x)
        self.add(v,*(-x for x in L))
        return v

    def lex(self,L,R):
        same=1
        for a,b in zip(L,R):
            if a==b: continue
            self.add(-same,-a,b)
            nxt=self.var()
            self.add(-same,a,b,nxt)
            self.add(-same,-a,-b,nxt)
            same=nxt

    def __init__(self,n,h):
        self.n=n; self.h=h; self.s=Solver(name="g4"); self.top=1
        self.s.add_clause([1]); self.cnt=Counter()
        self.V=V=range(n); self.full=(1<<n)-1
        self.E=E=[[-1]*n for _ in V]; self.free=[]
        for i,j in combinations(V,2):
            if j<5: e=1 if (j-i) in (1,4) else -1
            elif 5<=i<j<5+h: e=1 if (j-i) in (1,h-1) else -1
            elif i in (0,2) and 5<=j<5+h: e=-1
            else: e=self.var(); self.free.append((i,j,e))
            E[i][j]=E[j][i]=e
        # Canonical seed in D_h times the order-two stabilizer of {0,2}.
        seq=[E[i][5+j] for j in range(h) for i in (1,3,4)]
        for order in [(1,3,4),(1,4,3)]:
            for d in (-1,1):
                for t in range(h):
                    rhs=[E[i][5+(t+d*j)%h] for j in range(h) for i in order]
                    self.lex(seq,rhs)
        for x in range(5+h,n-1):
            self.lex([E[i][x] for i in range(5+h)],[E[i][x+1] for i in range(5+h)])
        self.pairs=list(combinations(V,2)); self.safe={}
        for a,b in self.pairs:
            W=self.safe[a,b]=[self.AND([-E[a][v],-E[b][v]]) if v not in (a,b) else -1 for v in V]
            t=4-W.count(1); X=[w for w in W if abs(w)>1]
            if t<=0: continue
            if len(X)<t: self.add(); continue
            C=CardEnc.atleast(X,bound=t,top_id=self.top,encoding=EncType.seqcounter)
            self.top=max(self.top,C.nv); self.s.append_formula(C.clauses)
        # List actual possible exterior holes, including overlapping witnesses.
        self.apairs=[tuple(sorted((i,(i+2)%5))) for i in range(5)]
        choices={p:[] for p in self.apairs}
        for k in (4,5,6):
            for Q in combinations(range(5,n),k):
                patterns=[]
                for tail in permutations(Q[1:]):
                    if tail[0]>tail[-1]: continue
                    q=(Q[0],)+tail
                    v=self.AND(E[x][y] if j-i in (1,k-1) else -E[x][y]
                               for i,x in enumerate(q) for j,y in enumerate(q) if i<j)
                    if v!=-1: patterns.append(v)
                if not patterns: continue
                hole=-self.AND(-v for v in patterns)
                for p in self.apairs:
                    w=self.AND([hole]+[self.safe[p][v] for v in Q])
                    if w!=-1: choices[p].append(w)
        for vv in choices.values(): self.add(*vv)

    def run(self,secs):
        start=time.monotonic(); E=self.E; full=self.full; V=self.V
        while time.monotonic()-start<secs:
            if not self.s.solve(): return "EXHAUSTED"
            m={i for i in self.s.get_model() if i>0}; self.cnt["models"]+=1
            A=[sum(1<<j for j in V if E[i][j] in m) for i in V]
            S=comp(A,full)
            if S!=full:
                self.add(*(E[i][j] for i in bits(S) for j in bits(full^S)))
                self.cnt["disconnected"]+=1
                continue
            ps=paths(A,6,40)
            if ps:
                for q in ps:
                    self.add(*(-E[x][y] if j==i+1 else E[x][y] for i,x in enumerate(q)
                               for j,y in enumerate(q) if i<j))
                self.cnt["P6_models"]+=1
                self.cnt["explicit_P6_cuts"]+=len(ps)
                continue
            p5=paths(A,5,1)
            if not p5:
                self.cnt["no_P5"]+=1
            bad=False
            for a,b in self.pairs:
                R=full&~(A[a]|A[b]|1<<a|1<<b)
                if not guardwin(A,R): continue
                bad=True; W=self.safe[a,b]
                # Whole-graph rejection at this order only. A chordal residual
                # stays chordal under deleting vertices; dismantlability need not.
                C=[W[v] for v in V if not (R>>v)&1]
                if not chordal(A,R): C += [-W[v] for v in bits(R)]
                C += [-E[i][j] if A[i]&(1<<j) else E[i][j] for i,j in combinations(bits(R),2)]
                self.add(*C)
            if bad:
                self.cnt["guard_models"]+=1
                continue
            if p5:
                hist=[len(paths(A,k)) for k in range(2,7)]
                assert hist[-1]==0 and hist[-2]>0
                T,t=trap(A); self.cnt["trap_tests"]+=1
                if all(T):
                    print("COUNTEREXAMPLE",A,"P2..P6",hist,"rounds",t,"trap",T,flush=True)
                    return "FOUND"
            self.add(*(-e if e in m else e for i,j,e in self.free))
        return "PARTIAL"
'''
module = work/"twohole.py"
module.write_text(src)
print("module:",module,flush=True)
exec(compile(src,str(module),"exec"))
for n,h in [(11,4),(12,4),(12,5),(13,4),(13,5),(13,6)]:
    obj=Search(n,h)
    status=obj.run(35)
    print("order",n,"witness",h,status,dict(obj.cnt),flush=True)
    obj.s.delete()
    if status=="FOUND": break
```
