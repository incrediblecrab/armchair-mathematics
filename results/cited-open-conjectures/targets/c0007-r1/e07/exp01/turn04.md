```python
from itertools import combinations
from math import comb
from time import monotonic
from pathlib import Path
from shutil import which
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Fix the lexicographically greatest red K4, not merely one maximizing p.
# If q[0:h] is retained, no (4-h)-clique in its common red neighbourhood
# strictly beyond q[h] is possible. This tie-break loses no avoider.
L={2:[0,0,1,3,6,10],
   3:[0,0,0,1,2,4,6,9,12,16,20,29,37],
   4:[0,0,0,0,1,2,3,5,7,9,12,15,18,22,26,30,39,47,58],
   5:[0,0,0,0,0,1,2,3,4,6,8,10,12,15,18,21,24,28,32,36,40,49,57,66,74,87]}
class Formula:
    def __init__(self,n=25):
        self.n=n
        self.V=V=tuple(range(1,n+1))
        self.pool=IDPool()
        self.one=self.pool.id()
        self.C=[[self.one]]
        self.E=E=tuple(combinations(V,2))
        self.B=B={e:self.pool.id() for e in E}
        self.cache={}
        for q in combinations(V,5):
            self.C.append([B[e] for e in combinations(q,2)])
        def scan(X,d):
            Y={}
            for v in V:
                line=[e for e in E if e[0 if d[0]=='r' else 1]==v]
                if d[1]=='-': line.reverse()
                w=-self.one
                for e in line:
                    Y[e]=w
                    w=self.OR([w,X[e]])
            return Y
        def step(X,d,base):
            Y=scan(X,d)
            return {e:self.AND([base[e],Y[e]]) for e in E}
        I=[B]
        for dr in ('r+','c-','r+','c-'):
            I.append(step(I[-1],dr,B))
        for x in I[4].values(): self.cl(-x)
        self.W=I[3]
        self.inner=I
        self.slotsets=[]
        for dirs in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
            X=B
            slots=[]
            for h,d in enumerate(dirs):
                axis=0 if d[0]=='r' else 1
                slots += [self.OR(X[e] for e in E if e[axis]==v) for v in V]
                if h<3: X=step(X,d,X)
                elif dirs[0]=='r+': self.D=X
            slots=[s for s in slots if s!=-self.one]
            assert len(slots)==4*n-10
            self.slotsets.append(slots)
            if n==25: self.atmost([-s for s in slots],3)
        T,K={},{}
        for j in V:
            T[j]=self.pool.id()
            K[j]=self.pool.id()
            if j>1:
                self.cl(-T[j-1],T[j]); self.cl(-K[j-1],K[j])
        for k,A in ((3,T),(4,K)):
            for q in combinations(V,k):
                self.cl(A[q[-1]],*(B[e] for e in combinations(q,2)))
            if len(L[k])<=n: self.cl(A[len(L[k])])
        for t in V:
            H={j:self.OR(self.W[b,j] for b in range(t+1,j)) for j in V if j>t}
            for h in H.values(): self.cl(-K[t],-h)
            for i,j in combinations(H,2): self.cl(-T[t],-H[i],-H[j],B[i,j])
            self.atmost(list(H.values()),5,T[t])
        if n==25:
            for v in V:
                self.atmost([-B[e] for e in E if v in e],18)
        self.base=len(self.C)
        self.basevar=self.pool.top

    def cl(self,*ls):
        a=set(ls)
        if self.one in a or any(-x in a for x in a): return
        a.discard(-self.one)
        self.C.append(sorted(a,key=abs))

    def OR(self,ls):
        a=set(ls)
        if self.one in a or any(-x in a for x in a): return self.one
        a.discard(-self.one)
        if not a: return -self.one
        if len(a)==1: return a.pop()
        key=tuple(sorted(a))
        if key in self.cache: return self.cache[key]
        z=self.pool.id()
        self.cache[key]=z
        self.C.append([-z,*key])
        self.C.extend([[z,-x] for x in key])
        return z

    def AND(self,ls): return -self.OR(-x for x in ls)

    def atmost(self,x,k,guard=None):
        k-=x.count(self.one)
        x=[v for v in x if abs(v)!=self.one]
        if k>=len(x): return
        if k<0:
            self.cl(*([] if guard is None else [-guard])); return
        cs=CardEnc.atmost(x,k,vpool=self.pool,encoding=EncType.seqcounter).clauses
        self.C.extend(cs if guard is None else [[-guard,*c] for c in cs])

    def fix(self,q):
        V,B=self.V,self.B
        ed=lambda i,j:B[min(i,j),max(i,j)]
        for e in combinations(q,2): self.cl(-B[e])
        for h in range(4):
            s=q[h]
            S=list(range(s+1,self.n+1))
            R={v:self.AND(-ed(a,v) for a in q[:h]) for v in S}
            k=4-h
            for w in combinations(S,k):
                self.cl(*(-R[v] for v in w),*(B[e] for e in combinations(w,2)))
            self.atmost(list(R.values()),len(L[k])-1 if k>=2 else 0)
            if h==0:
                ins=[B[e] for e in combinations(S,2)]
                if len(S)>=len(L[4]): self.cl()
                else: self.atmost([-x for x in ins],len(ins)-L[4][len(S)])
                for v in S:
                    self.atmost([-ed(v,j) for j in S if j!=v],12)
            if h==0 and s>=6 and len(S)+1<len(L[4]):
                # Contract [1,s] by blue union. A blue path lifts at its
                # minimum vertex; a red clique using it extends by a red edge.
                touch=[self.OR(ed(a,v) for a in range(1,s+1)) for v in S]
                xs=ins+touch
                self.atmost([-x for x in xs],len(xs)-L[4][len(S)+1])
        outsiders=[v for v in V if v not in q]
        for v in outsiders: self.cl(*(ed(v,a) for a in q))
        for h in (1,2,3):
            for A in combinations(q,h):
                rs=[self.AND(-ed(a,v) for a in A) for v in outsiders]
                self.atmost(rs,len(L[5-h])-1-(4-h))
        for s,clq,begin in ((q[0],q,1),(q[1],q[1:],q[0]+1)):
            starts=[self.OR(self.inner[2][b,e] for e in range(b+1,s))
                    for b in range(begin,s)]
            self.atmost(starts,len(clq))
        assert not any(v<=0 for v in q)

    def count(self,model):
        pos=set(x for x in model if x>0)
        blue={e for e,x in self.B.items() if x in pos}
        m=sum(1<<h for h,e in enumerate(self.E) if e not in blue)
        nr=sum(all(e not in blue for e in combinations(w,2))
               for w in combinations(self.V,5))
        nb=sum({(a,f),(b,f),(b,e),(c,e),(c,d)}<=blue
               for a,b,c,d,e,f in combinations(self.V,6))
        return hex(m),len(blue),nr,nb

def rup(C,proof):
    # Glucose additions only; ignoring deletions preserves RUP.
    with Solver(name='m22',bootstrap_with=C) as check:
        empty=False
        na=0
        for line in proof:
            tok=line.split()
            if not tok or tok[0]=='d': continue
            c=list(map(int,tok))
            assert c.pop()==0
            ok,_=check.propagate(assumptions=[-x for x in c])
            if ok: return False,na
            check.add_clause(c)
            na+=1
            if not c: empty=True; break
        if not empty:
            empty=not check.propagate()[0]
        return empty,na

if __name__=='__main__':
    dest=Path('tail25_lex_v4.py')
    if not dest.exists(): dest.write_text(Path(__file__).read_text())
    print("earlier generator persisted",Path('tail25_experiment_v3.py').exists(),
          "proof tools",[(t,which(t)) for t in ('drat-trim','lrat-check')],flush=True)
    red12=0x55295ebbc1a0570
    blue12={e for h,e in enumerate(combinations(range(1,13),2)) if not red12>>h&1}
    blue24=blue12|{(i+12,j+12) for i,j in blue12}
    lex24=max(w for w in combinations(range(1,25),4)
              if all(e not in blue24 for e in combinations(w,2)))
    f=Formula(24)
    f.fix(lex24)
    with Solver(name='g4',bootstrap_with=f.C) as s:
        ok=s.solve(assumptions=[v if e in blue24 else -v for e,v in f.B.items()])
        assert ok
        print("24-vertex control lex Q",lex24,"direct",f.count(s.get_model()),flush=True)
    f=Formula()
    # Branch-local OR gates must be discarded along with branch-local clauses.
    basecache=f.cache.copy()
    pilot=[(17,18,19,20),(17,23,24,25),(8,9,10,11),(8,9,13,18),
           (8,23,24,25),(9,10,11,12),(16,17,18,19),(12,13,14,15),
           (17,18,24,25),(15,18,21,24),(7,8,9,10),(21,22,23,24)]
    for q in pilot:
        del f.C[f.base:]
        f.cache=basecache.copy()
        f.pool=IDPool(start_from=f.basevar+1)
        f.fix(q)
        start=monotonic()
        with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
            s.conf_budget(18000)
            ans=s.solve_limited()
            if ans is True:
                result=f.count(s.get_model())
                assert result[-2:]==(0,0)
                print("SAT",q,result,flush=True)
                break
            extra=rup(f.C,s.get_proof() or []) if ans is False else None
            print("lex Q",q,"result",ans,"RUP check/additions",extra,
                  "seconds",round(monotonic()-start,2),flush=True)
```
