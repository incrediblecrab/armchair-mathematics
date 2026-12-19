```python
from itertools import combinations
from pathlib import Path
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

class TailCNF:
    def __init__(self,n=25):
        self.n=n
        self.V=V=tuple(range(1,n+1))
        self.E=E=tuple(combinations(V,2))
        self.pool=IDPool()
        self.T=self.pool.id()
        self.F=-self.T
        self.C=[[self.T]]
        self.B=B={e:self.pool.id() for e in E}
        self.Q=Q={v:self.pool.id() for v in V}
        self.atmost(list(Q.values()),4)
        self.atmost([-q for q in Q.values()],n-4)
        for (i,j),x in B.items():
            self.add(-Q[i],-Q[j],-x)
        for i in V:
            self.add(Q[i],*(self.AND([Q[j],B[min(i,j),max(i,j)]]) for j in V if j!=i))
        before={i:self.OR(Q[j] for j in V if j<i) for i in V}
        self.P={i:self.AND([Q[i],-before[i]]) for i in V}
        for q in combinations(V,5):
            self.add(*(B[e] for e in combinations(q,2)))

        # Scan strictly before the current cell in the indicated direction.
        def scan(X,direction):
            out={}
            for v in V:
                if direction[0]=='r':
                    line=[(v,j) for j in V if v<j]
                else:
                    line=[(i,v) for i in V if i<v]
                if direction[1]=='-':
                    line.reverse()
                a=self.F
                for e in line:
                    out[e]=a
                    a=self.OR([a,X[e]])
            return out
        def intersect(X,Y):
            return {e:self.AND([X[e],Y[e]]) for e in E}

        # Exact prefix/suffix witnesses for the five edge positions in
        # (a,f),(b,f),(b,e),(c,e),(c,d). Entries omit the current edge.
        U=[{e:self.T for e in E}]
        for dr in ('c+','r-','c+','r-'):
            U.append(scan(intersect(B,U[-1]),dr))
        I=[{e:self.T for e in E}]
        for dr in ('r+','c-','r+','c-'):
            I.append(scan(intersect(B,I[-1]),dr))
        for e in E:
            self.add(-B[e],-I[4][e])
            # WLOG saturate in blue: deleting a red edge creates no red clique.
            # At any fixed position the inner and outer witnesses glue:
            # every new inner vertex is strictly between the current endpoints,
            # and every new outer vertex is outside them.
            self.add(B[e],*(self.AND([U[k][e],I[4-k][e]]) for k in range(5)))
        W=intersect(B,I[3])

        self.slots=[]
        for directions in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
            X=B
            slots=[]
            for h,dr in enumerate(directions):
                grouped={}
                for e in E:
                    k=e[0 if dr[0]=='r' else 1]
                    grouped.setdefault(k,[]).append(X[e])
                present=[self.OR(line) for line in grouped.values()]
                slots += [v for v in present if v!=self.F]
                if h!=3:
                    X=intersect(X,scan(X,dr))
                elif directions[0]=='r+':
                    self.D=X
            assert len(slots)==4*n-10,(directions,len(slots))
            self.slots.append(slots)
            if n==25:
                self.atmost([-s for s in slots],3)

        T,K={},{}
        for j in V:
            T[j]=self.pool.id()
            K[j]=self.pool.id()
            if j>1:
                self.add(-T[j-1],T[j])
                self.add(-K[j-1],K[j])
        for q in combinations(V,3):
            self.add(T[q[-1]],*(B[e] for e in combinations(q,2)))
        for q in combinations(V,4):
            edge=[B[e] for e in combinations(q,2)]
            self.add(K[q[-1]],*edge)
            self.add(-before[q[0]],*edge)
        for t in V:
            # W contains all three-pass survivors. Both W and D have
            # at most one cell per column, and that cell is a column minimum.
            H={j:self.OR(W[b,j] for b in range(t+1,j)) for j in V if j>t}
            for h in H.values():
                self.add(-K[t],-h)
            for i,j in combinations(H,2):
                self.add(-T[t],-H[i],-H[j],B[i,j])
            self.atmost(list(H.values()),5,T[t])
            if n==25 and t>=13:
                self.add(T[t])
            if n==25 and t>=19:
                self.add(K[t])
        if n==25:
            for i in V:
                incident=[B[min(i,j),max(i,j)] for j in V if j!=i]
                self.atmost([-x for x in incident],18)
            # If p=min(Q), every AP4 start before p needs a distinct q in Q.
            for p in V:
                starts=[self.OR(self.AND([B[b,e],I[2][b,e]]) for e in range(b+1,p))
                        for b in range(1,p)]
                self.atmost(starts,4,self.P[p])

    def add(self,*lits):
        a=set(lits)
        if self.T in a or any(-x in a for x in a):
            return
        a.discard(self.F)
        self.C.append(sorted(a,key=abs))

    def OR(self,values):
        a=set(values)
        if self.T in a or any(-x in a for x in a):
            return self.T
        a.discard(self.F)
        if not a:
            return self.F
        if len(a)==1:
            return next(iter(a))
        z=self.pool.id()
        self.C.append([-z,*sorted(a,key=abs)])
        self.C.extend([[z,-x] for x in sorted(a,key=abs)])
        return z

    def AND(self,values):
        return -self.OR(-x for x in values)

    def atmost(self,x,k,guard=None):
        k-=x.count(self.T)
        x=[v for v in x if abs(v)!=self.T]
        if k>=len(x):
            return
        if k<0:
            self.add(*([] if guard is None else [-guard]))
            return
        cs=CardEnc.atmost(x,k,vpool=self.pool,encoding=EncType.seqcounter).clauses
        self.C.extend(cs if guard is None else [[-guard,*c] for c in cs])

def count_model(f,model):
    pos=set(v for v in model if v>0)
    B={e for e,x in f.B.items() if x in pos}
    mask=sum(1<<h for h,e in enumerate(f.E) if e not in B)
    k5=sum(all(e not in B for e in combinations(q,2)) for q in combinations(f.V,5))
    ap=sum({(a,j),(b,j),(b,e),(c,e),(c,d)}<=B for a,b,c,d,e,j in combinations(f.V,6))
    return hex(mask),len(B),k5,ap

if __name__=='__main__':
    # Keep the exact generator available for proof checking in later runs
    # if the runner preserves its working directory.
    src=Path(__file__).read_text()
    dest=Path('tail25_experiment_v3.py')
    if not dest.exists():
        dest.write_text(src)
    f=TailCNF()
    print("formula",f.pool.top,len(f.C),"slots",list(map(len,f.slots)),flush=True)
    # First try whole maximal-p branches, without imposing the earlier
    # log's p<=17 reduction. A budget exit is UNKNOWN, not an exclusion.
    with Solver(name='cadical195',bootstrap_with=f.C) as s:
        for p in (22,21,20,19,18,17,7,8,16,9,15,10,14,11,13,12):
            s.conf_budget(1800)
            start=monotonic()
            ans=s.solve_limited(assumptions=[f.P[p]])
            print("maximal p",p,"result",ans,"seconds",round(monotonic()-start,2),flush=True)
            if ans is True:
                print("direct mask, blue edges, red K5, blue AP6:",count_model(f,s.get_model()),flush=True)
                break
```
