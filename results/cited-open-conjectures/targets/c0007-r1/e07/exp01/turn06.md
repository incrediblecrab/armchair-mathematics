```python
from itertools import combinations
from time import monotonic
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# Maximal p=8, suffix S=[9,25] with exactly 57 blue edges.
# Let U be the suffix vertices red to the whole prefix P. A red edge
# in P exists (otherwise P is a blue K8), so U is red-triangle-free
# and |U|<=12. Contract P by blue union: the resulting 18 vertices
# are AP6-free, so 57+(17-|U|)<=62. Thus |U|=12 exactly.
# The three suffix passes remove <=16+15+14=45 edges, hence >=12
# columns survive. Each is in U, and none is among the first four
# suffix columns. The five covered columns are therefore 9,10,11,12,z.
# Every covered vertex c has a red edge in its red neighbourhood in U:
# otherwise U+c would be a triangle-free AP6-avoider on 13 vertices.
# Consequently the red neighbours of c in P are blue-complete.

P=tuple(range(1,9))
S=tuple(range(9,26))
V=P+S
start=monotonic()

class Case:
    def __init__(self,z,full):
        self.pool=IDPool()
        self.T=self.pool.id()
        self.F=-self.T
        self.C=[[self.T]]
        self.cache={}
        self.V=V if full else S
        self.Cov=Cov=(9,10,11,12,z)
        self.U=U=tuple(v for v in S if v not in Cov)
        self.B=B={e:(self.F if e[0] in P and e[1] in U else self.pool.id())
                  for e in combinations(self.V,2)}
        def edges(q): return [B[e] for e in combinations(q,2)]
        def tri_free(q):
            for t in combinations(q,3): self.cl(*edges(t))
        tri_free(U)
        for q in combinations(S,4):
            if len(set(q)&set(U))<3: self.cl(*edges(q))
        for v in U:
            self.card([-B[min(v,j),max(v,j)] for j in U if j!=v],5)
        for v in S:
            self.card([-B[min(v,j),max(v,j)] for j in S if j!=v],12)
        # 37 or 38 blue edges in U; use the small complementary
        # count on the remaining 76 suffix pairs to enforce m_S=57.
        inside=edges(U)
        extra=[B[e] for e in combinations(S,2) if not set(e)<=set(U)]
        self.hi=self.pool.id()   # true iff e_B(U)=38
        for cond,m in ((self.hi,38),(-self.hi,37)):
            self.exact(inside,m,cond)
            self.exact(extra,57-m,cond)

        # The union-contracted graph is extremal. Encode both four-pass
        # equalities and exact AP6 avoidance, not a converse to peeling.
        R=(0,)+S
        X={**{e:B[e] for e in combinations(S,2)},
           **{(0,v):self.T if v in Cov else self.F for v in S}}
        self.peels(R,X,0)
        self.no_path(R,X)
        # The suffix three-pass survivors are exactly U. The first
        # three passes on S must each attain their own maximum.
        X={e:B[e] for e in combinations(S,2)}
        for h,d in enumerate(('r+','c-','r+')):
            slots=self.slots(S,X,d)
            eligible=(S[:16] if h==0 else S[2:] if h==1 else S[:14])
            for v in eligible: self.cl(slots[v])
            X=self.step(S,X,d,X)
        for j in S:
            head=self.OR(X[i,j] for i in S if i<j)
            self.cl(head if j in U else -head)
        if not full: return

        tri_free(P)  # A red triangle in P would force U blue-complete.
        for c in Cov:
            for i,j in combinations(P,2): self.cl(B[i,j],B[i,c],B[j,c])
        # These constraints, together with red-K4-freeness of S, imply
        # global red-K5-freeness: a clique meeting C has <=1 prefix
        # vertex, or has only prefix vertices besides its U vertices.
        self.cl(*(self.AND(-x for x in edges((8,)+t)) for t in combinations(S,3)))
        for v in V:
            inc=[B[min(v,j),max(v,j)] for j in V if j!=v]
            self.card([-x for x in inc],18)
            self.card(inc,16)
        rest=edges(P)+[B[i,c] for i in P for c in Cov]
        self.card(rest,33)
        self.card([-x for x in rest],len(rest)-30)
        self.no_path(V,B)
        self.peels(V,B,3)

        # W are exact witnessed heads, not just peeling survivors.
        X=B
        for d in ('r+','c-','r+'): X=self.step(V,X,d,B)
        cuts={3:self.F,4:self.F}
        for t in V:
            H={j:self.OR(X[b,j] for b in range(t+1,j)) for j in V if j>t}
            for k in cuts:
                cuts[k]=self.OR([cuts[k],*(self.AND(-x for x in edges(q+(t,)))
                                     for q in combinations(V[:t-1],k-1))])
            for h in H.values(): self.cl(-cuts[4],-h)
            for i,j in combinations(H,2): self.cl(-cuts[3],-H[i],-H[j],B[i,j])
            self.card(list(H.values()),5,cuts[3])

    def cl(self,*ls):
        a=set(ls)
        if self.T in a or any(-x in a for x in a): return
        a.discard(self.F)
        self.C.append(sorted(a,key=abs))

    def OR(self,ls):
        a=set(ls)
        if self.T in a or any(-x in a for x in a): return self.T
        a.discard(self.F)
        if not a: return self.F
        if len(a)==1: return a.pop()
        k=tuple(sorted(a))
        if k not in self.cache:
            z=self.cache[k]=self.pool.id()
            self.C.append([-z,*k])
            self.C.extend([[z,-x] for x in k])
        return self.cache[k]

    def AND(self,ls): return -self.OR(-x for x in ls)

    def card(self,ls,k,guard=None):
        k-=ls.count(self.T)
        ls=[x for x in ls if abs(x)!=self.T]
        if k>=len(ls): return
        g=[] if guard is None else [-guard]
        if k<0: self.cl(*g); return
        cs=CardEnc.atmost(ls,k,vpool=self.pool,encoding=EncType.seqcounter).clauses
        self.C.extend([*g,*c] for c in cs)

    def exact(self,ls,k,cond):
        self.card(ls,k,cond)
        self.card([-x for x in ls],len(ls)-k,cond)

    def slots(self,V,X,d):
        a=0 if d[0]=='r' else 1
        return {v:self.OR(x for e,x in X.items() if e[a]==v) for v in V}

    def step(self,V,X,d,base):
        Y={}
        a=0 if d[0]=='r' else 1
        for v in V:
            line=sorted(e for e in X if e[a]==v)
            if d[1]=='-': line.reverse()
            w=self.F
            for e in line:
                Y[e]=self.AND([w,base[e]])
                w=self.OR([w,X[e]])
        return Y

    def peels(self,V,B,deficit):
        for dirs in (('r+','c-','r+','c+'),('c+','r-','c+','r+')):
            X=B
            slots=[]
            for h,d in enumerate(dirs):
                # Include structurally eligible slots even if hardwired false.
                A=(V[:len(V)-1],V[2:],V[:len(V)-3],V[4:]) if dirs[0]=='r+' else (
                   V[1:],V[:len(V)-2],V[3:],V[:len(V)-4])
                occ=self.slots(V,X,d)
                slots.extend(occ[v] for v in A[h])
                if h<3: X=self.step(V,X,d,X)
            assert len(slots)==4*len(V)-10
            self.card([-s for s in slots],deficit)

    def no_path(self,V,B):
        X=B
        for d in ('r+','c-','r+','c-'): X=self.step(V,X,d,B)
        for x in X.values(): self.cl(-x)

    def counts(self,model):
        pos=set(x for x in model if x>0)
        blue={e for e,x in self.B.items() if x in pos}
        mask=sum(1<<i for i,e in enumerate(combinations(self.V,2)) if e not in blue)
        r=sum(all(e not in blue for e in combinations(q,2))
              for q in combinations(self.V,5))
        b=sum({(a,j),(h,j),(h,e),(c,e),(c,d)}<=blue
              for a,h,c,d,e,j in combinations(self.V,6))
        return hex(mask),len(blue),r,b

def checked(C,proof):
    with Solver(name='m22',bootstrap_with=C) as v:
        na=0
        for row in proof:
            w=row.split()
            if not w or w[0]=='d': continue
            c=list(map(int,w))
            assert c.pop()==0
            ok,_=v.propagate(assumptions=[-x for x in c])
            if ok: return False,na
            v.add_clause(c)
            na+=1
            if not c: return True,na
        return not v.propagate()[0],na

remaining=set(range(13,26))
for full,budget in ((False,16000),(True,36000)):
    for z in sorted(remaining):
        if monotonic()-start>235: break
        f=Case(z,full)
        with Solver(name='g4',bootstrap_with=f.C,with_proof=True) as s:
            s.conf_budget(budget)
            ans=s.solve_limited()
            if ans is False:
                ok,steps=checked(f.C,s.get_proof() or [])
                assert ok,(z,steps)
                remaining.remove(z)
                print("checked UNSAT","full" if full else "suffix",z,steps,flush=True)
            elif ans is True:
                cert=f.counts(s.get_model())
                print("SAT","full" if full else "suffix only",z,cert,flush=True)
                if full:
                    assert cert[-2:]==(0,0)
                    raise SystemExit
            else:
                print("UNKNOWN","full" if full else "suffix",z,flush=True)
print("p=8, m_S=57; covered fifth-column positions still unresolved:",sorted(remaining))
```
