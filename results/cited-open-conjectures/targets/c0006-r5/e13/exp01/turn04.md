```python
from itertools import combinations
from time import monotonic
from math import comb
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# This run is self-contained. Jointly place the four new vertices using
# order comparisons; this represents repeated gaps without enumerating them.
start_time = monotonic()
N, M = 39, 43
tog = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
       5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
       30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
flips = {(i,j) for i,js in tog.items() for j in js}
def seed(i,j):
    a,b = sorted((i+1,j+1))
    return (b-a>=6) ^ ((a,b) in flips)

class Encoding:
    def __init__(self):
        self.n = 1
        self.cnf = [[1]]
        self.cache = {}
    def var(self):
        self.n += 1
        return self.n
    def clause(self,*lits):
        if 1 in lits:
            return
        self.cnf.append([l for l in lits if l!=-1])
    def conj(self,*lits):
        if -1 in lits:
            return -1
        key = tuple(sorted(set(l for l in lits if l!=1)))
        if not key:
            return 1
        if len(key)==1:
            return key[0]
        if key not in self.cache:
            v = self.cache[key] = self.var()
            self.clause(v,*(-l for l in key))
            for l in key:
                self.clause(-v,l)
        return self.cache[key]

def build(first,step):
    order = [(first-1+step*i)%N for i in range(N)]
    F = Encoding()
    d = [F.var() for i in range(N)]
    card = CardEnc.equals(d,4,top_id=F.n,encoding=EncType.seqcounter)
    F.cnf.extend(card.clauses)
    F.n = card.nv
    # H[q][i] means that old vertex i precedes new vertex q.
    H = [[F.var() for i in range(N)] for q in range(4)]
    for q in range(4):
        for i in range(N):
            if i:
                F.clause(-H[q][i],H[q][i-1])
            if q:
                F.clause(-H[q-1][i],H[q][i])
            F.clause(-d[i],-H[q][i],H[q][i+1] if i+1<N else -1)
    def before(i,j):
        if i<N<=j:
            return H[j-N][i]
        if j<N<=i:
            return -H[i-N][j]
        return 1 if i<j else -1
    pairs = list(combinations(range(M),2))
    color = {(i,j): (1 if seed(order[i],order[j]) else -1)
             if j<N else F.var() for i,j in pairs}
    E = [[[-1]*M for _ in range(M)] for c in range(2)]
    for i,j in pairs:
        live = tuple(-d[v] for v in (i,j) if v<N)
        for a,b in ((i,j),(j,i)):
            for c in (0,1):
                E[c][a][b] = F.conj(*live,before(a,b),color[i,j] if c else -color[i,j])
    triples = [(a,b,c) for a in range(M) for b in range(M) if before(a,b)!=-1
               for c in range(M) if a!=c and before(b,c)!=-1 and before(a,c)!=-1]
    def layer(terms):
        S = [[-1]*M for _ in range(M)]
        for a,c,ants in terms:
            if -1 in ants:
                continue
            if S[a][c]==-1:
                S[a][c]=F.var()
            F.clause(*(-l for l in ants),S[a][c])
        return S
    red,blue = E[1],E[0]
    # Two increasing three-edge red paths and their common closing edge.
    P = red
    for _ in range(2):
        P = layer((a,c,(P[a][b],red[b][c])) for a,b,c in triples)
    for a,b,c in triples:
        F.clause(-P[a][b],-P[b][c],-red[a][c])
    # Odd layers start on the left; even layers start on the right.
    P = blue
    for k in range(3,8):
        def terms():
            for a,b,c in triples:
                if k%2:
                    yield a,c,(blue[a][c],before(a,b),P[b][c])
                else:
                    yield a,c,(blue[a][c],before(b,c),P[a][b])
        if k<7:
            P = layer(terms())
        else:
            for a,c,ants in terms():
                F.clause(*(-l for l in ants))
    return F,order,d,H,color

def verify(model,order,d,H,color):
    import numpy as np
    yes = set(x for x in model if x>0)
    val = lambda x: (x in yes if x>0 else -x not in yes)
    gaps = [sum(map(val,row)) for row in H]
    assert gaps==sorted(gaps)
    old = [i for i in range(N) if not val(d[i])]
    V = sorted(old+list(range(N,M)),key=lambda i:(i,1,0) if i<N else (gaps[i-N],0,i))
    assert len(V)==39
    r = np.zeros((39,39),dtype=np.bool_)
    for i,j in combinations(range(39),2):
        r[i,j]=r[j,i]=val(color[tuple(sorted((V[i],V[j])))])
    redlist = [(int(i)+1,int(j)+1) for i,j in zip(*np.where(np.triu(r,1)))]
    print("CANDIDATE red edge list",redlist,flush=True)
    from itertools import islice
    from array import array
    it=combinations(range(39),7)
    nr=nb=nt=0
    while True:
        import itertools
        buf=array('B',itertools.chain.from_iterable(islice(it,80000)))
        if not buf:
            break
        a,b,c,e,f,g,h = np.frombuffer(buf,dtype=np.uint8).reshape(-1,7).T
        nr+=int((r[a,b]&r[b,c]&r[c,e]&r[e,f]&r[f,g]&r[g,h]&r[h,a]).sum())
        nb+=int((~(r[a,h]|r[h,b]|r[b,g]|r[g,c]|r[c,f]|r[f,e])).sum())
        nt+=len(a)
    print("independent exhaustive counts: septuples,red_MC7,blue_AP7",nt,nr,nb,flush=True)
    assert (nt,nr,nb)==(comb(39,7),0,0)

def allpaths(order):
    B = [sum(1<<j for j in range(N) if j!=i and not seed(order[i],order[j]))
         for i in range(N)]
    out=[]
    def visit(i,l,h,k,right,S):
        if not k:
            out.append(S)
            return
        a,b=(l+k-1,h) if right else (l,h-k+1)
        if a>b:
            return
        x=B[i]&((1<<(b+1))-(1<<a))
        while x:
            t=x&-x
            x-=t
            j=t.bit_length()-1
            visit(j,l if right else j+1,j-1 if right else h,k-1,not right,S|t)
    for i in range(33):
        visit(i,i+1,38,6,True,1<<i)
    return out

# A per-order time budget is enforced with an interrupt; UNKNOWN never
# contributes an exclusion. Reuse learned clauses across deletion sets.
import threading, random
def run(first,step,seconds):
    deadline=min(start_time+250,monotonic()+seconds)
    F,order,d,H,color=build(first,step)
    paths=allpaths(order)
    for p in paths:
        F.clause(*(d[i] for i in range(N) if p>>i&1))
    print("order",first,step,"vars",F.n,"clauses",len(F.cnf),"APs",len(paths),flush=True)
    masks=[(sum(1<<i for i in D),D) for D in combinations(range(N),4)]
    for p in paths:
        masks=[row for row in masks if row[0]&p]
    random.Random(413).shuffle(masks)
    print("eligible deletion quartets",len(masks),flush=True)
    with Solver(name="g4",bootstrap_with=F.cnf) as s:
        def query(assum,sec):
            remaining=min(sec,deadline-monotonic())
            if remaining<=0:
                return None
            timer=threading.Timer(remaining,s.interrupt)
            timer.start()
            try:
                result=s.solve_limited(assumptions=assum,expect_interrupt=True)
            finally:
                timer.cancel()
                timer.join()
                s.clear_interrupt()
            if result is True:
                verify(s.get_model(),order,d,H,color)
                raise SystemExit
            return result
        if query([],min(8,seconds/5)) is False:
            print("ALL quartets UNSAT for order",first,step,flush=True)
            return
        remaining=masks[:]
        nqueries=nunknown=0
        # A core of positive deletion assumptions excludes every eligible
        # quartet containing it. Try first to release one of the four.
        while remaining and monotonic()<deadline:
            m,D=remaining.pop()
            proved=False
            for sub,sec in ((D[:3],0.30),(D,1.6)):
                A=[d[i] for i in sub]
                result=query(A,sec)
                nqueries+=1
                if result is False:
                    C=set(s.get_core() or [])
                    Cmask=sum(1<<i for i in sub if d[i] in C)
                    remaining=[row for row in remaining if row[0]&Cmask!=Cmask]
                    proved=True
                    break
            if not proved:
                nunknown+=1
        print("order",first,step,"joint four-insertion UNSAT quartets",
              len(masks)-len(remaining)-nunknown,"of",len(masks),
              "unresolved",len(remaining)+nunknown,"solver queries",nqueries,flush=True)

for first,step,sec in [(1,1,58),(39,-1,50),(39,1,48),(1,-1,35),(5,1,18),(4,-1,18),(35,1,23)]:
    if monotonic()>start_time+243:
        break
    run(first,step,sec)
```
