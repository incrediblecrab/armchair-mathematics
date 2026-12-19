```python
from itertools import combinations, islice, chain
from math import comb
from time import monotonic
from array import array
import base64, random, zlib
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

T0 = monotonic()
N, M = 39, 43
tog = {1:[11,35,37,39],2:[8,9,10],3:[9,10],4:[7,8,9,35,37,39],
       5:[7,8,9,10,35,37,39],6:[8,9,10,11,35,37,39],8:[14],9:[14],
       30:[35,36],31:[35,38],32:[35,37,38],33:[35,37],34:[35,37,39]}
flips = {(i,j) for i,js in tog.items() for j in js}
def seed(i,j):
    a,b = sorted((i+1,j+1))
    return (b-a>=6) ^ ((a,b) in flips)

class Formula:
    def __init__(self):
        self.n = 1
        self.cnf = [[1]]
        self.cache = {}
    def var(self):
        self.n += 1
        return self.n
    def add(self,*xs):
        if 1 not in xs:
            self.cnf.append([x for x in xs if x!=-1])
    def conj(self,*xs):
        if -1 in xs:
            return -1
        k = tuple(sorted(set(x for x in xs if x!=1)))
        if not k:
            return 1
        if len(k)==1:
            return k[0]
        if k not in self.cache:
            v = self.cache[k] = self.var()
            self.add(v,*(-x for x in k))
            for x in k:
                self.add(-v,x)
        return self.cache[k]

def bluepaths(order):
    B = [sum(1<<j for j in range(N) if i!=j and not seed(order[i],order[j]))
         for i in range(N)]
    def walk(v,lo,hi,right,k,m):
        if not k:
            yield m
            return
        a,b = (lo+k-1,hi) if right else (lo,hi-k+1)
        if b<a:
            return
        opts = B[v] & ((1<<(b+1))-(1<<a))
        while opts:
            t=opts&-opts
            opts-=t
            j=t.bit_length()-1
            yield from walk(j,lo if right else j+1,j-1 if right else hi,
                            not right,k-1,m|t)
    return [p for i in range(33) for p in walk(i,i+1,38,True,6,1<<i)]

def build(order,paths):
    f=Formula()
    d=[f.var() for i in range(N)]
    card=CardEnc.equals(d,4,top_id=f.n,encoding=EncType.seqcounter)
    f.n=card.nv
    f.cnf.extend(card.clauses)
    for p in paths:
        f.add(*(d[i] for i in range(N) if p>>i&1))
    H=[[f.var() for i in range(N)] for q in range(4)]
    for q in range(4):
        for i in range(N):
            if i:
                f.add(-H[q][i],H[q][i-1])
            if q:
                f.add(-H[q-1][i],H[q][i])
            # Use the gap immediately following a retained vertex, or gap zero.
            f.add(-d[i],-H[q][i],H[q][i+1] if i+1<N else -1)
    def before(i,j):
        if i<N<=j:
            return H[j-N][i]
        if j<N<=i:
            return -H[i-N][j]
        return 1 if i<j else -1
    E=[[[-1]*M for _ in range(M)] for _ in range(2)]
    col={}
    for i,j in combinations(range(M),2):
        col[i,j]=r=(1 if seed(order[i],order[j]) else -1) if j<N else f.var()
        live=tuple(-d[x] for x in (i,j) if x<N)
        for a,b in ((i,j),(j,i)):
            E[0][a][b]=f.conj(*live,before(a,b),-r)
            E[1][a][b]=f.conj(*live,before(a,b),r)
    tri=[(a,b,c) for a in range(M) for b in range(M) if before(a,b)!=-1
         for c in range(M) if a!=c and before(b,c)!=-1 and before(a,c)!=-1]
    def layer(terms):
        S=[[-1]*M for _ in range(M)]
        for a,c,ants in terms:
            if -1 in ants:
                continue
            if S[a][c]==-1:
                S[a][c]=f.var()
            f.add(*(-x for x in ants),S[a][c])
        return S
    blue,red=E
    P=red
    for _ in range(2):
        P=layer((a,c,(P[a][b],red[b][c])) for a,b,c in tri)
    for a,b,c in tri:
        f.add(-P[a][b],-P[b][c],-red[a][c])
    P=blue
    for k in range(3,8):
        def terms():
            for a,b,c in tri:
                if k%2:
                    yield a,c,(blue[a][c],before(a,b),P[b][c])
                else:
                    yield a,c,(blue[a][c],before(b,c),P[a][b])
        if k<7:
            P=layer(terms())
        else:
            for a,c,ants in terms():
                f.add(*(-x for x in ants))
    return f,d,H,col

def verify(model,d,H,col):
    pos={x for x in model if x>0}
    def val(x):
        return x in pos if x>0 else -x not in pos
    gaps=[sum(map(val,row)) for row in H]
    V=[i for i in range(N) if not val(d[i])]+list(range(N,M))
    V.sort(key=lambda i:(i,1,0) if i<N else (gaps[i-N],0,i))
    assert len(V)==39
    r=np.zeros((N,N),dtype=bool)
    for a,b in combinations(range(N),2):
        r[a,b]=r[b,a]=val(col[tuple(sorted((V[a],V[b])))])
    print("CANDIDATE RED EDGES:",[(i+1,j+1) for i,j in combinations(range(N),2) if r[i,j]],
          flush=True)
    it=combinations(range(N),7)
    nr=nb=nt=0
    while True:
        buf=array('B',chain.from_iterable(islice(it,80000)))
        if not buf:
            break
        a,b,c,d,e,f,g=np.frombuffer(buf,np.uint8).reshape(-1,7).T
        nr+=int((r[a,b]&r[b,c]&r[c,d]&r[d,e]&r[e,f]&r[f,g]&r[g,a]).sum())
        nb+=int((~(r[a,g]|r[g,b]|r[b,f]|r[f,c]|r[c,e]|r[e,d])).sum())
        nt+=len(a)
    print("septuples, red MC7, blue AP7:",nt,nr,nb,flush=True)
    assert (nt,nr,nb)==(comb(39,7),0,0)
    raise SystemExit

D=list(combinations(range(N),4))
DM=np.fromiter((sum(1<<i for i in row) for row in D),dtype=np.uint64,count=len(D))
def run(first,step,sec):
    begin=monotonic()
    stop=min(begin+sec,T0+273)
    order=[(first-1+step*i)%N for i in range(N)]
    paths=bluepaths(order)
    live=np.arange(len(D),dtype=np.int32)
    for p in paths:
        live=live[(DM[live]&np.uint64(p))!=0]
    ix=live.tolist()
    random.Random(413).shuffle(ix)
    quartets=[D[x] for x in ix]
    total=len(ix)
    assert total>0
    f,d,H,col=build(order,paths)
    bs=[bytearray((total+7)//8) for i in range(N)]
    for j,Q in enumerate(quartets):
        for i in Q:
            bs[i][j//8]|=1<<(j%8)
    has=[int.from_bytes(b,"little") for b in bs]
    allbits=(1<<total)-1
    rem=allbits
    tried=set()
    nq=0
    with Solver(name="g4",bootstrap_with=f.cnf) as s:
        def query(S,budget):
            nonlocal nq,rem
            s.conf_budget(budget)
            ans=s.solve_limited(assumptions=[d[i] for i in S])
            nq+=1
            if ans is True:
                print("order:",first,step,flush=True)
                verify(s.get_model(),d,H,col)
            if ans is None:
                return False
            core=set(s.get_core() or [])
            assert core.issubset({d[i] for i in S})
            ruled=allbits
            for i in S:
                if d[i] in core:
                    ruled &= has[i]
            rem &= ~ruled
            if core:
                # A proved consequence, not a heuristic ban.
                s.add_clause([-x for x in sorted(core)])
            return True
        query((),3000)
        pending=rem
        while pending and monotonic()<stop:
            bit=pending&-pending
            j=bit.bit_length()-1
            Q=quartets[j]
            for k,budget in ((1,160),(2,180),(3,250),(4,3600)):
                candidates=[]
                for S in combinations(Q,k):
                    if S in tried:
                        continue
                    cover=rem
                    for i in S:
                        cover &= has[i]
                    candidates.append((cover.bit_count(),S))
                if not candidates:
                    continue
                count,S=max(candidates)
                if k<4 and count<=1:
                    continue
                tried.add(S)
                if query(S,budget):
                    break
            pending=(pending^bit)&rem
            if nq and nq%257==0 and rem:
                query((),800)
                pending &= rem
        # If any exact quartets timed out, retry with all 39 deletion states
        # fixed, without treating any timeout as an exclusion.
        pending=rem
        while pending and monotonic()<stop:
            bit=pending&-pending
            j=bit.bit_length()-1
            Q=quartets[j]
            A=[d[i] if i in Q else -d[i] for i in range(N)]
            s.conf_budget(30000)
            res=s.solve_limited(assumptions=A)
            nq+=1
            if res is True:
                verify(s.get_model(),d,H,col)
            if res is False:
                rem &= ~bit
            pending ^= bit
    print("order",first,step,"AP",len(paths),"eligible",total,"joint UNSAT",
          total-rem.bit_count(),"unresolved",rem.bit_count(),"queries",nq,
          "seconds",round(monotonic()-begin,2),flush=True)
    if rem:
        # Compact replayable residual: bit j denotes quartet j in lexicographic
        # combinations(range(39),4), using little-endian bit order in each byte.
        residual=bytearray((len(D)+7)//8)
        while rem:
            bit=rem&-rem
            rem-=bit
            j=ix[bit.bit_length()-1]
            residual[j//8]|=1<<(j%8)
        payload=base64.b85encode(zlib.compress(residual,9)).decode()
        if len(payload)<=6500:
            print("residual",first,step,payload,flush=True)

# The six other positive-core orders were completely excluded in turn 4.
schedule=[(1,1,105),(2,1,43),(38,-1,12),(38,1,14),(7,-1,6),(34,-1,6),
          (7,1,6),(2,-1,9),(8,1,6),(6,-1,9),(6,1,6),(37,1,6),
          (37,-1,6),(36,1,6),(3,1,12),(5,-1,8),(4,1,6)]
for first,step,sec in schedule:
    if monotonic()>T0+270:
        break
    run(first,step,sec)
```
