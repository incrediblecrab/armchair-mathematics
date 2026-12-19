```python
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations, product
from collections import Counter, defaultdict
from functools import lru_cache
import time
from pysat.solvers import Cadical195

# Derive an arbitrary-order pruning constraint for the SAME opening search.
# Hold two cops at u,v, and put X = V \ (N[u] union N[v]). Only the
# third cop needs to move. A start x wins within two turns if for every
# r in X, either r is in N[x], or some d in N[x] covers N[r] intersect X.
#
# For small X this has an exact finite obstruction test at every order:
# retain one shortest path for each terminal pair in X (length <=4).
# Split repeated internal vertices into independent twins to give each
# path private internal labels. Projection sends every legal cop move
# back to a legal move, so a winning x in this witness also wins in G.
# P6-freeness survives splitting: P6 has no proper nontrivial module.
def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

P=[sum(1<<j for j in range(6) if abs(i-j)==1) for i in range(6)]
assert all(any((P[v]&s) not in (0,s) for v in bits(63^s))
           for s in range(1,63) if 2<=s.bit_count()<=5)

def paths(A,cap):
    out=[]
    def visit(p,avail):
        u=p[-1]
        if len(p)==6:
            if p[0]<u: out.append(p)
            return
        rest=avail&~(A[u]|(1<<u))
        for w in bits(avail&A[u]):
            visit(p+(w,),rest)
            if len(out)==cap: return
    F=(1<<len(A))-1
    for v in range(len(A)):
        visit((v,),F^(1<<v))
        if len(out)==cap: break
    return out

def metrics(k):
    I=list(comb(range(k),2)); order=[tuple(I.index(tuple(sorted((p[u],p[v])))) for u,v in I)
                                     for p in permutations(range(k))]
    ans=[]
    for D in product(range(1,5),repeat=len(I)):
        if any(D>tuple(D[i] for i in q) for q in order): continue
        d=[[0]*k for _ in range(k)]
        for (u,v),a in zip(I,D): d[u][v]=d[v][u]=a
        if all(d[i][j]<=d[i][t]+d[t][j] for i,j,t in permutations(range(k),3)): ans.append(D)
    return ans

class Local:
    def fresh(self): self.top+=1; return self.top

    def add(self,L):
        z=set(L)
        if 1 in z or any(-i in z for i in z): return
        self.s.add_clause(sorted(z-{-1},key=abs))

    def __init__(self,k,D):
        self.k=k; I=list(comb(range(k),2)); n=k+sum(e-1 for e in D)
        self.n=n; self.s=Cadical195(); self.s.add_clause([1]); self.top=1
        known={}; d=[[0]*k for _ in range(k)]
        for (i,j),e in zip(I,D): d[i][j]=d[j][i]=e
        loc=[{i:0} for i in range(k)]; ix=k
        for (i,j),e in zip(I,D):
            p=[i,*range(ix,ix+e-1),j]; ix+=e-1
            for t in range(1,e): loc.append({i:t,j:e-t})
            for h,b in comb(range(e+1),2):
                key=tuple(sorted((p[h],p[b])))
                allowed=(h+1==b)
                assert key not in known or known[key]==allowed
                known[key]=allowed
        assert ix==n
        self.d=d; self.loc=loc
        # All pairwise shortest-path distances on the terminals are known
        # in a real witness, even if an induced subgraph removes shortcuts.
        lo=[[max(abs(d[j][t]-q) for j,q in loc[x].items()) for t in range(k)] for x in range(n)]
        hi=[[min(d[j][t]+q for j,q in loc[x].items()) for t in range(k)] for x in range(n)]
        E=self.E=[[1]*n for _ in range(n)]
        for i,j in comb(range(n),2):
            far=any(lo[i][t]>hi[j][t]+1 or lo[j][t]>hi[i][t]+1 for t in range(k))
            if far: assert not known.get((i,j),False)
            a=(-1 if far else 1 if known.get((i,j)) else -1 if (i,j) in known else self.fresh())
            E[i][j]=E[j][i]=a
        for x in range(n):
            choices=[]
            for r in range(k):
                if E[x][r]==1: continue
                W=[w for w in range(k) if E[r][w]==1]
                q=self.fresh(); choices.append(q)
                self.add([-q,-E[x][r]])
                for dest in range(n):
                    if E[x][dest]!=-1:
                        self.add([-q,-E[x][dest],*(-E[dest][w] for w in W)])
            self.add(choices)

    def run(self,stop):
        count=0; pathcuts=0; shortcuts=0
        while time.monotonic()<stop:
            self.s.conf_budget(600); ok=self.s.solve_limited()
            if ok is None: continue
            if not ok: return "UNSAT",count,pathcuts,shortcuts,None
            M=self.s.get_model(); count+=1
            B=[sum(1<<j for j,z in enumerate(row) if z==1 or (z>1 and M[z-1]>0))
               for row in self.E]
            A=tuple(z^(1<<i) for i,z in enumerate(B))
            pp=paths(A,80)
            if pp:
                for p in pp:
                    self.add((-1 if j==i+1 else 1)*self.E[p[i]][p[j]] for i,j in comb(range(6),2))
                pathcuts+=len(pp); continue

            # Enforce the claimed terminal metric, not just its upper bounds.
            changed=False
            for s in range(self.k):
                prev={s:None}; layer=[s]
                for h in range(1,5):
                    nex=[]
                    for v in layer:
                        for w in bits(A[v]):
                            if w not in prev: prev[w]=v; nex.append(w)
                    layer=nex
                    for t in layer:
                        if t<self.k and h<self.d[s][t]:
                            p=[t]
                            while p[-1]!=s: p.append(prev[p[-1]])
                            self.add(-self.E[i][j] for i,j in zip(p,p[1:]))
                            shortcuts+=1; changed=True
            if changed: continue
            # Verify P6 absence independently by central edge enumeration.
            cnt=0
            for c,d in comb(range(self.n),2):
                if not A[c]>>d&1: continue
                for b in bits(A[c]&~B[d]):
                    for a in bits(A[b]&~(B[c]|B[d])):
                        for e in bits(A[d]&~(B[a]|B[b]|B[c])):
                            cnt+=(A[e]&~(B[a]|B[b]|B[c]|B[d])).bit_count()
            assert not cnt
            m=(1<<self.k)-1
            badstarts=[]
            for x in range(self.n):
                badstarts.append([r for r in bits(m&~B[x])
                                  if all(B[r]&m&~B[d] for d in bits(B[x]))])
            assert all(badstarts)
            return "obstruction",count,pathcuts,shortcuts,A
        return "bounded",count,pathcuts,shortcuts,None

start=time.monotonic(); deadline=start+270
for k in (1,2,3,4):
    ds=sorted(metrics(k),key=lambda d:(sum(d),d))
    counts=Counter(); shape=defaultdict(Counter); possible=[]; unresolved=[]; sample={}
    for i,D in enumerate(ds):
        if time.monotonic()>=deadline:
            unresolved.extend(ds[i:]); break
        q=Local(k,D)
        try:
            status,seen,pp,short,A=q.run(min(deadline,time.monotonic()+max(
                0.6,min(18,(deadline-time.monotonic())/(1+len(ds)-i))))) 
            counts[status]+=1; counts["models"]+=seen
            counts["path clauses"]+=pp; counts["metric clauses"]+=short
            I=list(comb(range(k),2))
            deg=tuple(sorted(sum(e==1 and v in p for p,e in zip(I,D)) for v in range(k)))
            shape[deg][status]+=1
            if status=="bounded": unresolved.append(D)
            elif status=="obstruction":
                possible.append(D)
                if deg not in sample: sample[deg]=(D,A)
        finally: q.s.delete()
    print("|X|",k,"terminal metrics",len(ds),dict(counts),
          "outcomes by induced degree sequence",dict((k,dict(v)) for k,v in shape.items()),
          "unresolved",unresolved,"elapsed",round(time.monotonic()-start,1),flush=True)
    print("metrics not excluded by two stationary cops",possible,
          "first local witness of each shape (NOT a three-cop evasion certificate)",sample,flush=True)
```


