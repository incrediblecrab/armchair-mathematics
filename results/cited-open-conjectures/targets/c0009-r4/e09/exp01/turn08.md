```python
from itertools import combinations
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Resolve the six outstanding cuts of 0^9 1^9 2^9, up to reflection.
# Split on the ACTUAL position of the intact middle clique, then the
# anchor. These splits do not restrict any otherwise free edge color.
N,D,M = 40,27,12
P=(0,9,1,8,2,7,3,6,4,5)
paths=(P,tuple(9-i for i in P))
start=monotonic()

class Formula:
    def __init__(self,n=0): self.n,self.cl=n,[]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l): self.cl.append(list(l))
    def both(self,*l):
        z=self.var()
        for v in l: self.add(-z,v)
        self.add(z,*[-v for v in l])
        return z

f=Formula()
E=[[0]*N for _ in range(N)]
for i,j in combinations(range(N),2):
    E[i][j]=E[j][i]=f.var()
L,R={},{}
for l in range(2,11):
    for d in range(l-1,N):
        for i in range(N-d):
            j=i+d
            for A,B,small,inner in ((L,R,(i,j-1),(i+1,j)),(R,L,(i+1,j),(i,j-1))):
                head=[f.var()] if l<10 else []
                f.add(E[i][j],*([-B[l-1,*inner]] if l>2 else []),*head)
                if head:
                    A[l,i,j]=head[0]
                    if (l,*small) in A: f.add(-A[l,*small],*head)
two={}
for i in range(N):
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in range(N):
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
for i in range(N):
    c=CardEnc.atleast([-E[i][j] for j in range(N) if i!=j],bound=12,
                      top_id=f.n,encoding=EncType.seqcounter)
    f.n=c.nv
    f.cl.extend(c.clauses)

def verify(model):
    positive={v for v in model if v>0}
    b=[[i!=j and E[i][j] in positive for j in range(N)] for i in range(N)]
    d=[[int(i!=j and not b[i][j]) for j in range(N)] for i in range(N)]
    for _ in range(3,11):
        d=[[sum(d[j][h] for h in range(min(i,j)+1,max(i,j)))
            if i!=j and not b[i][j] else 0 for j in range(N)] for i in range(N)]
    I=sum(d[i][j] for i,j in combinations(range(N),2))
    Rn=sum(d[j][i] for i,j in combinations(range(N),2))
    C=sum(b[a][v] and b[v][c] and b[c][d] and b[d][e] and b[e][a]
          for a,v,c,d,e in combinations(range(N),5))
    print("CANDIDATE upper triangular blue row masks, absolute bit indices:",
          [sum(1<<j for j in range(i+1,N) if b[i][j]) for i in range(N)],
          "I,R,C",I,Rn,C,flush=True)
    assert (I,Rn,C)==(0,0,0)
    raise SystemExit

def clauses(Q,order,x):
    subset=sorted(Q+[x],key=order.index)
    r=subset.index(x)
    for p in paths:
        t=p.index(r)
        yield [subset[p[z]] for z in (t-1,t+1) if 0<=z<10]

def avoids(order,red):
    n=len(order)
    right=[1]*n
    for i in reversed(range(n-1)):
        left=1
        for j in range(i+1,n):
            if red(order[i],order[j]):
                left,right[j]=max(left,1+right[j]),max(right[j],1+left)
                if max(left,right[j])>=10: return False
    return True

def build(k):
    base=list(range(k,D))+[D]+list(range(k))
    m=len(base)
    Q=[list(range(v,v+9)) for v in (0,9,18)]
    gaps={}
    for h in range(m+1):
        order=base[:h]+[m]+base[h:]
        t=k+h if h<=D-k else h-(D-k+1)
        for blue in (set(range(t)),set(range(t,D))):
            if any(not blue.intersection(q) for q in Q): continue
            def red(u,v):
                u,v=sorted((u,v))
                return (v==m and u not in blue) or (v<D and u//9==v//9)
            if avoids(order,red):
                assert h not in gaps
                gaps[h]=blue
    # In each nonempty core segment between two viable gaps the number
    # of preceding outsiders is constant. Use ONE threshold vector per
    # segment, not a separate placement grid for each of its vertices.
    g=Formula(f.n)
    breaks=sorted({0,m,*gaps})
    vseg={}
    for seg,(a,b) in enumerate(zip(breaks,breaks[1:])):
        for j in range(a,b): vseg[j]=seg
    ns=len(breaks)-1
    before=[[g.var() for x in range(M)] for s in range(ns)]
    for s,row in enumerate(before):
        for x,z in enumerate(row):
            if x: g.add(-z,row[x-1])
            if s: g.add(-before[s-1][x],z)
            if s==0 and 0 not in gaps: g.add(-z)
            if s==ns-1 and m not in gaps: g.add(z)
    F=[[g.both(*([row[t-1]] if t else []),*([-row[t]] if t<M else []))
        for t in range(M+1)] for row in before]
    for row in F: g.add(*row)
    A=[[g.var() for i in range(N)] for u in range(m)]
    for j,u in enumerate(base):
        for t,z in enumerate(F[vseg[j]]):
            p=j+t
            for i,v in enumerate(A[u]):
                if i==p: g.add(-z,-v)
                else:
                    g.add(-z,-v,E[p][i])
                    g.add(-z,v,-E[p][i])
    # Named core colors with no forward increasing edge fixed unless
    # forced by a red clique, its outsider clauses, or a genuine rank.
    def corecl(j,vs,sign=True):
        for t,z in enumerate(F[vseg[j]]):
            g.add(-z,*[(1 if sign else -1)*A[v][j+t] for v in vs])
    for j,u in enumerate(base):
        if u!=D:
            corecl(j,[D])
            for v in Q[u//9]:
                if v!=u: corecl(j,[v],False)
            if u>=9: corecl(j,Q[u//9-1])
        for q in Q:
            if u not in q:
                for vs in clauses(q,base,u): corecl(j,vs)
    for h,blue in gaps.items():
        order=base[:h]+[m]+base[h:]
        for x in range(M):
            z=g.both(*([-before[vseg[h-1]][x]] if h else []),
                     *([before[vseg[h]][x]] if h<m else []))
            p=x+h
            for u in range(m):
                if u not in blue: g.add(-z,-A[u][p])
            for q in Q:
                for vs in clauses(q,order,m): g.add(-z,*[A[u][p] for u in vs])
    # Record the same placement variable once even if two named vertices
    # occupy one rigid segment.
    named=lambda u:F[vseg[base.index(u)]]
    return g,named(9),named(D),F,base,vseg,breaks

def ask(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if ans: verify(s.get_model())
    return ans

for k in (0,1,2):
    g,B,A,F,base,seg,br=build(k)
    deadline=start+89*(k+1)
    print("cut",k,"rigid linear segments",list(zip(br,br[1:])),flush=True)
    open_leaves=[]
    with Solver(name="g4",bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        counts=Counter()
        for b in (0,12,1,11,2,10,3,9,4,8,5,7,6):
            if ask(s,[B[b]],0.75) is False:
                counts["middle-only UNSAT"]+=1
                continue
            for a in range(b,M+1):
                ass=[B[b],A[a]]
                if ask(s,ass,0.22) is False: counts["middle+anchor UNSAT"]+=1
                else: open_leaves.append((b,a))
        print("first pass",dict(counts),"unresolved (before middle,before anchor)",open_leaves,
              "elapsed",round(monotonic()-start,1),flush=True)
        # Revisit remaining cells. Split on a segment between the two
        # named segments, preferring a balanced range of possible counts.
        left=[]
        jB=seg[base.index(9)]
        jA=seg[base.index(D)]
        for idx,(b,a) in enumerate(open_leaves):
            sec=max(0.1,(deadline-monotonic())/(len(open_leaves)-idx))
            ass=[B[b],A[a]]
            if ask(s,ass,min(2.0,sec*0.4)) is False:
                counts["retest UNSAT"]+=1
                continue
            cand=[(hi-lo,-abs(2*j-jA-jB),j,lo,hi) for j in range(len(F)) if j not in (jB,jA)
                  for lo,hi in [(0,b) if j<jB else (b,a) if j<jA else (a,M)]]
            _,_,j,lo,hi=max(cand)
            todo=[]
            for v in range(lo,hi+1):
                sec2=max(0.06,min(2.5,sec*0.55/(hi-lo+1)))
                if ask(s,ass+[F[j][v]],sec2) is not False: todo.append(v)
            if todo: left.append((b,a,br[j],todo))
            else: counts["split UNSAT"]+=1
        print("FINAL cut",k,"remaining cells (middle count, anchor count, core segment start, allowed counts):",
              left,"counts",dict(counts),"elapsed",round(monotonic()-start,1),flush=True)
```
