```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Residual cells for cut 0 of 0^9 1^9 2^9. Use actual positions, and add
# a matching consequence not used in the previous runs. Between consecutive
# full levels Hall holds: a deficient set plus its nonneighbors in the
# next level would be a red K10. Hence there are nine vertex-disjoint blue
# chains Q0 -> Q1 -> Q2. A blue edge xy cannot close any of these chains
# into a perimeter. In an appropriate interval disjoint from x,y, ten
# incidences to the nine starts/ends already force such a closure.
N=40
V=range(N)
P=(0,9,1,8,2,7,3,6,4,5)
paths=(P,tuple(9-i for i in P))
start=monotonic()

class F:
    def __init__(self,n=0):
        self.n=n
        self.cl=[]
    def var(self):
        self.n+=1
        return self.n
    def add(self,*l):
        self.cl.append(list(l))
    def both(self,x,y):
        z=self.var()
        self.cl.extend(([-z,x],[-z,y],[-x,-y,z]))
        return z
    def atleast(self,l,k):
        enc=CardEnc.atleast(l,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.n=enc.nv
        self.cl.extend(enc.clauses)
    def thresholds(self,l):
        row=[]
        for x in l:
            nxt=[]
            for t in range(1,min(9,len(row)+1)+1):
                z=self.var()
                if t<=len(row): self.add(-row[t-1],z)
                self.add(-x,*([-row[t-2]] if t>1 else []),z)
                nxt.append(z)
            row=nxt
        return row

f=F()
E=[[0]*N for _ in V]
for i,j in combinations(V,2):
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
for i in V:
    for j in range(i+2,N):
        z=two[i,j]=f.var()
        for h in range(i+1,j): f.add(-E[i][h],-E[h][j],z)
for i in V:
    for j in range(i+4,N):
        for h in range(i+2,j-1): f.add(-E[i][j],-two[i,h],-two[h,j])
for i in V:
    f.atleast([-E[i][j] for j in V if j!=i],12)

def verify(model):
    positive={v for v in model if v>0}
    B=[[i!=j and E[i][j] in positive for j in V] for i in V]
    t=[[int(i!=j and not B[i][j]) for j in V] for i in V]
    for _ in range(3,11):
        t=[[sum(t[j][h] for h in range(min(i,j)+1,max(i,j)))
            if i!=j and not B[i][j] else 0 for j in V] for i in V]
    I=sum(t[i][j] for i,j in combinations(V,2))
    Rn=sum(t[j][i] for i,j in combinations(V,2))
    C=sum(B[a][b] and B[b][c] and B[c][d] and B[d][e] and B[e][a]
          for a,b,c,d,e in combinations(V,5))
    print("CANDIDATE blue upper-triangle masks, absolute bit indices:",
          [sum(1<<j for j in range(i+1,N) if B[i][j]) for i in V],
          "I,R,C",I,Rn,C,flush=True)
    assert (I,Rn,C)==(0,0,0)
    raise SystemExit

def build(b,a,allowed):
    g=F(f.n)
    anchor=27+a
    M=list(range(b+9,b+18))
    ls=list(range(4+b))
    rs=list(range(23+b,anchor))
    fixed0=list(range(4+b,9+b))
    fixed2=list(range(18+b,23+b))
    for j in fixed0+M+fixed2: g.add(E[anchor][j])
    for j in range(anchor+1,N): g.add(-E[anchor][j])

    def clique(q,z=None):
        guard=[] if z is None else [-z]
        for i,j in combinations(q,2): g.add(*guard,-E[i][j])
        for x in V:
            if x in q: continue
            ss=sorted([*q,x])
            r=ss.index(x)
            clauses=set()
            for p in paths:
                t=p.index(r)
                clauses.add(tuple(sorted(E[x][ss[p[h]]] for h in (t-1,t+1) if 0<=h<10)))
            for c in clauses:
                if not any(set(cc)<set(c) for cc in clauses):
                    g.add(*guard,*c)
    clique(M)
    opts=[]
    for side,fixed,left in ((ls,fixed0,True),(rs,fixed2,False)):
        choices=[]
        for c in combinations(side,4):
            if left and c[-1]-3 not in allowed: continue
            z=g.var()
            choices.append((z,c))
            cq=sorted(list(c)+fixed)
            clique(cq,z)
            for x in side:
                g.add(-z,(1 if x in c else -1)*E[anchor][x])
                if x not in c:
                    for y in c:
                        if (left and y<x) or (not left and y>x):
                            g.add(-z,-E[x][y])
            # Full levels and Hall also force a predecessor and successor
            # in every neighboring level, including at the endpoints.
            for x in M: g.add(-z,*[E[x][y] for y in cq])
            for y in cq: g.add(-z,*[E[x][y] for x in M])
        g.add(*[z for z,c in choices])
        # Reverse channel: actual core-membership literals identify the choice.
        for x in side:
            g.add(-E[anchor][x],*[z for z,c in choices if x in c])
            g.add(E[anchor][x],*[z for z,c in choices if x not in c])
        opts.append(choices)

    pivot=M[4]
    def group(x,candidates,variable,test):
        lits=[]
        for y in candidates:
            if x==y or not test(y): continue
            if y in variable:
                if x==anchor: lits.append(E[x][y])
                else: lits.append(g.both(E[x][y],E[anchor][y]))
            else: lits.append(E[x][y])
        return g.thresholds(lits)
    G={}
    for x in V:
        if x<=pivot:
            G[x,"0>"]=group(x,ls+fixed0,ls,lambda y:y>x)
            G[x,"2"]=group(x,fixed2+rs,rs,lambda y:True)
        if x>=pivot:
            G[x,"2<"]=group(x,fixed2+rs,rs,lambda y:y<x)
            G[x,"0"]=group(x,ls+fixed0,ls,lambda y:True)
    for x,y in combinations(V,2):
        if y<=pivot: A,B=G[y,"0>"],G[x,"2"]
        elif x>=pivot: A,B=G[y,"0"],G[x,"2<"]
        else: A,B=G[x,"0>"],G[y,"2<"]
        for t in range(1,10):
            if len(A)>=t and len(B)>=10-t:
                g.add(-E[x][y],-A[t-1],-B[9-t])
    return g,opts

def solve(s,ass,sec):
    timer=Timer(sec,s.interrupt)
    timer.start()
    try: ans=s.solve_limited(assumptions=ass,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    if ans: verify(s.get_model())
    return ans

cells=[(7,12,[7]),(6,7,[6])]+[(6,a,[5,6]) for a in range(8,12)]
for ic,(b,a,allowed) in enumerate(cells):
    g,(left,right)=build(b,a,allowed)
    deadline=start+45*(ic+1)
    with Solver(name="g4",bootstrap_with=f.cl) as s:
        s.append_formula(g.cl)
        print("cell",b,a,allowed,"left/right clique alternatives",len(left),len(right),flush=True)
        if solve(s,[],min(10,max(1,deadline-monotonic()))) is False:
            print("ALL UNSAT without splitting",flush=True)
            continue
        # Branch on the smaller side; all placements on the opposite side
        # stay free. If needed, subdivide only the unresolved alternatives.
        small,large=(left,right) if len(left)<len(right) else (right,left)
        unresolved=[]
        for j,(z,c) in enumerate(small):
            sec=max(.035,min(1.0,(deadline-monotonic())*.6/(len(small)-j)))
            if solve(s,[z],sec) is not False:
                unresolved.append((z,c))
        if unresolved and monotonic()<deadline:
            ultimate=[]
            for j,(z,c) in enumerate(unresolved):
                sec=max(.035,min(2.0,(deadline-monotonic())/(len(unresolved)-j)))
                if solve(s,[z],sec) is not False: ultimate.append(c)
        else: ultimate=[c for z,c in unresolved]
        print("split side","left" if small is left else "right",
              "excluded",len(small)-len(ultimate),"of",len(small),
              "remaining actual core four-tuples",ultimate,
              "elapsed",round(monotonic()-start,1),flush=True)
```
