```python
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction
from math import comb
from threading import Timer
import time, numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
try:
    from pysat.pb import PBEnc
except (ImportError, AssertionError):
    PBEnc=None

E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;fl=[0,*pts(E),*G,E]
inc={l:[h for h in H if sub(l,h)] for l in L}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if s>>i&1) for s in range(256)))
reps=sorted({min((f[l],f[k]) for f in autos) for l in L for k in L
             if not l&k and not set(inc[l])&set(inc[k])})
intervals=[]
packs=[]
for u in fl:
    for g in fl:
        if u==g or not sub(u,g):continue
        ss=tuple(s for s in G if u!=s!=g and sub(u,s) and sub(s,g))
        if not ss:continue
        intervals.append((u,g,ss))
        # Demands with disjoint differences; maximal packings suffice
        # under monotonicity. Smaller packings are valid too.
        def extend(i,used,S):
            for j in range(i,len(ss)):
                s=ss[j]
                if not used&(s^u):extend(j+1,used|(s^u),S+(s,))
            if S and all(s in S or used&(s^u) for s in ss):
                packs.append((u,g,S))
        extend(0,0,())
print("maximal packing rows",len(packs),"PB backend",bool(PBEnc),flush=True)

class CNF:
    def __init__(self):self.n=0;self.cl=[];self.one=self.new();self.cl.append([self.one])
    def new(self):self.n+=1;return self.n
    def gate(self,a,b,op):
        z=self.new()
        if op=='and':self.cl.extend([[-z,a],[-z,b],[z,-a,-b]])
        elif op=='or':self.cl.extend([[z,-a],[z,-b],[-z,a,b]])
        else:self.cl.extend([[-z,a,b],[-z,-a,-b],[z,-a,b],[z,a,-b]])
        return z
    def ge(self,terms,rhs,small=False):
        ls=[];ws=[]
        for x,w in terms.items():
            if w<0:rhs-=w;x=-x;w=-w
            if w:ls.append(x);ws.append(w)
        if rhs<=0:return
        if sum(ws)<rhs:self.cl.append([]);return
        if PBEnc is not None:
            e=PBEnc.atleast(lits=ls,weights=ws,bound=rhs,top_id=self.n)
            self.n=e.nv;self.cl+=e.clauses;return
        if small:
            suffix=[sum(ws[i:]) for i in range(len(ws)+1)]
            @lru_cache(None)
            def node(i,r):
                if r<=0:return self.one
                if suffix[i]<r:return -self.one
                z=self.new();a=node(i+1,r);b=node(i+1,r-ws[i])
                self.cl.extend([[-z,ls[i],a],[-z,-ls[i],b]])
                return z
            self.cl.append([node(0,rhs)]);return
        n=sum(ws).bit_length()+1
        bins=[[] for i in range(n+1)]
        for x,w in zip(ls,ws):
            for i in range(w.bit_length()):
                if w>>i&1:bins[i].append(x)
        result=[]
        for i in range(n):
            col=bins[i]
            while len(col)>=3:
                a,b,c=col.pop(),col.pop(),col.pop()
                z=self.gate(a,b,"xor")
                col.append(self.gate(z,c,"xor"))
                v=self.new()
                for x,y in ((a,b),(b,c),(a,c)):
                    self.cl.extend([[-x,-y,v],[x,y,-v]])
                bins[i+1].append(v)
            if len(col)==2:
                a,b=col;result.append(self.gate(a,b,"xor"));bins[i+1].append(self.gate(a,b,"and"))
            else:result.append(col[0] if col else -self.one)
        ok=self.one
        for i,x in enumerate(result):
            ok=self.gate(x,ok,"and" if rhs>>i&1 else "or")
        self.cl.append([ok])

def experiment(A,B,u,v,seconds):
    base={g:u*sub(A,g)+v*sub(B,g) for g in fl};base[E]=12
    c=CNF()
    elig=set(G)-{A,B}
    y={(g,j):c.new() for g in sorted(elig) for j in (1,2)}
    for g in elig:
        c.cl.append([-y[g,2],y[g,1]])
        for i in (1,2):
            if base[g]+i>9:c.cl.append([-y[g,i]])
    if not any(sub(g,85) and base[g] for g in G):
        c.cl.append([y[g,1] for g in elig if sub(g,85)])
    # Residual two-box and monotonicity from turn 17, including pencil planes.
    for l in L:
        if l not in elig:continue
        for h in inc[l]:
            for i in (1,2):c.cl.append([-y[l,i],y[h,i]])
    clauses=set()
    for U,g,ss in packs:
        m=len(ss)-1
        fixed=base[g]+m*base[U]-sum(base[s] for s in ss)
        xs=[s for s in ss if s in elig]
        for gu in range(3 if g in elig else 1):
            for uu in range(3 if U in elig and m else 1):
                cap=fixed+gu+m*uu
                if cap>=2*len(xs):continue
                prefix=([y[g,gu+1]] if g in elig and gu<2 else [])+(
                    [y[U,uu+1]] if U in elig and m and uu<2 else [])
                # It suffices to forbid each partial threshold assignment
                # with total exactly cap+1.
                def forbid(i,left,lits):
                    if left<=0:
                        clauses.add(tuple(sorted(lits+prefix)));return
                    if 2*(len(xs)-i)<left:return
                    forbid(i+1,left,lits)
                    for k in range(1,min(2,left)+1):
                        forbid(i+1,left-k,lits+[-y[xs[i],k]])
                forbid(0,cap+1,[])
    c.cl.extend(clauses)
    V=Counter();negP=Counter()
    for h in H:
        V[y[h,1]]-=1+3*base[h]
        V[y[h,2]]-=7+9*base[h]
        negP[y[h,2]]+=base[h]
    for l in L:
        if l not in elig:continue
        m=len(inc[l])-1
        s=sum(x for mark,x in [(A,u),(B,v)] if not set(inc[mark])&set(inc[l]))
        coef=m-3-3*s
        V[y[l,1]]+=coef
        V[y[l,2]]+=8*m-12*s-coef-3*(m+1)
        negP[y[l,2]]+=s-1
        for h in inc[l]:
            V[c.gate(y[l,1],y[h,2],"and")]+=3
    c.ge(negP,u*v+1,small=True)
    c.ge(V,1-(128+12*u*v))
    cuts=0
    with Solver(name="g4",bootstrap_with=c.cl) as solver:
        end=time.monotonic()+seconds
        while time.monotonic()<end:
            timer=Timer(max(.005,end-time.monotonic()),solver.interrupt)
            timer.start()
            try:res=solver.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join();solver.clear_interrupt()
            if res is None:return "unknown",cuts
            if not res:return "excluded",cuts
            pos={x for x in solver.get_model() if x>0}
            ht={g:base[g]+sum(y[g,i] in pos for i in (1,2)) if g in elig else base[g] for g in fl}
            V0=1728-sum(ht[h]**3 for h in H);P0=165-sum(comb(ht[h],3) for h in H)
            for l in L:
                x=ht[l];m=len(inc[l])-1;d=12+m*x-sum(ht[h] for h in inc[l])
                V0+=m*x**3-3*d*x*x;P0+=(1-d)*comb(x,2)+m*comb(x,3)
            assert V0>0 and P0<0,(V0,P0)
            rejected=False
            for U,g,ss in intervals:
                # The only nonredundant simultaneous tests not already in
                # the CNF are empty/point to E and empty to a plane.
                if not ((g==E and U.bit_count()<=1) or (U==0 and g in H)):continue
                qs=pts(g^U)
                S=[s for s in ss if ht[s]>ht[U]]
                if not S:continue
                mat=np.array([[int(bool(q&s)) for s in S] for q in qs])
                rhs=[ht[s]-ht[U] for s in S]
                dual=linprog(-np.array(rhs),A_ub=mat,b_ub=np.ones(len(qs)),bounds=(0,None),method="highs")
                assert dual.success
                weights=[Fraction(float(x)).limit_denominator(10000) for x in dual.x]
                assert min(weights)>=0 and all(sum(w for s,w in zip(S,weights) if s&q)<=1 for q in qs)
                slack=sum(a*w for a,w in zip(rhs,weights))-(ht[g]-ht[U])
                if slack<=0:continue
                assert U==0 or U in pts(E)
                lower={s:ht[s]-base[s] for s in S}
                for s,w in sorted(zip(S,weights),key=lambda sw:sw[1]):
                    while lower[s] and slack>w:
                        slack-=w;lower[s]-=1
                clause=[-y[s,k] for s,k in lower.items() if k]
                if g in elig and ht[g]-base[g]<2:clause.append(y[g,ht[g]-base[g]+1])
                solver.add_clause(clause);cuts+=1;rejected=True
            if not rejected:
                print("CHECK INDEPENDENTLY",A,B,u,v,V0,P0,[(g,ht[g]) for g in G if ht[g]],flush=True)
                return "candidate",cuts
    return "unknown",cuts

start=time.monotonic()
for u,v in [(8,2),(7,3),(6,4),(5,5)]:
    result=Counter();left=[]
    for A,B in reps:
        if time.monotonic()-start>266:break
        outcome,n=experiment(A,B,u,v,2.1)
        result[outcome]+=1;result["rational cuts"]+=n
        if outcome!="excluded":left.append((A,B,outcome))
    print("line heights",u,v,"counts",dict(result),"open",left,
          "elapsed",round(time.monotonic()-start,1),flush=True)
```
