```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from math import comb, factorial, prod
from threading import Timer
import time, random
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

E=255
def sub(x,y):return x&y==x
def pts(g):return tuple(1<<i for i in range(8) if g>>i&1)
def masks(k):return [sum(c) for c in combinations(pts(E),k)]
Q=[(17<<i)|(17<<j) for i,j in combinations(range(4),2) if (i,j)!=(0,2)]
L=masks(2);H=sorted(Q+[h for h in masks(3) if not any(sub(h,q) for q in Q)])
G=L+H;fl=[0,*pts(E),*G,E];X=85
inc={l:[h for h in H if sub(l,h)] for l in L}
autos=[]
for pi in permutations(range(4)):
    if {pi[0],pi[2]}!={0,2}:continue
    for flip in product(range(2),repeat=4):
        im=[1<<(pi[i%4]+4*((i//4)^flip[i%4])) for i in range(8)]
        autos.append(tuple(sum(im[i] for i in range(8) if g>>i&1) for g in range(256)))
reps=sorted({min((f[l],f[k]) for f in autos) for l in L for k in L
             if not l&k and not set(inc[l])&set(inc[k])})
intervals=[];packs=[]
for U in fl:
    for g in fl:
        if U==g or not sub(U,g):continue
        ss=tuple(s for s in fl if s!=U and s!=g and sub(U,s) and sub(s,g))
        intervals.append((U,g,ss))
        ds=[s for s in ss if s in G]
        def extend(i,used,S):
            for j in range(i,len(ds)):
                s=ds[j]
                if not used&(s^U):extend(j+1,used|(s^U),S+(s,))
            if S and all(s in S or used&(s^U) for s in ds):
                packs.append((U,g,S))
        extend(0,0,())
assert len(intervals)==477
def vp(ht):
    V=1728-sum(ht[h]**3 for h in H);P=165-sum(comb(ht[h],3) for h in H)
    for l in L:
        x=ht[l];m=len(inc[l])-1;d=12+m*x-sum(ht[h] for h in inc[l])
        V+=m*x**3-3*d*x*x;P+=(1-d)*comb(x,2)+m*comb(x,3)
    return V,P

class CNF:
    def __init__(self):self.n=0;self.cl=[];self.one=self.new();self.cl.append([self.one])
    def new(self):self.n+=1;return self.n
    def gate(self,a,b,op):
        z=self.new()
        if op=='and':self.cl.extend([[-z,a],[-z,b],[z,-a,-b]])
        elif op=='or':self.cl.extend([[z,-a],[z,-b],[-z,a,b]])
        else:self.cl.extend([[-z,a,b],[-z,-a,-b],[z,-a,b],[z,a,-b]])
        return z
    def ge(self,terms,rhs,small):
        ls=[];ws=[]
        for x,w in terms.items():
            if w<0:rhs-=w;x=-x;w=-w
            if w:ls.append(x);ws.append(w)
        if rhs<=0:return
        if sum(ws)<rhs:self.cl.append([]);return
        if small:
            ix=sorted(range(len(ws)),key=ws.__getitem__,reverse=True)
            ls=[ls[i] for i in ix];ws=[ws[i] for i in ix]
            suffix=[sum(ws[i:]) for i in range(len(ws)+1)]
            @lru_cache(None)
            def node(i,r):
                if r<=0:return self.one
                if suffix[i]<r:return -self.one
                z=self.new();a=node(i+1,r);b=node(i+1,r-ws[i])
                self.cl.extend([[-z,ls[i],a],[-z,-ls[i],b]])
                return z
            self.cl.append([node(0,rhs)]);return
        n=sum(ws).bit_length()+1;bins=[[] for i in range(n+1)]
        for x,w in zip(ls,ws):
            for i in range(w.bit_length()):
                if w>>i&1:bins[i].append(x)
        result=[]
        for i in range(n):
            col=bins[i]
            while len(col)>=3:
                a,b,c=col.pop(),col.pop(),col.pop()
                col.append(self.gate(self.gate(a,b,"xor"),c,"xor"))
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

def independent(ht):
    proper=fl[1:-1]
    @lru_cache(None)
    def deg(ts):
        fs=sorted(set(ts),key=int.bit_count)
        if any(not sub(x,y) for x,y in zip(fs,fs[1:])):return 0
        if len(fs)==3:return 1
        g=next(x for x in fs if ts.count(x)>1);k=fs.index(g)
        u=0 if not k else fs[k-1];h=E if k+1==len(fs) else fs[k+1]
        i=pts(g^u)[0];j=pts(h^g)[0]
        rest=list(ts);rest.remove(g)
        return sum((int(bool(s&j))-int(bool(s&i)))*deg(tuple(sorted(rest+[s])))
                   for s in proper if s!=g and bool(s&i)!=bool(s&j))
    a={g:12*bool(g&1)-ht[g] for g in proper}
    V=sum((6//prod(factorial(n) for n in Counter(ts).values()))*prod(a[g] for g in ts)*deg(ts)
          for ts in combinations_with_replacement([g for g in proper if a[g]],3))
    # Simplicial K generators eta_F=1-[L_{Y_F}^{-1}]. Their monomial
    # Euler value is the dragon-Hall-Rado indicator, including repetitions.
    n={l:ht[l] for l in L}
    n.update({h:ht[h]-sum(ht[l] for l in L if sub(l,h)) for h in H})
    n[E]=12-sum(n.values());chi=1
    def rank(s):
        return min([4]+[0 if g==0 else 1 if g.bit_count()==1 else 2 if g in L else 3
                        for g in fl[:-1] if sub(s,g)])
    def binom(z,k):return prod(z-i for i in range(k))//factorial(k)
    for k in range(1,4):
        for ts in combinations_with_replacement([g for g in n if n[g]],k):
            good=True
            for j in range(1,k+1):
                for part in combinations(ts,j):
                    union=0
                    for g in part:union|=g
                    if rank(union)<=j:good=False;break
                if not good:break
            if good:chi+=(-1)**k*prod(binom(n[g],i) for g,i in Counter(ts).items())
    return V,-chi

def run(A,B,u,v,secs):
    s=12-u-v
    # The crossing-line cancellation in turn 17 bounds every residual
    # by s, independently of s. Test the actual 6..9 tallest-plane union.
    base={g:u*sub(A,g)+v*sub(B,g) for g in fl};base[E]=12
    gs=sorted(set(G)-{A,B});c=CNF()
    hi={g:min(s,9-base[g]) for g in gs}
    y={(g,i):c.new() for g in gs for i in range(1,hi[g]+1)}
    for g in gs:
        for i in range(2,hi[g]+1):c.cl.append([-y[g,i],y[g,i-1]])
    if not any(sub(g,X) and base[g] for g in G):
        c.cl.append([y[g,1] for g in gs if sub(g,X) and hi[g]])
    if max(base[h] for h in H)<6:
        c.cl.append([y[h,6-base[h]] for h in H if 6-base[h]<=hi[h]])
    for l in L:
        if l not in hi:continue
        for h in inc[l]:
            for i in range(1,hi[l]+1):
                c.cl.append([-y[l,i]]+([y[h,i]] if i<=hi[h] else []))
    # An order-encoded small integer sum. Only the forward implication
    # is needed: if its true sum is >=r the over-budget bit must be true.
    for U,g,ss in packs:
        m=len(ss)-1;fixed=base[g]+m*base[U]-sum(base[z] for z in ss)
        xs=[z for z in ss if hi.get(z,0)]
        rem=[sum(hi[z] for z in xs[i:]) for i in range(len(xs)+1)]
        if fixed>=rem[0]:continue
        @lru_cache(None)
        def over(i,r):
            if r<=0:return c.one
            if r>rem[i]:return -c.one
            z=xs[i]
            if i==len(xs)-1:return y[z,r]
            out=c.new()
            for j in range(min(r,hi[z])+1):
                tail=over(i+1,r-j)
                if tail==-c.one:continue
                c.cl.append([out]+([-y[z,j]] if j else [])+([-tail] if tail!=c.one else []))
            return out
        for gu in range(hi.get(g,0)+1):
            for uu in range((hi.get(U,0) if m else 0)+1):
                z=over(0,fixed+gu+m*uu+1)
                if z==-c.one:continue
                c.cl.append(([-z] if z!=c.one else [])+
                            ([y[g,gu+1]] if gu<hi.get(g,0) else [])+
                            ([y[U,uu+1]] if m and uu<hi.get(U,0) else []))
        over.cache_clear()
    # Expand exactly in threshold selectors. For a line l in an incident
    # plane h, residual e_h>=b_l, so products at j<=i equal the line bit.
    V0,P0=vp(base);V=Counter();P=Counter();conj={}
    for h in H:
        b=base[h]
        for j in range(1,hi[h]+1):
            V[y[h,j]]-=3*b*(2*j-1)+j**3-(j-1)**3
            P[y[h,j]]-=b*(j-1)+comb(j-1,2)
    for l in L:
        if l not in hi:continue
        m=len(inc[l])-1;a=12-sum(base[h] for h in inc[l])
        def unary(x):return m*x**3-3*(a+m*x)*x*x,(1-a-m*x)*comb(x,2)+m*comb(x,3)
        for i in range(1,hi[l]+1):
            k=y[l,i];v1,p1=unary(i);v2,p2=unary(i-1);V[k]+=v1-v2;P[k]+=p1-p2
            for h in inc[l]:
                V[k]+=3*(2*i-1)*min(i,hi[h]);P[k]+=(i-1)*min(i,hi[h])
                for j in range(i+1,hi[h]+1):
                    q=c.gate(k,y[h,j],"and");conj[q]=(k,y[h,j])
                    V[q]+=3*(2*i-1);P[q]+=i-1
    # Verify both selector polynomials against the supplied formulas
    # before allowing an unsatisfiability result to count.
    rng=random.Random(257*A+B+u)
    for _ in range(6):
        ht=base.copy()
        for h in H:ht[h]+=rng.randrange(hi[h]+1)
        for l in L:
            if l in hi:ht[l]+=rng.randrange(1+min(ht[h]-base[h] for h in inc[l]))
        val={k:(ht[g]-base[g]>=i) for (g,i),k in y.items()}
        val.update({q:val[k] and val[j] for q,(k,j) in conj.items()})
        assert vp(ht)==(V0+sum(z*val[k] for k,z in V.items()),P0+sum(z*val[k] for k,z in P.items()))
    c.ge(Counter({k:-z for k,z in P.items()}),P0+1,True)
    c.ge(V,1-V0,False)
    with Solver(name="g4",bootstrap_with=c.cl) as solver:
        end=time.monotonic()+secs;cuts=0
        while time.monotonic()<end:
            timer=Timer(max(.005,end-time.monotonic()),solver.interrupt);timer.start()
            try:res=solver.solve_limited(expect_interrupt=True)
            finally:timer.cancel();timer.join();solver.clear_interrupt()
            if res is None:return "unknown",cuts
            if not res:return "excluded",cuts
            pos={x for x in solver.get_model() if x>0}
            ht={g:base[g]+sum(y[g,i] in pos for i in range(1,hi.get(g,0)+1)) for g in fl}
            Vp,Pp=vp(ht);assert Vp>0 and Pp<0
            witness=[];reject=False
            for U,g,ss in intervals:
                qs=pts(g^U);budget=ht[g]-ht[U]
                S=[z for z in ss if ht[z]>ht[U]]
                if not S:
                    assert budget>=0
                    witness.append((U,g,[str(budget)]+["0"]*(len(qs)-1)));continue
                a=np.array([[int(bool(q&z)) for q in qs] for z in S])
                cost=np.array([ht[z]-ht[U] for z in S])
                lp=linprog(np.ones(len(qs)),A_ub=-a,b_ub=-cost,bounds=(0,None),method="highs")
                assert lp.success
                weights=[F(float(z)).limit_denominator(10000) for z in lp.x]
                assert min(weights)>=0 and all(sum(x for q,x in zip(qs,weights) if z&q)>=ht[z]-ht[U] for z in S)
                if sum(weights)<=budget:
                    weights[0]+=budget-sum(weights)
                    witness.append((U,g,list(map(str,weights))));continue
                dual=[F(float(-z)).limit_denominator(10000) for z in lp.ineqlin.marginals]
                assert min(dual)>=0 and all(sum(w for z,w in zip(S,dual) if z&q)<=1 for q in qs)
                slack=sum(w*(ht[z]-ht[U]) for w,z in zip(dual,S))-budget
                assert slack>0
                low={z:ht[z]-base[z] for z in S}
                for z,w in sorted(zip(S,dual),key=lambda sw:sw[1]):
                    while low[z] and slack>w:slack-=w;low[z]-=1
                clause=[-y[z,i] for z,i in low.items() if i]
                ig=ht[g]-base[g]
                if ig<hi.get(g,0):clause.append(y[g,ig+1])
                # Keep the lower endpoint's value fixed on this cut.
                iu=ht[U]-base[U]
                if iu:clause.append(-y[U,iu])
                if iu<hi.get(U,0):clause.append(y[U,iu+1])
                solver.add_clause(clause);cuts+=1;reject=True
            if not reject:
                assert independent(ht)==(Vp,Pp)
                print("CERTIFIED HIT",A,B,u,v,Vp,Pp,"heights",[(g,ht[g]) for g in G if ht[g]],
                      "all witnesses, increasing bit order",witness,flush=True)
                return "hit",cuts
        return "unknown",cuts

start=time.monotonic()
for u,v,secs in [(7,2,2.1),(6,3,2.1),(5,4,2.1),(6,2,1.3),(5,3,1.3),(4,4,1.3)]:
    status=Counter();unknown=[]
    for A,B in reps:
        if time.monotonic()-start>266:break
        outcome,n=run(A,B,u,v,secs);status[outcome]+=1;status["exact rational cuts"]+=n
        if outcome=="unknown":unknown.append((A,B))
        if outcome=="hit":break
    print("optional plane maximum 6..9, skew marks",u,v,"status",dict(status),
          "timed out",unknown,"elapsed",round(time.monotonic()-start,1),flush=True)
    if status["hit"] or time.monotonic()-start>266:break
```
