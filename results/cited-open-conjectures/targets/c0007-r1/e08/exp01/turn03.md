```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

# H and T are the numbers of consecutive head and tail witness levels
# available at a blue cell. Connecting witnesses gives H+T <= 3.
# At either end, levels 2 and 3 together have only 22+21 credit slots.
# For e=90-d, at most 4+d blue cells can have BOTH H<2 and T<2:
# each end misses at most d of its 43 high slots.
def profile(n,B):
    H,T = {},{}
    m,z = set(),set()
    for j in reversed(range(n)):
        u=v=False
        for i in range(j):
            if (i,j) not in B:
                continue
            if i in z:
                return None
            old=i in m
            H[i,j]=0 if not u else 1 if not old else 2 if not v else 3
            if v: z.add(i)
            if u: m.add(i)
            u,v=True,v or old
    m,z=set(),set()
    for j in range(n):
        u=v=False
        for i in reversed(range(j)):
            if (i,j) not in B:
                continue
            old=i in m
            T[i,j]=0 if not old else 1 if not u else 2 if i not in z else 3
            if u: z.add(i)
            m.add(i)
            u,v=u or old,v or T[i,j]==3
    return H,T

def hits(n,B):
    return (sum(all(p not in B for p in combinations(q,2))
                for q in combinations(range(n),5)),
            sum(all(p in B for p in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                for a,b,c,d,e,f in combinations(range(n),6)))

small=Counter()
pairs=list(combinations(range(6),2))
for mask in range(1<<15):
    B={p for k,p in enumerate(pairs) if mask>>k&1}
    P=profile(6,B)
    assert (P is None)==all(p in B for p in ((0,5),(1,5),(1,4),(2,4),(2,3)))
    if P is None: continue
    H,T=P
    assert all(H[p]+T[p]<=3 for p in B)
    assert all(sum(x==r for x in A.values())<=5-r
               for A in P for r in range(4))
    gaps=sum(H[p]<2 and T[p]<2 for p in B)
    assert gaps<=4+(14-len(B))
    if len(B)==14:
        small[tuple(sorted(p for p in B if H[p]<2 and T[p]<2))]+=1
print("six-vertex exact-budget-14 middle-gap sets (zero based):",dict(small),flush=True)

class Model:
    def __init__(self,n):
        self.n=n
        self.top=1
        self.cnf=[[1]]
        self.cache={}
        self.x={p:self.new() for p in combinations(range(n),2)}
        self.s=[{},{}]
        self.gaps={}
        self.make()
    def new(self):
        self.top+=1
        return self.top
    def add(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s): return
        s.discard(-1)
        self.cnf.append(list(s))
    def o(self,*l):
        s=set(l)
        if 1 in s or any(-i in s for i in s):return 1
        s.discard(-1)
        if not s:return -1
        if len(s)==1:return next(iter(s))
        key=tuple(sorted(s))
        if key not in self.cache:
            v=self.cache[key]=self.new()
            self.cnf.append([-v,*key])
            self.cnf.extend([v,-i] for i in key)
        return self.cache[key]
    def a(self,*l):return -self.o(*[-i for i in l])
    def atmost(self,ls,k):
        ls=list(ls)
        if k>=len(ls):return
        if k==0:
            for v in ls:self.add(-v)
            return
        f=CardEnc.atmost(ls,k,top_id=self.top,encoding=EncType.seqcounter)
        self.top=max(self.top,f.nv)
        self.cnf.extend(f.clauses)
    def atleast(self,ls,k):
        ls=list(ls)
        self.atmost([-i for i in ls],len(ls)-k)
    def make(self):
        n,x,o,a=self.n,self.x,self.o,self.a
        head={}
        m,z,D=[-1]*n,[-1]*n,[-1]*n
        self.badD=[[] for _ in range(n)]
        A=self.s[0]
        for j in reversed(range(1,n)):
            u=v=-1
            cut=[1,-1,-1,-1]
            C=[]
            for i in range(j):
                g=x[i,j]; old=m[i]; blocked=z[i]
                head[i,j]=(1,u,old,v,blocked)
                self.add(-g,-blocked)
                self.add(-blocked,-cut[3])
                for t,L in enumerate((18,12,5)):
                    if j-i>L:self.add(-blocked,-cut[t])
                for t in (1,2,3):
                    if cut[t]==-1:continue
                    for mid in combinations(range(i+1,j),3-t):
                        self.add(-cut[t],*(x[p] for p in combinations((i,*mid,j),2)))
                cut=[1]+[o(cut[t],a(blocked,cut[t-1])) for t in (1,2,3)]
                C.append(a(g,u,old,-v))
                D[i]=o(D[i],a(g,v,old))
                self.badD[i].append(a(g,v,-old))
                z[i]=o(blocked,a(g,v))
                m[i]=o(old,a(g,u))
                u,v=o(u,g),o(v,a(g,old))
            A[0,j]=u
            if 2<=j<=n-2:A[2,j]=o(*C)
        for i in range(1,n-1):A[1,i]=m[i]
        for i in range(2,n-2):
            A[3,i]=D[i]
            for w in self.badD[i]: self.add(-w,-D[i])

        m,z,R=[-1]*n,[-1]*n,[-1]*n
        A=self.s[1]
        for j in range(1,n):
            u=v=-1
            C2=[];C4=[]
            for i in reversed(range(j)):
                g=x[i,j]; old=m[i]; inward=z[i]
                H=head[i,j]
                T=(v,inward,u,old,1)
                for h,t in zip(H,T):self.add(-g,-h,-t)
                # Maximality is safe across the union of the three budgets:
                # adding any safe blue edge cannot introduce a red clique.
                self.add(g,*(a(h,t) for h,t in zip(H,T)))
                hi=a(H[1],H[2]); ti=a(old,u)
                self.gaps[i,j]=a(g,-hi,-ti)
                C2.append(a(g,old,-u))
                R[i]=o(R[i],a(g,old,u,-inward))
                C4.append(a(g,old,u,inward,-v))
                if (3,i) in self.s[0]:
                    d=self.s[0][3,i]
                    self.add(-d,-g,old,H[2])
                    self.add(-d,-g,old,H[3])
                z[i]=o(inward,a(g,u))
                m[i]=o(old,g)
                u,v=o(u,a(g,old)),o(v,a(g,inward))
            if j>=2:A[1,j]=o(*C2)
            if j>=4:
                A[3,j]=o(*C4)
                for i in range(j):
                    # Only the minimum can have a length-three tail.
                    # If the c4 slot is earned, that minimum earns it.
                    g=x[i,j]
                    self.add(-A[3,j],-g,head[i,j][1],-self.gaps[i,j])
        for i in range(n-1):A[0,i]=m[i]
        for i in range(n-3):A[2,i]=R[i]
        for q in combinations(range(n),5):
            self.add(*(x[p] for p in combinations(q,2)))
        self.inc=[[x[min(i,j),max(i,j)] for j in range(n) if i!=j] for i in range(n)]
        for row in self.inc:self.atleast(row,6)
    def budget(self,e):
        n=self.n;d=4*n-10-e
        for slots in self.s:
            assert Counter(r for r,i in slots)=={r:n-1-r for r in range(4)}
            miss=[-v for v in slots.values()]
            self.atmost(miss,d)
            if d:self.atleast(miss,d)
        self.atmost(self.gaps.values(),4+d)
        if d==0:
            # (1,2),(1,3) are forced by A2,C3. (24,25) is forced by
            # M24, and (23,25) by D23, which can only be earned at 24.
            # All four are geometrically incapable of either level 2.
            corners={(0,1),(0,2),(n-2,n-1),(n-3,n-1)}
            for p,l in self.gaps.items(): self.add(l if p in corners else -l)

def search():
    I=Model(25)
    base,top=len(I.cnf),I.top
    for budget,seconds in ((90,119),(89,58),(88,58)):
        del I.cnf[base:];I.top=top
        I.budget(budget)
        start=monotonic();ans=None
        with Solver(name='cadical195',bootstrap_with=I.cnf) as s:
            while ans is None and monotonic()-start<seconds:
                s.conf_budget(6000)
                ans=s.solve_limited()
            print("budget",budget,{True:"SAT",False:"UNSAT (unchecked)",None:"UNKNOWN"}[ans],
                  "seconds",round(monotonic()-start,1),"conflicts",s.accum_stats()["conflicts"],
                  "vars",I.top,"clauses",len(I.cnf),flush=True)
            if ans is True:
                pos=set(s.get_model())
                B={p for p,v in I.x.items() if v in pos}
                counts=hits(25,B)
                assert len(B)==budget and counts==(0,0)
                mask=sum(1<<k for k,p in enumerate(combinations(range(25),2)) if p not in B)
                print("red mask",hex(mask),"hits on 53130 five-sets and 177100 six-sets",counts,flush=True)
                return
search()
```
