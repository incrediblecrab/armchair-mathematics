```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
import time
from pysat.solvers import Cadical195
from pysat.card import ITotalizer

# Arbitrary-order necessary-condition search. Distinguish starts 6 and 7
# surviving (0,1,3) and (0,3,6), respectively. The opposite pair 0,3
# dominates the root, so both starts are exterior and necessarily distinct.
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x^=b

def extend(A,t):
    h=len(A)
    return tuple(z|(((t>>i)&1)<<h) for i,z in enumerate(A))+(t,)

def signature(A,I):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(I,2)))

# If the last vertex is the new vertex, tabulate exactly the forbidden
# neighborhoods on each labeled five-subset.
bad={}
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]):
        E[i]|=1<<j; E[j]|=1<<i
    bad.setdefault(signature(E,range(5)),set()).add(E[5])

@lru_cache(None)
def column(h,j):
    b=1<<j
    return (((1<<(1<<h))-1)//((1<<(2*b))-1))*(((1<<b)-1)<<b)

@lru_cache(None)
def exact_projection(h,I,t):
    z=(1<<(1<<h))-1
    for j,i in enumerate(I):
        c=column(h,i)
        z &= c if t>>j&1 else ~c
    return z

def options(A):
    h=len(A); z=(1<<(1<<h))-1
    for I in combinations(range(h),5):
        for t in bad.get(signature(A,I),()):
            z &= ~exact_projection(h,I,t)
    return z

def pair_options(A,G):
    h=len(A); width=1<<h
    tables=[]
    for I in combinations(range(h),4):
        rows=[]
        for m in range(16):
            four=tuple(sum(((A[i]>>j)&1)<<k for k,j in enumerate(I)) for i in I)
            code=signature(extend(four,m),range(5))
            forbidden=0
            for z in bad.get(code,()):
                forbidden |= exact_projection(h,I,z&15)<<((z>>4)*width)
            rows.append(forbidden)
        tables.append((I,rows))
    no={}; yes={}
    for t in bits(G):
        U=G|(G<<width)
        for I,row in tables:
            m=sum(((t>>i)&1)<<k for k,i in enumerate(I))
            U &= ~row[m]
        no[t]=U&((1<<width)-1); yes[t]=U>>width
    assert all(((yes[t]>>u)&1)==((yes[u]>>t)&1) and
               ((no[t]>>u)&1)==((no[u]>>t)&1)
               for t,u in combinations(bits(G),2))
    t=next(bits(G))
    assert no[t]|(yes[t]<<width)==options(extend(A,t))
    return no,yes

class Relaxation:
    def fresh(self): self.top+=1; return self.top

    def add(self,L):
        self.s.add_clause(list(L))

    def occupied(self,P):
        if P not in self.ors:
            L=[self.var[t] for t in bits(P)]
            if len(L)==1: v=L[0]
            else:
                v=self.fresh()
                self.add([-v,*L])
            self.ors[P]=v
        return self.ors[P]

    def __init__(self,A):
        self.A=A; self.h=h=len(A); self.H=(1<<h)-1
        self.B=B=[z|1<<v for v,z in enumerate(A)]
        self.G=G=options(A); self.types=tuple(bits(G))
        self.top=0; self.s=Cadical195(); self.var={t:self.fresh() for t in self.types}
        self.ors={}; self.profiles={}; self.imposed=set(); self.calls=0
        self.no,self.yes=pair_options(A,G)
        for t,u in combinations(self.types,2):
            if not (self.no[t]|self.yes[t])>>u&1:
                self.add([-self.var[t],-self.var[u]])
        # Fold witnesses inside the core, and between every selected type
        # and a core vertex. Allow different members of one type where
        # necessary; this weakens the test but never deletes a real graph.
        for i,j in permutations(range(h),2):
            if not A[i]&~B[j]:
                self.add([self.occupied(G&column(h,i)&~column(h,j))])
        for t in self.types:
            for i in range(h):
                if not t&~B[i]:
                    self.add([-self.var[t],self.occupied(self.yes[t]&~column(h,i))])
                if not A[i]&~t:
                    self.add([-self.var[t],self.occupied(self.no[t]&column(h,i))])
        self.avoid={}; self.cover={}
        for D in combinations_with_replacement(range(h),3):
            m=sum(1<<i for i in set(D))
            if m in self.avoid: continue
            uncovered=G; covered=0
            for i in set(D):
                uncovered &= ~column(h,i); covered |= B[i]
            self.avoid[m]=uncovered; self.cover[m]=covered
        self.Cs=list(combinations_with_replacement(range(h),3))
        self.anchors={(0,1,3):6,(0,3,6):7}
        for C in self.anchors: self.impose(C)
        self.tot=ITotalizer(lits=list(self.var.values()),ubound=min(12,len(self.var)),
                            top_id=self.top)
        self.top=self.tot.top_id
        for L in self.tot.cnf.clauses: self.add(L)

    def profiles_for(self,C):
        if C in self.profiles: return self.profiles[C]
        h=self.h; G=self.G; B=self.B
        cm=sum(1<<i for i in set(C))
        dest={sum(1<<d for d in set(Q)) for Q in product(*(bits(B[c]) for c in C))}
        dest=[d for d in dest if d.bit_count()==3 or not any(d!=e and d&e==d for e in dest)]
        starts=([self.anchors[C]] if C in self.anchors else
                [*bits(self.H&~self.cover[cm]),*(h+t for t in bits(self.avoid[cm]))])
        profiles=set()
        for r in starts:
            ext=r>=h
            if ext: t=r-h; hood=t; witnesses=self.yes[t]; req={1<<t}
            else: hood=B[r]; witnesses=G&column(h,r); req=set()
            for d in dest:
                # A pass at an exterior start with no neighbor in D works.
                if (ext and not t&d) or hood&~self.cover[d]: continue
                need=self.avoid[d]&witnesses
                if not need: break
                req.add(need)
            else:
                small=[]
                for p in sorted(req,key=int.bit_count):
                    if not any(z&p==z for z in small): small.append(p)
                profiles.add(tuple(sorted(small)))
        self.profiles[C]=sorted(profiles,key=lambda z:(len(z),z))
        return self.profiles[C]

    def impose(self,C):
        self.imposed.add(C); choices=[]
        for needs in self.profiles_for(C):
            if not needs: return
            if len(needs)==1: choices.append(self.occupied(needs[0])); continue
            v=self.fresh(); choices.append(v)
            for P in needs: self.add([-v,self.occupied(P)])
        self.add(choices)

    def decision(self,bound,deadline):
        ass=[] if bound is None or bound>=len(self.tot.rhs) else [-self.tot.rhs[bound]]
        while time.monotonic()<deadline:
            self.s.conf_budget(600)
            ok=self.s.solve_limited(assumptions=ass); self.calls+=1
            if ok is None: continue
            if not ok: return False,None
            M=self.s.get_model()
            T=sum(1<<t for t,v in self.var.items() if M[v-1]>0)
            if bound is not None: assert T.bit_count()<=bound
            missing=[]
            for C in self.Cs:
                if C in self.imposed: continue
                if not any(all(z&T for z in p) for p in self.profiles_for(C)):
                    missing.append(C)
            if not missing: return True,tuple(bits(T))
            for C in missing[:4]: self.impose(C)
        return None,None

    def close(self):
        self.tot.delete(); self.s.delete()

root=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
cases=[]
for a in bits(options(root)):
    if a&11: continue  # 0,1,3
    K=extend(root,a)
    for b in bits(options(K)):
        if not b&73: cases.append((a,b,extend(K,b))) # 0,3,6
print("distinct labeled two-anchor cores",len(cases),flush=True)

start=time.monotonic(); hist=Counter(); core_results=[]; example=None
for idx,(a,b,A) in enumerate(cases):
    q=Relaxation(A)
    try:
        # First distinguish order-independent incompatibilities. Among
        # viable profiles minimize further occupied TYPES, a lower bound
        # on the number of additional vertices, not a realization.
        limit=min(start+273,time.monotonic()+max(2.0,(265-(time.monotonic()-start))/(len(cases)-idx)))
        ok,w=q.decision(None,limit)
        if ok is False: status="impossible at every order"
        elif ok is None: status="undecided"
        else:
            lo=0; hi=min(13,len(w))
            best=w
            while lo<hi:
                m=(lo+hi)//2
                sat,w=q.decision(m,limit)
                if sat is None: break
                if sat: hi=min(m,len(w)); best=w
                else: lo=m+1
            status=("minimum "+str(lo) if lo==hi and len(best)==lo else
                    "lower bound "+str(lo))
            if example is None or len(best)<len(example[2]):
                example=(a,b,best)
        hist[status]+=1; core_results.append((a,b,status))
        if (idx+1)%10==0 or idx+1==len(cases):
            print("processed",idx+1,"seconds",round(time.monotonic()-start,1),
                  "results",dict(hist),flush=True)
    finally: q.close()
    if time.monotonic()>start+273: break
print("core results (6-neighborhood masks of 6,7; these vertices are nonadjacent):",
      core_results,flush=True)
print("smallest relaxed witness seen: anchors, occupied 8-core adjacency types",example,
      "(NOT a graph or an evasion certificate)",flush=True)
```
