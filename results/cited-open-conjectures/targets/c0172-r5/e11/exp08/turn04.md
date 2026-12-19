```python
from functools import lru_cache
from itertools import combinations as C, product
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
L = (0,1,2,3,4)
R = (0,9,8,7,6)
targets = {1,2,8,9}
chords = [(a,b) for a,b in C(range(5),2) if b>a+1]
def edge(a,b): return (min(a,b),max(a,b))
@lru_cache(None)
def poly(p):
    if len(p)<3: return ((),)
    return tuple(((p[0],p[k],p[-1]),)+u+v for k in range(1,len(p)-1)
                 for u in poly(p[:k+1]) for v in poly(p[k:]))
def disks(interior):
    p=tuple(range(10))
    if not interior:
        yield from poly(p)
        return
    for n in range(3,11):
        for ns in C(p,n):
            arcs=[tuple(i%10 for i in range(a,b+1))
                  for a,b in zip(ns,ns[1:]+(ns[0]+10,))]
            star=tuple((10,a[0],a[-1]) for a in arcs)
            for fs in product(*(poly(a) for a in arcs)):
                yield star+sum(fs,())
def sectors(n):
    for f in disks(n):
        E={edge(i,j) for t in f for i,j in C(t,2)}
        helper=({(1,7),(2,7)}<=E or {(3,8),(3,9)}<=E)
        cross=any((i,j) in E for i in (1,2) for j in (8,9))
        if not (cross or (helper and not n)): continue
        def mask(s):
            return sum(1<<k for k,(a,b) in enumerate(chords) if edge(s[a],s[b]) in E)
        marks=tuple(t for t in f if targets.isdisjoint(t))
        N=[set() for _ in range(10+n)]
        for a,b in E: N[a].add(b); N[b].add(a)
        features={('n',v,tuple(sorted(W))) for v,W in enumerate(N)}
        features.update(('e',*edge(i,j)) for t in marks for i,j in C(t,2))
        yield mask(L),mask(R),features,f,marks,helper,cross
def mp(i):
    j=(i+1)%3
    return (0,1+4*i,2+4*i,3+4*i,4+4*i,13+i,4+4*j,3+4*j,2+4*j,1+4*j,16+i)
def color(v,c): return 1+4*v+c
def colorvars(S,V):
    for v in V:
        Q=[color(v,c) for c in range(4)]
        S.add_clause(Q)
        for a,b in C(Q,2): S.add_clause([-a,-b])
    S.add_clause([color(0,0)])
def direct(ss,selection=None):
    N={}; rainbow=[]
    for i,(_,_,features,_,marks,*_) in enumerate(ss):
        p=mp(i)
        for t in features:
            if t[0]=='n':
                _,v,W=t
                N.setdefault(p[v],set()).update(p[a] for a in W)
        rainbow.extend(tuple(p[a] for a in t) for k,t in enumerate(marks)
                       if selection is None or selection[i]>>k&1)
    if selection is not None:
        for v,t in enumerate(rainbow,19):
            N[v]=set(t)
            for a in t: N[a].add(v)
    with Solver(name='g3') as S:
        colorvars(S,N)
        for v,W in N.items():
            for bad in C(range(4),min(3,len(W))-1):
                S.add_clause([color(a,c) for a in W for c in range(4) if c not in bad])
        for t in rainbow:
            for a,b in C(t,2):
                for c in range(4): S.add_clause([-color(a,c),-color(b,c)])
        if not S.solve(): return False
        m=set(S.get_model())
    col={a:next(c for c in range(4) if color(a,c) in m) for a in N}
    assert all(len({col[w] for w in W})>=min(3,len(W)) for W in N.values())
    assert all(len({col[w] for w in t})==3 for t in rainbow)
    return True

class Boxes:
    def __init__(self,ss):
        self.ss=ss
        self.S=S=Solver(name='g3')
        colorvars(S,range(19))
        top=76
        self.full=(1<<len(ss))-1
        self.lr=[Counter(),Counter()]
        F=Counter()
        for k,s in enumerate(ss):
            b=1<<k
            for t in s[2]: F[t]|=b
            for j in (0,1):
                for i in range(6):
                    if s[j]>>i&1: self.lr[j][i]|=b
        self.slot=[[] for _ in range(3)]
        self.members={}; supplies={}
        for i in range(3):
            p=mp(i)
            for t,m in sorted(F.items()):
                top+=1; a=top
                self.slot[i].append((a,m))
                self.members[a]=i,m
                if t[0]=='e':
                    _,u,v=t
                    for c in range(4): S.add_clause([-a,-color(p[u],c),-color(p[v],c)])
                else:
                    _,v,W=t
                    private=v in (5,10)
                    d=min(3,len(W)) if private else 3
                    for bad in C(range(4),d-1):
                        prefix=[-a]
                        if not private:
                            D=supplies.setdefault((p[v],bad),{})
                            if i not in D: top+=1; D[i]=top
                            prefix.append(-D[i])
                        S.add_clause(prefix+[color(p[u],c) for u in W for c in range(4) if c not in bad])
        for D in supplies.values(): S.add_clause(list(D.values()))
        self.calls=Counter(); self.cache=set(); self.active=[{} for _ in range(3)]; self.bad=None
    def solve(self,D,end):
        if monotonic()>end: raise TimeoutError
        key=min(D,D[1:]+D[:1],D[2:]+D[:2])
        if key in self.cache:
            self.calls['cache']+=1
            return
        sizes=tuple(d.bit_count() for d in D)
        for i in range(3):
            if any(not(D[i]&~self.lr[1][k]) and not(D[(i+1)%3]&~self.lr[0][k]) for k in range(6)):
                self.calls['invalid']+=1; self.cache.add(key)
                return
        ass=[]
        for i,d in enumerate(D):
            A=self.active[i]
            if d not in A: A[d]=[a for a,m in self.slot[i] if d&m]
            ass.extend(A[d])
        if self.S.solve(assumptions=ass):
            self.calls['witness']+=1; self.cache.add(key)
            return
        cand=[]
        for a in self.S.get_core():
            i,m=self.members[a]; hit=m&D[i]; k=hit.bit_count(); n=sizes[i]
            if 0<k<n: cand.append((min(k,n-k)/n,n,i,hit))
        if not cand:
            for a in bits(D[0]):
                for b in bits(D[1]):
                    if self.ss[a][1]&self.ss[b][0]: continue
                    for c in bits(D[2]):
                        if not(self.ss[b][1]&self.ss[c][0] or self.ss[c][1]&self.ss[a][0]):
                            self.bad=(a,b,c)
                            raise ValueError
            self.calls['invalid']+=1; self.cache.add(key)
            return
        self.calls['split']+=1
        _,_,i,hit=max(cand)
        for part in (hit,D[i]^hit):
            self.solve(D[:i]+(part,)+D[i+1:],end)
        self.cache.add(key)
def bits(d):
    while d:
        b=d&-d; yield b.bit_length()-1; d-=b
def attempt(name,ss,end):
    t=monotonic(); B=Boxes(ss); status='COVERED'
    try: B.solve((B.full,)*3,end)
    except TimeoutError: status='TIME LIMIT'
    except ValueError: status='UNIVERSAL FAILURE'
    print(name,status,len(ss),dict(B.calls),'seconds',round(monotonic()-t,2),flush=True)
    if B.bad is not None:
        S=[ss[i] for i in B.bad]
        print('bad faces',[s[3] for s in S],flush=True)
        assert not direct(S)
        fails=[]; tot=0
        for marks in product(*(range(1<<len(s[4])) for s in S)):
            tot+=1
            if not direct(S,marks): fails.append(marks)
        print('actual marking tests',tot,'failures',fails,flush=True)
    B.S.delete()
    return status

P=list(sectors(0))
H=[s for s in P if s[5]]
attempt('all helper orientations',H,start+55)
hist=Counter(); markcount=0; failures=[]
for s in sectors(1):
    if s[0]&s[1]: continue
    ok=direct([s]*3)
    hist[ok]+=1
    if ok: markcount+=1<<(3*len(s[4]))
    else: failures.append(s)
print('repeated interior cores',dict(hist),'mark triples certified',markcount,
      'elapsed',round(monotonic()-start,1),flush=True)
if failures: print('first repeated universal failure',failures[0][3],flush=True)
attempt('polygon union',P,min(start+280,monotonic()+145))
```
