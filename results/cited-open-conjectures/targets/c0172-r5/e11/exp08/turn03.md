```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
Path("seambox.py").write_text(r'''
from seamjoin import *
from functools import reduce
from operator import or_
from time import monotonic

# A box is a Cartesian product of three sets of sectors. Find a single
# coloring valid throughout it, or split it using a conflicting assumption.
def features(s):
    f,E,m,l,r,*_=s
    N={}
    for a,b in E:
        N.setdefault(a,[]).append(b); N.setdefault(b,[]).append(a)
    F={('n',v,tuple(sorted(W))) for v,W in N.items()}
    F.update(('e',a,b) for t in m for a,b in (edge(i,j) for i,j in combinations(t,2)))
    return F

class Boxes:
    def __init__(self,ss):
        self.ss=ss
        self.S=S=Solver(name='g3')
        self.ids={}
        def var(t):
            if t not in self.ids: self.ids[t]=1+len(self.ids)
            return self.ids[t]
        def color(v,c): return var(('c',v,c))
        for v in range(19):
            vs=[color(v,c) for c in range(4)]
            S.add_clause(vs)
            for a,b in combinations(vs,2): S.add_clause([-a,-b])
        S.add_clause([color(0,0)])
        self.members={}
        self.lr=[{},{}]
        feats={}
        for k,s in enumerate(ss):
            for t in features(s): feats[t]=feats.get(t,0)|(1<<k)
            for lr in (0,1):
                for b in range(6):
                    if s[3+lr]>>b&1:
                        self.lr[lr][b]=self.lr[lr].get(b,0)|(1<<k)
        sides={}
        self.slot=[[] for _ in range(3)]
        for i in range(3):
            p=mp(i)
            for t,M in sorted(feats.items()):
                lit=var(('use',i,t)); self.members[lit]=(i,M)
                self.slot[i].append((lit,M))
                if t[0]=='e':
                    _,a,b=t
                    for c in range(4): S.add_clause([-lit,-color(p[a],c),-color(p[b],c)])
                else:
                    _,v,N=t
                    private=v in (5,10)
                    d=min(3,len(N)) if private else 3
                    for bad in combinations(range(4),d-1):
                        clause=[-lit]
                        if not private:
                            q=var(('supplies',p[v],bad,i))
                            sides.setdefault((p[v],bad),set()).add(q)
                            clause.append(-q)
                        clause.extend(color(p[a],c) for a in N for c in range(4) if c not in bad)
                        S.add_clause(clause)
        for Q in sides.values(): S.add_clause(sorted(Q))
        self.full=(1<<len(ss))-1
        self.calls=Counter(); self.vol=Counter(); self.bad=None
        self.cache={}
        self.A=[{} for _ in range(3)]

    def solve(self,D,stop):
        if monotonic()>stop: raise TimeoutError
        key=min(D,D[1:]+D[:1],D[2:]+D[:2])
        if key in self.cache:
            self.calls['cache']+=1
            return
        sizes=tuple(d.bit_count() for d in D)
        vol=sizes[0]*sizes[1]*sizes[2]
        for i in range(3):
            j=(i+1)%3
            if any(not(D[i]&~self.lr[1].get(b,0)) and not(D[j]&~self.lr[0].get(b,0)) for b in range(6)):
                self.calls['invalid']+=1; self.vol['invalid']+=vol
                self.cache[key]=1
                return
        ass=[]
        for i,d in enumerate(D):
            if d not in self.A[i]:
                self.A[i][d]=[a for a,M in self.slot[i] if d&M]
            ass.extend(self.A[i][d])
        if self.S.solve(assumptions=ass):
            self.calls['sat']+=1; self.vol['sat']+=vol
            self.cache[key]=1
            return
        self.calls['split']+=1
        candidates=[]
        for a in self.S.get_core():
            i,M=self.members[a]; hit=D[i]&M
            k=hit.bit_count(); n=sizes[i]
            if 0<k<n: candidates.append((min(k,n-k)/n,n,i,hit))
        if not candidates:
            # Locate a simple member. A conflict using only common features
            # persists on every member of this box.
            for a in indices(D[0]):
                for b in indices(D[1]):
                    if self.ss[a][4]&self.ss[b][3]: continue
                    for c in indices(D[2]):
                        if not(self.ss[b][4]&self.ss[c][3] or self.ss[c][4]&self.ss[a][3]):
                            self.bad=(a,b,c)
                            raise ValueError('no simultaneous witness for every marking')
            self.calls['invalid']+=1; self.vol['invalid']+=vol
            self.cache[key]=1
            return
        _,_,i,hit=max(candidates)
        for part in (hit,D[i]^hit):
            self.solve(D[:i]+(part,)+D[i+1:],stop)
        self.cache[key]=1

def indices(d):
    while d:
        b=d&-d; yield b.bit_length()-1; d-=b

def attempt(ss,sec):
    B=Boxes(ss); start=monotonic(); status='COVERED'
    try: B.solve((B.full,)*3,start+sec)
    except TimeoutError: status='TIME LIMIT'
    except ValueError: status='UNIVERSAL FAILURE'
    print(status,len(ss),dict(B.calls),'seconds',round(monotonic()-start,2),flush=True)
    if B.bad:
        from itertools import product
        S=[ss[i] for i in B.bad]
        print('bad faces', [s[0] for s in S])
        assert universal(S) is None
        tot=0; fail=[]
        for marks in product(*(range(1<<len(s[2])) for s in S)):
            tot+=1
            if universal(S,marks) is None: fail.append(marks)
        print('actual marking tests',tot,'failures',fail,flush=True)
    B.S.delete()
    return status
''')
from seambox import *
P=list(sectors(0))
for name,ss,t in [('helper',[s for s in P if s[5] or s[6]],45),
                  ('polygon union',P,90)]:
    print(name,flush=True)
    attempt(ss,t)
# Direct closure on repeated one-interior cores, including every choice
# of marking in each copy whenever the simultaneous core witness succeeds.
fails=[]; hist=Counter()
for s in sectors(1):
    if s[3]&s[4]: continue
    ok=universal([s]*3) is not None
    hist[ok]+=1
    if not ok: fails.append(s)
print('repeated interior cores, simultaneous witness',dict(hist),flush=True)
if fails: print('first failure',fails[0][0],flush=True)
```
