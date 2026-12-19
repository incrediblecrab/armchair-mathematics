```python
from pathlib import Path
import tempfile, sys
root = Path(tempfile.mkdtemp(prefix="fivepartite-r12-"))
src = r'''
from itertools import combinations, permutations, product, groupby
from functools import lru_cache
from collections import Counter
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22
from math import comb
from time import monotonic

N = 15
V = range(N)

def partitions(n, top):
    if not n:
        yield ()
    for k in range(min(n,top),2,-1):
        for rest in partitions(n-k,k):
            yield (k,)+rest

shapes = [s for s in partitions(15,15) if len(s)>1]

# A cannot send an arc to B. Factor cycles can be rotated independently
# and equal-length factor cycles permuted without changing any case.
@lru_cache(None)
def necklaces(k):
    ans = []
    for t in range(3):
        for T in combinations(range(k),t):
            for a in range(min(5,k-t)+1):
                for A in combinations([i for i in range(k) if i not in T],a):
                    s = ''.join('T' if i in T else 'A' if i in A else 'B' for i in range(k))
                    if 'AB' in s+s[:1] or any(s[i:]+s[:i]<s for i in range(1,k)):
                        continue
                    ans.append((s,a,t))
    return sorted(ans)

def rolewords(shape,h):
    def rec(i,left,t,ws):
        if i==len(shape):
            if (left,t)==(0,0):
                yield ''.join(ws)
            return
        k = shape[i]
        for s,a,b in necklaces(k):
            if a>left or b>t or left-a+t-b>sum(shape[i+1:]):
                continue
            if i and shape[i-1]==k and ws[-1]>s:
                continue
            yield from rec(i+1,left-a,t-b,ws+[s])
    yield from rec(0,h,2,[])

@lru_cache(None)
def successor(shape):
    p = []
    for k in shape:
        start = len(p)
        p.extend(list(range(start+1,start+k))+[start])
    return tuple(p)

def cycle_lengths(p):
    seen = 0
    lengths = []
    for i in V:
        if seen>>i&1:
            continue
        k=0
        while not (seen>>i&1):
            seen |= 1<<i
            i = p[i]
            k+=1
        lengths.append(k)
    return tuple(sorted(lengths,reverse=True))

@lru_cache(None)
def exchanges(shape,order=4):
    p = successor(shape)
    better = []
    for k in range(2,order+1):
        dests = [f for f in permutations(range(k)) if all(i!=j for i,j in enumerate(f))]
        for tails in combinations(V,k):
            heads = tuple(p[i] for i in tails)
            for f in dests:
                arcs = tuple((tails[i],heads[j]) for i,j in enumerate(f))
                if any(i==j or p[j]==i for i,j in arcs):
                    continue
                q = list(p)
                for i,j in arcs:
                    q[i]=j
                lens=cycle_lengths(q)
                if lens[-1]>=3 and (len(lens)<len(shape) or (len(lens)==len(shape) and lens>shape)):
                    better.append(arcs)
    return better

def neg(x):
    return not x if type(x) is bool else -x

class Formula:
    def __init__(self):
        self.nv=0
        self.cnf=[]
    def var(self):
        self.nv+=1
        return self.nv
    def add(self,lits):
        z=[]
        for l in lits:
            if l is True:
                return
            if l is not False:
                z.append(l)
        self.cnf.append(z)
    def bound(self,lits,k,lower=False):
        k -= sum(v is True for v in lits)
        xx = [v for v in lits if type(v) is not bool]
        if (lower and k<=0) or (not lower and k>=len(xx)):
            return
        if (lower and k>len(xx)) or (not lower and k<0):
            self.cnf.append([])
            return
        enc = CardEnc.atleast if lower else CardEnc.atmost
        f = enc(lits=xx,bound=k,top_id=self.nv,encoding=EncType.seqcounter)
        self.cnf.extend(f.clauses)
        self.nv=max(self.nv,f.nv)

def build(shape,word,n3,n4,order=4):
    f=Formula()
    p=successor(shape)
    arc={(i,i):False for i in V}
    same={}
    for i,j in combinations(V,2):
        if p[i]==j or p[j]==i:
            assert not (word[i]=='A' and word[j]=='B' and p[i]==j)
            assert not (word[j]=='A' and word[i]=='B' and p[j]==i)
            s=False
            x,y=(p[i]==j),(p[j]==i)
        else:
            s=f.var()
            if word[i]+word[j]=='AB':
                x,y=False,-s
            elif word[i]+word[j]=='BA':
                x,y=-s,False
            else:
                x,y=f.var(),f.var()
                f.add([s,x,y])
                f.add([-s,-x]); f.add([-s,-y]); f.add([-x,-y])
        arc[i,j],arc[j,i]=x,y
        same[i,j]=same[j,i]=s
    # Nonadjacency is equivalence in classes of size exactly three.
    for i,j,k in combinations(V,3):
        a,b,c=same[i,j],same[i,k],same[j,k]
        f.add([neg(a),neg(b),c])
        f.add([neg(a),neg(c),b])
        f.add([neg(b),neg(c),a])
    for i in V:
        row=[same[i,j] for j in V if i!=j]
        f.bound(row,2)
        f.bound(row,2,True)
    lo=[f.var() for i in V]
    mid=[f.var() for i in V]
    f.bound(lo,n3)
    f.bound(mid,n3+n4)
    for i in V:
        f.add([-lo[i],mid[i]])
        for row in ([arc[i,j] for j in V],[arc[j,i] for j in V]):
            f.bound(row+[lo[i],mid[i]],5,True)
    for arcs in exchanges(shape,order):
        f.add([neg(arc[a]) for a in arcs])
    return f,arc

def replay(cnf,proof):
    added=0
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in proof:
            if line.startswith('d'):
                continue
            z=list(map(int,line.split()))
            assert z and z.pop()==0
            ok,_=ck.propagate(assumptions=[-l for l in z])
            if ok:
                raise ValueError(('not RUP',added,z))
            ck.add_clause(z)
            added+=1
            if not z:
                return added
    raise ValueError('no empty clause')

def probe(shape,word,n3,n4,budget=10000):
    t=monotonic()
    f,arc=build(shape,word,n3,n4)
    with Glucose4(bootstrap_with=f.cnf,with_proof=True) as sol:
        sol.conf_budget(budget)
        res=sol.solve_limited()
        conf=sol.accum_stats()['conflicts']
        added=0
        if res is False:
            proof=sol.get_proof() or []
            if '0' not in proof:
                proof.append('0')
            added=replay(f.cnf,proof)
    return (res,conf,added,round(monotonic()-t,3))
'''
(root/"r12.py").write_text(src)
sys.path.insert(0,str(root))
import r12 as r
print("experiment directory",root,flush=True)
cases={}
for s in r.shapes:
    cases[s]=[list(r.rolewords(s,h)) for h in (3,4,5)]
print("canonical role words per factor shape for h=3,4,5:")
for s,v in cases.items():
    print(s,tuple(map(len,v)))
print("total",tuple(sum(len(v[k]) for v in cases.values()) for k in range(3)),flush=True)
for s in [(12,3),(8,7),(5,5,5),(3,3,3,3,3)]:
    for k,(n3,n4) in [(0,(3,1)),(1,(2,3)),(2,(3,1))]:
        v=cases[s][k]
        if v:
            word=v[len(v)//2]
            print("pilot",s,word,(n3,n4),r.probe(s,word,n3,n4),flush=True)
```
