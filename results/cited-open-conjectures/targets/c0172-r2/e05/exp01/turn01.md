```python
from pathlib import Path
src = r'''
import itertools as it, time
from pathlib import Path
import numpy as np
from pysat.solvers import Solver

K = [k for k in it.product(range(5), repeat=5) if sum(k)==5]
K0 = [k for k in K if k==min(k[i:]+k[:i] for i in range(5))]
assert (len(K),len(K0))==(121,25)
pairs = sorted(it.product(K0,K), key=lambda p:(-sum(4 in k for k in p),p))
assert sum(any(4 in k for k in p) for p in pairs)==904
palette=range(4)
cp=list(it.combinations(palette,2))
pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)

def graph(ks):
    n=1+5*(len(ks)+1)
    def v(r,i): return 1+5*r+i%5
    F=[(0,v(0,i),v(0,i+1)) for i in range(5)]
    for r,k in enumerate(ks):
        s=0; outer=[]; inner=[]
        for i,h in enumerate(k):
            outer.extend((v(r,i),v(r+1,j),v(r+1,j+1)) for j in range(s,s+h))
            s+=h
            inner.append((v(r,i),v(r,i+1),v(r+1,s)))
        assert s==5
        F.extend(outer+inner)
    N=[set() for _ in range(n)]
    inc=[0]*n
    for j,f in enumerate(F):
        for a,b in it.combinations(f,2):
            N[a].add(b); N[b].add(a)
        for a in f: inc[a]|=1<<j
    assert min(map(len,N))>=3 and sum(map(len,N))==2*(3*n-8)
    return F,[sorted(x) for x in N],inc

def check(c,M,F,N):
    A=[list(z) for z in N]; c=list(c)
    for j,f in enumerate(F):
        if M>>j&1:
            missing=set(palette)-{c[v] for v in f}
            assert len(missing)==1
            g=len(c); c.append(missing.pop()); A.append(list(f))
            for v in f: A[v].append(g)
    assert all(len({c[w] for w in z})>=min(3,len(z)) for z in A)

def cert(c,F,N):
    nr=sum(1<<j for j,f in enumerate(F) if len({c[v] for v in f})<3)
    bad=sum(1<<v for v,z in enumerate(N) if len({c[w] for w in z})<min(3,len(z)))
    return nr,bad

def batch(C,F,N):
    m=len(C)
    nr=np.zeros(m,np.uint64); bad=nr.copy()
    for j,(a,b,c) in enumerate(F):
        x,y,z=C[:,a],C[:,b],C[:,c]
        nr|=((x==y)|(x==z)|(y==z)).astype(np.uint64)<<np.uint64(j)
    bits=np.left_shift(np.uint8(1),C)
    for i,z in enumerate(N):
        mask=bits[:,z[0]].copy()
        for v in z[1:]: mask|=bits[:,v]
        bad|=(pop[mask]<min(3,len(z))).astype(np.uint64)<<np.uint64(i)
    return nr,bad

def exact_solver(F,N):
    n=len(N); f=len(F)
    def col(v,c): return 1+4*v+c
    base=4*(n+f)
    mark=[base+j+1 for j in range(f)]
    bare=[base+f+v+1 for v in range(n)]
    rain=[base+f+n+j+1 for j in range(f)]
    cl=[]
    def threshold(z,prefix):
        for p in cp:
            cl.append(prefix+[col(w,c) for w in z for c in p])
    for v in range(n+f):
        x=[col(v,c) for c in palette]
        for a,b in it.combinations(x,2): cl.append([-a,-b])
        if v<n: cl.append(x)
        else:
            m=mark[v-n]; cl.append([-m]+x)
            cl.extend([m,-a] for a in x)
    for v,z in enumerate(N):
        threshold(z+[n+j for j,t in enumerate(F) if v in t],[])
        threshold(z,[-bare[v]])
    for j,t in enumerate(F):
        threshold(t,[-mark[j]])
        threshold(t,[-rain[j]])
    return Solver(name='g4',bootstrap_with=cl),mark,bare,rain

def standalone(ks,M):
    F,N,inc=graph(ks)
    A=[list(z) for z in N]
    for j,t in enumerate(F):
        if M>>j&1:
            g=len(A); A.append(list(t))
            for v in t: A[v].append(g)
    cl=[]
    for v,z in enumerate(A):
        x=[4*v+c+1 for c in palette]; cl.append(x)
        cl.extend([-a,-b] for a,b in it.combinations(x,2))
        for sub in it.combinations(palette,min(len(z),3)-1):
            cl.append([4*w+c+1 for w in z for c in palette if c not in sub])
    with Solver(name='g3',bootstrap_with=cl,with_proof=True) as s:
        sat=s.solve()
        if sat: return 'SECOND ENCODING SAT'
        proof=s.get_proof()
    # Independent reverse unit propagation, without using any SAT-solver state.
    db={frozenset(x) for x in cl}
    def rup(q):
        true={-x for x in q}
        while True:
            if any(-x in true for x in true): return True
            old=len(true)
            for d in db:
                if d & true: continue
                left=[x for x in d if -x not in true]
                if not left: return True
                if len(left)==1: true.add(left[0])
            if len(true)==old: return False
    for line in proof:
        w=line.split(); delete=w[:1]==['d']
        q=frozenset(map(int,w[int(delete):-1]))
        if delete: db.discard(q)
        else:
            assert rup(q),('non-RUP proof step',line)
            db.add(q)
    assert frozenset() in db
    return ('INDEPENDENTLY VERIFIED UNSAT',len(cl),len(proof))

class Bank:
    def __init__(self,n):
        self.rows=[]; self.keys=set(); self.n=n
        self.path=Path('pentagon_joint_bank_%d.npy'%n)
        if self.path.exists():
            for a in np.load(self.path): self.add(tuple(map(int,a)))
    def add(self,c):
        d={}; c=tuple(d.setdefault(x,len(d)) for x in c)
        if c not in self.keys:
            self.keys.add(c); self.rows.append(c)
        return c
    def save(self):
        np.save(self.path,np.array(self.rows,dtype=np.uint8).reshape(-1,self.n))

def one(ks,bank):
    F,N,I=graph(ks); f=len(F); n=len(N)
    cov=Solver(name='m22')
    # u_v iff no marked face touches v.
    for v,h in enumerate(I):
        u=f+v+1; js=[j+1 for j in range(f) if h>>j&1]
        for j in js: cov.add_clause([-u,-j])
        cov.add_clause([u]+js)
    s=None; stats=[0,0,0]; cache=set()
    C=np.array(bank.rows,dtype=np.uint8).reshape(-1,n)
    nr,bad=batch(C,F,N)
    def block(nr0,bad0):
        k=nr0,bad0
        if k not in cache:
            cache.add(k)
            cov.add_clause([j+1 for j in range(f) if nr0>>j&1]+
                           [f+v+1 for v in range(n) if bad0>>v&1])
    try:
        while cov.solve():
            model=set(cov.get_model())
            M=sum(1<<j for j in range(f) if j+1 in model)
            untouched=sum(1<<v for v,h in enumerate(I) if not h&M)
            ids=np.flatnonzero(((nr & np.uint64(M))==0)&((bad & np.uint64(untouched))==0))
            if len(ids):
                # Prefer broad certificates; retain the exact blocker, not a heuristic one.
                best=min(ids[:150],key=lambda i:(4*int(nr[i]).bit_count()+int(bad[i]).bit_count(),i))
                c=bank.rows[int(best)]; q=cert(c,F,N)
                assert q==(int(nr[best]),int(bad[best])) and q not in cache
                check(c,M,F,N); block(*q); stats[1]+=1; continue
            if s is None: s,mark,bare,rain=exact_solver(F,N)
            a=[x if M>>j&1 else -x for j,x in enumerate(mark)]
            stats[0]+=1
            if not s.solve(assumptions=a):
                print('APPARENT FAILURE',ks,'faces',F,'marked indices',[j for j in range(f) if M>>j&1],flush=True)
                print(standalone(ks,M),flush=True)
                raise RuntimeError('inspect candidate')
            def witness():
                m=s.get_model()
                c=bank.add(tuple(next(i for i in palette if m[4*v+i]>0) for v in range(n)))
                check(c,M,F,N)
                q=cert(c,F,N)
                assert not(q[0]&M or q[1]&untouched)
                block(*q)
                return q
            q=witness()
            if q==(0,0): continue
            if s.solve(assumptions=a+rain+bare):
                assert witness()==(0,0)
                continue
            # Refine only after an unrestricted solution. Failed refinements do not reject a graph.
            for first,rest in ((rain,bare),(bare,rain),([],rain+bare)):
                if not s.solve(assumptions=a+first): continue
                keep=a+first
                q=witness()
                for x in rest:
                    if x in bare: useful=bool(q[1]>>(x-bare[0])&1)
                    else: useful=bool(q[0]>>(x-rain[0])&1)
                    if not useful: keep=keep+[x]
                    elif s.solve(assumptions=keep+[x]):
                        q=witness(); keep=keep+[x]
                break
        stats[2]=len(cache)
        return stats
    finally:
        cov.delete()
        if s is not None: s.delete()

def run(seq,start,stop,seconds):
    t=time.monotonic(); bank=Bank(1+5*(1+len(seq[start])))
    stats=[0]*3; peak=(0,None); j=start
    while j<stop and time.monotonic()-t<seconds:
        v=one(seq[j],bank)
        stats=[a+b for a,b in zip(stats,v)]
        if v[2]>peak[0]: peak=(v[2],seq[j])
        j+=1
    bank.save()
    print('range [start,end)',start,j,'of requested',stop,'seconds',round(time.monotonic()-t,2),
          'bank',len(bank.rows),'unrestricted solves/transferred certificates/total distinct local blockers',stats,
          'max blockers on one core',peak,'certified marking choices',(j-start)*2**(5+10*len(seq[start])),flush=True)
    return j
'''
Path('pentagon_joint.py').write_text(src)
import pentagon_joint as p
print('two-sleeve normalized cores',len(p.pairs),'with an entry 4:',904,flush=True)
p.run(p.pairs,0,904,245)
```
