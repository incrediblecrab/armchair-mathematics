```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from random import Random
from time import monotonic
import numpy as np
from pysat.solvers import Solver

start = monotonic()
rng = Random(231713)
def bit(a,r): return (a >> r) & 1
def face(a,b,r):
    return 6 + bit(b,r)-bit(b,r+1)-bit(a,r)+bit(a,r+1)
F = {(a,b): tuple(face(a,b,r) for r in range(5))
     for a,b in product(range(64),repeat=2)}
succ = [[b for b in range(64) if 5 not in F[a,b]] for a in range(64)]
rev = [int(f'{a:06b}'[::-1],2) for a in range(64)]
def canon(t):
    return min(s[j:]+s[:j] for q in (t,tuple(63-rev[a] for a in t))
               for s in (q,tuple(63-a for a in reversed(q))) for j in range(len(t)))

# Draw closed walks with exact integer probabilities. Alternate the uniform
# labeled-template distribution with one biased toward quadrangles/heptagons.
def powers(bias):
    M = np.zeros((64,64),dtype=object)
    for a in range(64):
        for b in succ[a]:
            M[a,b] = 1 + bias*(F[a,b].count(4)+F[a,b].count(7))
    P = [np.eye(64,dtype=object)]
    for _ in range(11): P.append(P[-1] @ M)
    return M,P
tables = [powers(0),powers(3)]
def pick(items,weights):
    k = rng.randrange(sum(weights))
    for a,w in zip(items,weights):
        if k<w: return a
        k -= w
    raise AssertionError
def sample(p,bias):
    M,P = tables[bias]
    while True:
        a = pick(range(64),list(P[p].diagonal()))
        t = [a]
        while len(t)<p:
            u=t[-1]
            t.append(pick(succ[u],[M[u,v]*P[p-len(t)][v,a] for v in succ[u]]))
        ls = set().union(*(F[u,t[(i+1)%p]] for i,u in enumerate(t)))
        if {4,7} <= ls and all(t!=t[d:]+t[:d] for d in range(1,p)):
            return canon(tuple(t))

def graph(t):
    p=len(t)
    def v(j,r,h): return 12*(j%p)+2*r+h
    E,H=[],[]
    for j,a in enumerate(t):
        b=t[(j+1)%p]
        for r in range(6):
            E.extend(((v(j,r,0),v(j,r,1)),(v(j,r,1),v(j+1,r,0))))
            if r==5: continue
            E.append((v(j,r,bit(a,r)),v(j,r+1,1-bit(a,r+1))))
            if F[a,b][r]!=7: continue
            f=[]
            for col,row,h,k in ((j,r,bit(a,r),1),(j+1,r,0,bit(b,r)),
                                (j+1,r+1,1-bit(b,r+1),0),(j,r+1,1,1-bit(a,r+1))):
                f.append(v(col,row,h))
                if h!=k: f.append(v(col,row,k))
            H.append(f)
    es={tuple(sorted(e)) for e in E}
    assert H and len(es)==len(E)
    assert all(len(set(f))==7 and all(tuple(sorted((f[i-1],f[i]))) in es
                                      for i in range(7)) for f in H)
    return 12*p,E,H

def coloring(t,q,b,budget):
    n,E,H=graph(t)
    def x(v,c): return q*v+c+1
    cl=[]
    small=list(combinations(range(q),q-b+1))
    big=list(combinations(range(q),b+1))
    for v in range(n):
        cl.extend([x(v,c) for c in S] for S in small)
        cl.extend([-x(v,c) for c in S] for S in big)
    for u,v in E:
        cl.extend([-x(u,c),-x(v,c)] for c in range(q))
    if (q,b)==(7,3):
        # Each of the 7 colors must cover exactly 3 heptagon vertices.
        # Its restriction is {i,i+2,i+4}. The seven pattern multiplicities
        # are all one: subtract the coverage equations at j and j-2.
        for j,v in enumerate(H[0]):
            cl.extend([x(v,(j-2*k)%7)] for k in range(3))
        for f in H:
            for j in range(7):
                cl.extend([x(f[j-2],c),x(f[j-1],c),x(f[j],c)] for c in range(7))
    else:
        u,v=E[0]
        cl.extend([[x(u,0)],[x(u,1)],[x(v,2)],[x(v,3)]])
    with Solver(name='g4',bootstrap_with=cl) as s:
        s.conf_budget(budget)
        ans=s.solve_limited()
        if ans is not True: return ans,None
        M=set(s.get_model())
    masks=[sum(1<<c for c in range(q) if x(v,c) in M) for v in range(n)]
    assert all(z.bit_count()==b for z in masks)
    assert all(masks[u]&masks[v]==0 for u,v in E)
    return True,masks

@lru_cache(None)
def configs(a):
    rows=[]
    for z in product((-1,0,1),repeat=6):
        if any(z[r]==bit(a,r) and z[r+1]==1-bit(a,r+1) for r in range(5)):
            continue
        L,R=(sum((h==b)<<r for r,h in enumerate(z)) for b in (0,1))
        rows.append((L,R,tuple(2*r+h for r,h in enumerate(z) if h>=0)))
    return rows
ixs=[np.array([j for j in range(64) if j&(1<<k)]) for k in range(6)]
def transfer(a,w):
    B=np.full((64,64),-10**8,dtype=np.int64)
    for L,R,V in configs(a): B[L,R]=sum(w[v] for v in V)
    for k,ix in enumerate(ixs): B[ix]=np.maximum(B[ix],B[ix^(1<<k)])
    return B[::-1]
def mul(A,B): return (A[:,:,None]+B[None,:,:]).max(axis=1)
def alpha(t,m,w):
    P=transfer(t[0],w[:12])
    for j in range(1,len(t)): P=mul(P,transfer(t[j],w[12*j:12*j+12]))
    Q=P
    for _ in range(m-1): Q=mul(Q,P)
    return int(Q.diagonal().max())

# A verified 7:3 coloring plus the facial-heptagon dual solves the rational
# fractional-coloring LP exactly, rather than merely excluding a violation.
periods=(3,4,5,6,7,8,9,11)
seen={p:set() for p in periods}
counts={p:Counter() for p in periods}
examples={}
for it in range(64):
    for p in periods:
        if monotonic()-start>252: break
        if it==0 and p in (3,4): t=(1,2,60) if p==3 else (0,1,2,60)
        else:
            t=sample(p,it%2)
            while t in seen[p]: t=sample(p,it%2)
        seen[p].add(t)
        m=(7+p-1)//p
        ans,cert=coloring(t,7,3,2000)
        if ans is True:
            key='7:3 quotient'
        else:
            ans2,cert=(coloring(t*m,7,3,2000) if m>1 else (ans,None))
            if ans2 is True:
                key='7:3 cover only tested/'+str(ans)
            else:
                ok,cert=coloring(t,5,2,4000)
                key='7:3 quotient,cover='+str((ans,ans2))+';5:2 quotient='+str(ok)
        counts[p][key]+=1
        if (p,key) not in examples:
            n,E,H=graph(t)
            w=[int(v in H[0]) for v in range(n)]
            A=alpha(t,m,w)
            assert A==3*m
            examples[p,key]=(t,m,alpha(t,m,[1]*n),A)
            if p==7 and ('7:3 quotient'==key or 'False' in key):
                print('first p=7',key,examples[p,key],'color masks',cert,flush=True)
    if monotonic()-start>252: break
for p in periods:
    print('p',p,'sample',len(seen[p]),'counts',dict(counts[p]),flush=True)
    for key in counts[p]:
        print(' ',key,': (t,m,A_uniform,A_heptagon)',examples[p,key],flush=True)
```
