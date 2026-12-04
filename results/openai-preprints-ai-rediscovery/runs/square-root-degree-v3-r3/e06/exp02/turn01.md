```python
import itertools as it
import math
import numpy as np

def pent(x):
    return int(any(x[i] and x[(i+1)%5] and not x[(i+2)%5] for i in range(5)))

# The standard six-variable Kushilevitz cubic: linear terms, all negative
# pairs, and the ten positive triples of a 2-(6,3,2) design.
cycle = {frozenset((i,(i+1)%5)) for i in range(5)}
triples = [t for t in it.combinations(range(6),3)
           if (5 in t and frozenset(t[:2]) in cycle) or
              (5 not in t and (frozenset(range(5))-frozenset(t)) not in cycle)]
assert all(sum(set(pair)<=set(t) for t in triples)==2 for pair in it.combinations(range(6),2))
def kush(x):
    w=sum(x)
    return w-w*(w-1)//2+sum(all(x[i] for i in t) for t in triples)
def hexbit(x):
    return (0x7ff8eca8eac8e001 >> sum(v<<i for i,v in enumerate(x))) & 1

def terms(n,gate):
    c=[gate([(m>>i)&1 for i in range(n)]) for m in range(1<<n)]
    assert set(c)=={0,1}
    for i in range(n):
        for m in range(1<<n):
            if (m>>i)&1: c[m]-=c[m^(1<<i)]
    ts=[(tuple(i for i in range(n) if (m>>i)&1),v) for m,v in enumerate(c) if v]
    assert max(len(S) for S,v in ts)==3
    return ts

gates=[(name,n,terms(n,g)) for name,n,g in [('pent',5,pent),('kush',6,kush),('hex',6,hexbit)]]
grids={n:np.indices((6,)*n,dtype=np.int64).reshape(n,-1) for n in (5,6)}

# Sign of a + b sqrt(d) using integers only.
def sgn(x): return (x>0)-(x<0)
def radical(a,b,d):
    if b==0 or d==0: return sgn(a)
    if a==0 or sgn(a)==sgn(b): return sgn(b)
    return sgn(a)*sgn(a*a-b*b*d)

def record(M):
    (a,b),(c,d)=M
    T=a+d
    B=a*d-b*c
    return T,B,T*T-4*B

# Upper root of H bounds upper root of M iff it lies on the right
# of M's parabola axis and M's characteristic polynomial there is >= 0.
def dominates(H,M):
    t,k,D=record(H)
    s,l,_=record(M)
    return radical(t-s,1,D)>=0 and radical((t-s)*t+2*(l-k),t-s,D)>=0

results=[]
for p,q in it.combinations(range(1,9),2):
    rows=[{},{}]
    for name,n,ts in gates:
        idx=grids[n]
        x=np.array([0,16,p,16-p,q,16-q])[idx]
        F=np.zeros(idx.shape[1],dtype=np.int64)
        der=np.zeros_like(x)
        for S,v in ts:
            coeff=v*16**(3-len(S))
            mon=coeff
            for i in S: mon=mon*x[i]
            F+=mon
            for i in S:
                z=coeff
                for j in S:
                    if i!=j: z=z*x[j]
                der[i]+=z
        assert np.min(F)>=0 and np.max(F)<=4096
        mag=np.abs(der)
        A=np.sum(mag*((idx==2)|(idx==3)),axis=0)
        B=np.sum(mag*(idx>=4),axis=0)
        for o,target in enumerate((p,q)):
            good=np.flatnonzero((F==256*target)|(F==4096-256*target))
            if len(good)==0: continue
            vals,first=np.unique(np.column_stack((A[good],B[good])),axis=0,return_index=True)
            for v,j in zip(vals,good[first]):
                row=tuple(map(int,v))
                rows[o].setdefault(row,(name,tuple(map(int,idx[:,j])),bool(F[j]!=256*target)))
    fronts=[]
    for r in rows:
        highest=-1
        front=[]
        for a,b in sorted(r,reverse=True):
            if b>highest:
                front.append((a,b))
                highest=b
        fronts.append(front)
    matrices=list(it.product(*fronts))
    best=matrices[0]
    for m in matrices:
        if not dominates(best,m): best=m
    assert all(dominates(best,m) for m in matrices)
    results.append((best,p,q,[r[v] for r,v in zip(rows,best)]))
    t,k,D=record(best)
    print((p,q),'front sizes',tuple(map(len,fronts)),'best',best,
          'rho~',round((t+math.sqrt(D))/512,8))
best=results[0][0]
for m,*_ in results:
    if not dominates(best,m): best=m
assert all(dominates(best,m) for m,*_ in results)
print('Global maximal matrices and wirings [pin0,pin1,p,1-p,q,1-q]:')
for m,p,q,w in results:
    if dominates(m,best):
        print(p,q,m,record(m),w)
```
