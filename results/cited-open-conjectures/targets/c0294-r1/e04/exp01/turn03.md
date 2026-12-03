```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Self-contained: no files from earlier runs. Test whether the 243 rooted
# subset-DP instances for r=3 can be excluded jointly by a degree inequality.
start = monotonic()
E = [(u,v) for u in range(10) for v in range(u+1,10) if u//2 != v//2]
A = {e:i for i,e in enumerate(E,1)}
A.update({(v,u):-i for (u,v),i in list(A.items())})
Q = {}
for p in combinations_with_replacement(range(4),4):
    if 4 <= sum(p) <= 8:
        h = [0]*5
        for omitted in product(range(3),repeat=4):
            k = sum(x-(y<x) for x,y in zip(p,omitted))
            h[min(k,8-k)] += 1
        Q[tuple(h)] = p

def formula(profile):
    nv=len(E)
    F=[]
    def fresh():
        nonlocal nv
        nv+=1
        return nv
    def sortbits(bits):
        row=[]
        for x in bits:
            for i,y in enumerate(row):
                hi,lo=fresh(),fresh()
                F.extend([[-x,hi],[-y,hi],[x,y,-hi],
                          [x,-lo],[y,-lo],[-x,-y,lo]])
                row[i],x=hi,lo
            row.append(x)
        return row
    below=[[] for _ in range(4)]
    d=sum(profile)
    for u in range(10):
        row=sortbits([A[u,v] for v in range(10) if (u,v) in A])
        if d: F.extend([[row[d-1]],[-row[8-d]]])
        for j in range(4):
            x,y=-row[j],row[7-j]
            z=fresh()
            F.extend([[-x,z],[-y,z],[x,y,-z]])
            below[j].append(z)
    totals=[sortbits(row) for row in below]
    for i,k in enumerate(profile,1):
        for j in range(2):
            z=A[0,2*i+j]
            F.append([z if j<k else -z])
    # Rooted path states on the entire selection. Forward implications
    # suffice: their least fixed assignment is exactly path reachability.
    D={}
    for mask in range(1,1<<9):
        S=[v for v in range(1,10) if mask>>(v-1)&1]
        for v in S:
            if len(S)==1:
                if (0,v) in A: D[mask,v]=A[0,v]
                continue
            t=mask^(1<<(v-1))
            pred=[(D[t,u],A[u,v]) for u in S if (t,u) in D and (u,v) in A]
            if pred:
                z=fresh();D[mask,v]=z
                F.extend([[-a,-b,z] for a,b in pred])
    for v in range(2,10):
        F.append([-D[511,v],-A[v,0]])
    return F,totals

problems=[]
# Proposition 2.5 implies min semidegree <=2 for a non-Hamiltonian
# selection. Reversal and relabeling give exactly these four root profiles.
for p in [(0,0,0,0),(1,0,0,0),(2,0,0,0),(1,1,0,0)]:
    F,T=formula(p)
    problems.append((p,Solver(name="cadical195",bootstrap_with=F),T))
print("profile histograms",len(Q),"selection formulas",len(problems),flush=True)

def independent(bits):
    out=[0]*10
    for bit,(u,v) in zip(bits,E):
        if bit=="0": u,v=v,u
        out[u]|=1<<v
    # Independently count paths by pushing them forward, closing only at 0.
    dp={(1,0):1}
    for size in range(1,10):
        nxt=Counter()
        for (m,u),k in dp.items():
            avail=out[u]&~m
            while avail:
                b=avail&-avail;avail-=b
                nxt[m|b,b.bit_length()-1]+=k
        dp=nxt
    assert sum(k for (m,u),k in dp.items() if out[u]&1)==0
    return tuple(sum(min(t.bit_count(),8-t.bit_count())==j for t in out) for j in range(5))

H={}
def record(s):
    pos=set(s.get_model())
    bits="".join("1" if i in pos else "0" for i in range(1,41))
    h=independent(bits)
    H[h]=bits
    return h

for _,s,_ in problems:
    assert s.solve()
    record(s)

allh=[h+(10-sum(h),) for h in product(range(11),repeat=4) if sum(h)<=10]
cache=[set() for _ in problems]
for it in range(55):
    dif=np.array([[h[j]-10*q[j]/81 for j in range(4)] for h in H for q in Q])
    mat=np.vstack([np.column_stack([-dif,np.ones(len(dif))]),
                   [[-1,1,0,0,0],[0,-1,1,0,0],[0,0,-1,1,0]]])
    lp=linprog([0]*4+[-1],A_ub=mat,b_ub=np.zeros(len(mat)),
               bounds=[(0,1)]*4+[(None,None)],method="highs")
    assert lp.success
    w=np.r_[lp.x[:4],0]
    worst=max(10*np.dot(w,q)/81 for q in Q)
    print("round",it,"weights",[str(Fraction(float(x)).limit_denominator(10000)) for x in w],
          "worst",round(worst,6),"gap",round(lp.x[4],6),flush=True)
    if lp.x[4]<1e-8: break
    # Only maximal feasible caps are needed (weights decrease with j).
    caps={tuple(map(int,np.cumsum(h)[:4])) for h in allh if np.dot(w,h)<=worst+1e-8}
    caps=sorted(c for c in caps if not any(all(a<=b for a,b in zip(c,t)) and t!=c for t in caps))
    found=False;unknown=[]
    for cap in caps:
        for i,(p,s,T) in enumerate(problems):
            if cap[sum(p)]==0 or any(all(a<=b for a,b in zip(cap,c)) for c in cache[i]): continue
            ass=[-t[k] for k,t in zip(cap,T) if k<10]
            s.conf_budget(18000)
            ans=s.solve_limited(assumptions=ass)
            if ans is True:
                n=len(H);h=record(s)
                assert len(H)>n and all(a<=b for a,b in zip(np.cumsum(h)[:4],cap))
                print("witness histogram",h,"bits",H[h],flush=True)
                found=True;break
            if ans is False: cache[i].add(cap)
            else: unknown.append((i,cap))
        if found or monotonic()-start>235: break
    if not found or monotonic()-start>235:
        print("caps",caps,"unknown",unknown,"time limit",monotonic()-start>235,flush=True)
        break
print("exact zero-count 10-vertex witnesses",list(H.items()),flush=True)
for _,s,_ in problems: s.delete()
```
