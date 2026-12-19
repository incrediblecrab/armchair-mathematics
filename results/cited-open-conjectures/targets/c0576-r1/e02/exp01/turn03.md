```python
from itertools import combinations, permutations, product
from math import comb
from collections import Counter
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def mask(s):
    return sum(1 << i for i in s)

E = range(8)
B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = sorted(Q+[mask(s) for s in combinations(E,3)
              if not any(mask(s)&q == mask(s) for q in Q)])
L = [mask(s) for s in combinations(E,2)]
inc = [[i for i,h in enumerate(H) if h&l == l] for l in L]
aut = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}:
        continue
    for flip in product(range(2),repeat=4):
        v = [pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append([H.index(mask(v[p] for p in E if h>>p&1)) for h in H])
pointdata = []
for p in E:
    js = [i for i,h in enumerate(H) if h>>p&1]
    subsets = np.arange(1<<len(js),dtype=np.int32)
    cnt = np.array([s.bit_count() for s in range(len(subsets))],dtype=np.int16)
    k = np.zeros(len(subsets),dtype=np.int16)
    for q in E:
        if q!=p:
            k = np.maximum(k,cnt[subsets & mask(j for j,i in enumerate(js) if H[i]>>q&1)])
    pointdata.append((js,subsets,cnt,k))

# Necessary low heights, including the feedback from forced binary lines.
def close(a,C):
    c = list(C)
    b = [0]*len(L)
    while True:
        old = (c[:],b[:])
        for j,hs in enumerate(inc):
            s = sum(c[i] for i in hs)
            if s>a:
                b[j] = 1
            if s>a+(len(hs)-1)*b[j]:
                return None
        for i,h in enumerate(H):
            c[i] = max(c[i],max(sum(z for l,z in zip(L,b) if l&h==l and l>>p&1)
                                for p in E if h>>p&1))
        if old==(c,b):
            return c,b

def upper(a,high,t):
    # All unassigned tall heights equal t. First apply the exact
    # pair-interval conditions to a single possible extension.
    C = [high.get(i,0) for i in range(len(H))]
    cb = close(a,C)
    if cb is None:
        return None
    c,b = cb
    eligible = []
    for i in range(len(H)):
        if i not in high and all(t+u<=a+int((H[i]&H[j]).bit_count()==2)
                                 for j,u in high.items()):
            v = C[:]
            v[i] = t
            if close(a,v) is not None:
                eligible.append(i)
    need = (comb(a-1,3)-sum(comb(u,3) for u in high.values()))//comb(t,3)+1
    if len(eligible)<need:
        return None
    I = IDPool(start_from=len(H)+1)
    cnf = []
    def card(ids,ub):
        if ub<0:
            cnf.append([])
        elif ub<len(ids):
            cnf.extend(CardEnc.atmost(ids,ub,vpool=I,encoding=EncType.seqcounter).clauses)
    card([-(i+1) for i in eligible],len(eligible)-need)
    for hs in inc:
        budget = a-1-sum(max(0,C[i]-1) for i in hs)
        card([i+1 for i in hs if i in eligible],budget//(t-1))
    maxima = []
    for p,(js,S,n,k) in enumerate(pointdata):
        # For every collection A of H through p, subtract the mandatory
        # lower weights b_pq from a witness on [p,E]. Then sum the
        # inequalities for A. Each residual weight is used at most k times.
        bp = [int(bool(l>>p&1))*z for l,z in zip(L,b)]
        rhs = k*(a-sum(bp))
        const = np.zeros(len(S),dtype=np.int16)
        for j,i in enumerate(js):
            base = t if i in eligible else c[i]
            const += ((S>>j)&1).astype(np.int16)*(
                base-sum(z for l,z in zip(L,bp) if l&H[i]==l))
        bad = const>rhs
        for j in range(len(js)):
            A = bad.reshape(-1,2,1<<j)
            A[:,1,:] |= A[:,0,:]
        tail = [i for i in js if i in eligible]
        # All other incident flats can always be used at their base heights.
        basebits = mask(j for j,i in enumerate(js) if i not in eligible)
        idx = np.array([basebits],dtype=np.int32)
        for i in tail:
            idx = np.concatenate((idx,idx | (1<<js.index(i))))
        forbidden = bad[idx]
        if forbidden[0]:
            return None
        local = np.arange(len(idx))
        maxima.append(int(n[local[~forbidden]].max()))
        minimal = forbidden.copy()
        for j in range(len(tail)):
            A = minimal.reshape(-1,2,1<<j)
            A[:,1,:] &= ~forbidden.reshape(-1,2,1<<j)[:,0,:]
        for s in np.flatnonzero(minimal):
            cnf.append([-(i+1) for j,i in enumerate(tail) if int(s)>>j&1])
    # [empty,E]: require t*need <= sum w_p * maxima[p].
    ub = a*max(maxima)
    for i,v in high.items():
        ub = min(ub,v*max(maxima[p] for p in E if H[i]>>p&1)+(a-v)*max(maxima))
    if t*need>ub:
        return None
    with Solver(name='g4',bootstrap_with=cnf) as sat:
        if not sat.solve():
            return None
        model = set(sat.get_model())
        return (need,[H[i] for i in eligible if i+1 in model],maxima)

a=7
for m in (3,4,5,6):
    if m==3:
        # A line supports at most three 3s; two levels of witnesses give
        # 3^2*n_3 <= a^2*3 < 3^2*(binom(a-1,3)+1).
        print("all heights <=3:", a*a*3, "<",9*(comb(a-1,3)+1),flush=True)
        continue
    if m==6:
        print("height 6: any second height <=2, P>=0",flush=True)
        continue
    tally=Counter()
    examples=[]
    for n in range(1,6 if m==4 else 2):
        def extend(A,start):
            if len(A)==n:
                yield A
                return
            for i in range(start,len(H)):
                if all((H[i]&H[j]).bit_count()==2 for j in A) and not any(
                   i in hs and sum(j in hs for j in A)>=2 for hs in inc):
                    yield from extend(A+(i,),i+1)
        for A in extend((),0):
            if any(tuple(sorted(g[i] for i in A))<A for g in aut):
                continue
            tally[n,"orbits"]+=1
            hit=upper(a,{i:m for i in A},3)
            if hit is not None:
                tally[n,"survive"]+=1
                examples.append(([H[i] for i in A],hit))
    print("a=7, m=",m,"orbit counts",dict(tally),"first survivors",examples[:3],flush=True)
```
