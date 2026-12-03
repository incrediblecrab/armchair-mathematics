```python
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm
from collections import Counter
import random
import time
import numpy as np
from scipy.optimize import linprog

# Can two *single*-deletion duals glue at a mutually forced pair even
# though neither single-deletion cone contains a global dual?
# Give G-v a directed cycle with a chord 0->j. Its all-ones dual has
# strict slack in column d=j+1, but d is forced. Vary G-d independently
# on the edges incident with v and test the best attainable price.
rand = random.Random(463872)
start = time.monotonic()
stats = Counter()

def mat(g, S):
    W = set(S)
    out = []
    for i in S:
        f = g[i] & W
        s = set().union(*(g[t] for t in f)) - f - {i}
        out.append([int(j in f) - int(j in s) for j in S])
    return np.array(out, dtype=np.int64)

def ints(x):
    a = [Fraction(float(t)).limit_denominator(100000) for t in x]
    h = lcm(*(t.denominator for t in a))
    z = [int(h*t) for t in a]
    k = gcd(*z) or 1
    return np.array([t//k for t in z], dtype=np.int64)

def strict(A):
    lp = linprog(np.ones(A.shape[1]), A_ub=-A, b_ub=-np.ones(len(A)),
                 bounds=(0,None), method="highs")
    if lp.status == 2:
        return None
    assert lp.success
    x = ints(lp.x)
    assert min(x) >= 0 and min(A@x) > 0
    return x

def dual(A, objective):
    lp = linprog(objective, A_ub=A.T, b_ub=np.zeros(A.shape[1]),
                 A_eq=[np.ones(len(A))], b_eq=[1], bounds=(0,None), method="highs")
    assert lp.success
    y = ints(lp.x)
    assert min(y) >= 0 and max(y) > 0 and max(y@A) <= 0
    return y

@lru_cache(None)
def base(n,j,chords):
    H = [{(i+1)%n} for i in range(n)]
    H[0].add(j)
    for i,k in chords:
        H[i].add(k)
    W = tuple(range(n))
    d = j+1
    B = mat(H,W)
    forced = strict(np.delete(B,d,axis=0))
    if forced is None:
        return None
    b = dual(B,B[:,d])
    if b@B[:,d] >= 0:
        return None
    assert forced[d] > 0
    return H,B,forced

@lru_cache(maxsize=30000)
def b_price(n,j,chords,P):
    H,B,_ = base(n,j,chords)
    d = j+1
    cv = np.array([int(i in P) - int(i not in P and any(k in P for k in H[i]))
                   for i in range(n)], dtype=np.int64)
    no_single = strict(np.column_stack((B,cv)))
    if no_single is None:
        return None
    # r_v>0 everywhere on the nonzero B-cone. Normalize r_v to one.
    lp = linprog(B[:,d], A_ub=B.T, b_ub=np.zeros(n), A_eq=[cv], b_eq=[1],
                 bounds=(0,None), method="highs")
    assert lp.success
    beta = ints(lp.x)
    rd,rv = int(beta@B[:,d]),int(beta@cv)
    assert max(beta@B)<=0 and rd<0<rv
    # The upper price endpoint is attained by this row. Verify an exact
    # LP multiplier even when no successful two-row example is found.
    w = [Fraction(float(-t)).limit_denominator(100000) for t in lp.ineqlin.marginals]
    assert min(w)>=0 and all(Fraction(int(a))-Fraction(rd,rv)*int(b)+
        sum(t*int(c) for t,c in zip(w,row))>=0 for a,b,row in zip(B[:,d],cv,B))
    return rd,rv,beta,no_single

def search():
    for trial in range(120000):
        if time.monotonic()-start > 240:
            break
        n=rand.randint(5,12)
        j=rand.randint(2,n-2)
        d,v=j+1,n
        # First use the exact one-chord base, then allow an extra bypass
        # of its predecessor's sink after deleting d, or a random chord.
        H=[{(i+1)%n} for i in range(n)]
        H[0].add(j)
        chords=[]
        for _ in range(rand.choices([0,1,2],weights=[5,4,1])[0]):
            i=rand.choice([j,j,rand.randrange(n)])
            K=[k for k in range(n) if k!=i and k not in H[i] and i not in H[k]]
            if K:
                k=rand.choice(K)
                chords.append((i,k)); H[i].add(k)
        chords=tuple(sorted(chords))
        hb=base(n,j,chords)
        if hb is None: continue
        H,B,strictB=hb
        if rand.randrange(2):
            s=(d-rand.randrange(4))%n
            P={d}|{(s+i)%n for i in range(rand.randint(2,n-2))}
        else:
            p=rand.choice([.22,.38,.55,.72])
            P={d}|{i for i in range(n) if rand.random()<p}
        rest=sorted(set(range(n))-P)
        if not rest: continue
        F=set(rand.sample(rest,rand.randint(1,len(rest))))
        bp=b_price(n,j,chords,tuple(sorted(P)))
        if bp is None: continue
        rd,rv,beta,sepB=bp
        g=[a|({v} if i in P else set()) for i,a in enumerate(H)]+[F]
        V=tuple(range(n+1))
        S=tuple(i for i in V if i!=d)
        M,A=mat(g,V),mat(g,S)
        q,t=M[list(S),d],M[list(S),v]
        strictA=strict(A[:-1])
        if strictA is None: continue
        stats["mutual with B strictly separated"]+=1
        assert strictA[-1]>0
        sepA=strict(np.column_stack((A,q)))
        if sepA is None: continue
        stats["neither single cone glues"]+=1
        alpha=dual(A,rv*q-rd*t)
        a,b=int(alpha@q),int(alpha@t)
        assert a>0
        if rv*a-rd*b>0: continue
        Y=np.zeros(n+1,dtype=np.int64)
        Y[list(S)]=(-rd)*alpha
        Y[:n]+=a*beta
        assert max(Y@M)<=0
        assert np.array_equal(M[:n,d],B[:,d]) and int(beta@M[:n,v])==rv
        U=tuple(i for i in S if i!=v)
        def lost(T,k):
            W=tuple(j for j in T if j!=k)
            ii=[T.index(j) for j in W]
            L=mat(g,W)-mat(g,T)[np.ix_(ii,ii)]
            assert set(L.flat)<={0,1}
            return [(W[i],W[j]) for i,j in zip(*np.where(L))]
        return dict(trial=trial,out=[sorted(s) for s in g],heads=(d,v),
            losses=(lost(V,d),lost(S,v),lost(V,v),lost(V[:-1],d)),
            forcing_separators=(strictA.tolist(),strictB.tolist()),
            no_single_separators=(sepA.tolist(),sepB.tolist()),
            alpha=(alpha.tolist(),(a,b)),beta=(beta.tolist(),(rd,rv)),
            global_dual=Y.tolist(),global_residual=(Y@M).tolist())
    return None

result=search()
print(dict(stats),"base cache",base.cache_info(),"price cache",b_price.cache_info())
print("exact two-ray certificate:",result)
```
