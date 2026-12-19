```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

# Compress the spoke certificate using tight pentagons and reflection i -> -i.
V = [1,2,3,4,5,6,7,9,10,11,12,13,14,15]
E = [(a,b) for i in range(8)
     for a,b in [(i,(i+1)%8),(i,8+i),(8+i,8+(i+2)%8)]
     if a in V and b in V]
P = [sum(1<<v for v in (i,i+1,i+2,8+i,10+i)) for i in range(1,6)]
def refl(v):
    return (v//8)*8 + (-v)%8
def trace(a,p):
    return sum(((a>>v)&1)<<i for i,v in enumerate(p))
def left(a):
    return trace(a,(1,7))
def right(a):
    return trace(a,(10,14))
def compatible(a,b):
    return not right(a)&left(b)
S = [a for a in range(1<<16) if not a&257 and
     all(not ((a>>u)&(a>>v)&1) for u,v in E) and
     all((a&p).bit_count()==2 for p in P)]
S = [a for a in S if not any(a!=b and a&b==a and
                             (left(a),right(a))==(left(b),right(b)) for b in S)]
print("local masks",len(S),flush=True)

def find(reflect):
    orbits = sorted({tuple(sorted({v,refl(v)})) if reflect else (v,) for v in V})
    blocks = []
    for m in (2,3):
        pool = {}
        for word in product(S,repeat=m):
            s = right(word[-1])
            if reflect and s==2:
                continue
            if all(compatible(word[i-1],word[i]) for i in range(m)):
                count = tuple(sum((a>>v)&1 for a in word for v in O) for O in orbits)
                pool.setdefault((s,count),word)
        blocks.extend((m,s,c,w) for (s,c),w in pool.items())
    print("reflection",reflect,"block columns",len(blocks),flush=True)
    for den in (5,10):
        columns = []
        for m,s,c,w in blocks:
            columns.append([int(m==k) for k in (2,3)] +
                           [(1 if m==2 else -1)*int(s==t) for t in range(4)] +
                           [int(m==k)*a for k in (2,3) for a in c])
        A = np.array(columns,dtype=int).T
        rhs = np.array([den,den]+[0]*4+
                       [2*den*m*len(O)//5 for m in (2,3) for O in orbits])
        res = milp(np.zeros(len(blocks)),integrality=np.ones(len(blocks)),
                   bounds=Bounds(0,den),constraints=LinearConstraint(csc_matrix(A),rhs,rhs),
                   options={"time_limit":12})
        if res.x is None:
            continue
        z = np.rint(res.x).astype(int)
        assert min(z)>=0 and np.array_equal(A@z,rhs)
        words = {(m,s):[] for m in (2,3) for s in range(4)}
        for n,(m,s,c,w) in zip(z,blocks):
            words[m,s].extend([w]*int(n))
        rows = Counter()
        for s in range(4):
            assert len(words[2,s])==len(words[3,s])
            rows.update(zip(words[2,s],words[3,s]))
        print("den",den,"reflect",reflect,"rows",len(rows))
        for (u,w),n in rows.items():
            assert right(u[-1])==right(w[-1])
            print(n,*(' '.join(f'{a:04x}' for a in t) for t in (u,w)),sep=' | ')
        for j,m in enumerate((2,3)):
            counts = [sum(n*sum((a>>v)&1 for a in pair[j])
                          for pair,n in rows.items()) for v in range(16)]
            hits = [counts[v]+counts[refl(v)] if reflect else counts[v] for v in V]
            assert all(5*h==2*m*den*(1+int(reflect)) for h in hits)
            print("exact hits",m,hits)
        return True
    return False

if not find(False):
    find(True)
```
