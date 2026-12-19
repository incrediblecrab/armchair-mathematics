```python
from pathlib import Path
import tempfile, sys
work = Path(tempfile.mkdtemp(prefix="twohub_"))
(work / "transfer.py").write_text(r'''
from itertools import product
from collections import deque
from functools import lru_cache

def sat(m):
    return 15 if m.bit_count() >= 3 else m
def masks(c):
    return [1<<c] + [(1<<c)|(1<<d) for d in range(4) if d!=c] + [15]
states = [(c,r,a,b) for c,r in product(range(4),repeat=2)
          for a in masks(r) for b in masks(c)]
idx = {s:i for i,s in enumerate(states)}
N=len(states)
def bit(c,r,a,b):
    return 1 << idx[c,r,sat(a),sat(b)]
I = tuple(1<<i for i in range(N))
def steps():
    C,R=[],[]
    for c,r,a,b in states:
        C.append(sum(bit(d,r,(1<<c)|(1<<r),b|(1<<d)) for d in range(4)
                     if sat(a|(1<<d))==15))
        R.append(sum(bit(c,d,a|(1<<d),(1<<c)|(1<<r)) for d in range(4)
                     if sat(b|(1<<d))==15))
    return tuple(C),tuple(R)
C,R=steps()
def post(A,B):
    memo={0:0}
    def image(x):
        if x not in memo:
            # Cache by whole row and reuse shared suffixes.
            z=x; acc=0
            while z not in memo:
                d=z&-z
                acc |= B[d.bit_length()-1]
                z-=d
            memo[x]=acc|memo[z]
        return memo[x]
    return tuple(map(image,A))
def le(A,B):
    return all(a&b==a for a,b in zip(A,B))
def add(family,A):
    if any(le(B,A) for B in family): return False
    family[:]=[B for B in family if not le(A,B)]
    family.append(A)
    return True
def paths(letters):
    mins=[[I],[],[],[]]
    todo=deque([(0,I)])
    while todo:
        n,A=todo.popleft()
        if A not in mins[n]: continue
        for k,B in letters:
            m=min(3,n+k)
            AB=post(A,B)
            if add(mins[m],AB): todo.append((m,AB))
    return mins
def bits(x):
    while x:
        d=x&-x
        yield d.bit_length()-1
        x-=d
def common(L):
    from functools import reduce
    from operator import and_
    return tuple(map(lambda z:reduce(and_,z),zip(*L)))
def mass(A):
    return sum(a.bit_count() for a in A)
# Leave the cut vertex u alive, traverse a block boundary, and return to u.
@lru_cache(None)
def reenter(u,old,i):
    c,r,a,b=states[i]
    if sat(a|(1<<u))!=15: return 0
    return bit(u,r,old|(1<<c)|(1<<r),b|(1<<u))
def wrap(A):
    memo={}
    def back(u,old,row):
        key=(u,old,row)
        if key not in memo:
            acc=0
            for i in bits(row): acc|=reenter(u,old,i)
            memo[key]=acc
        return memo[key]
    out=[]
    for u,r,a,b in states:
        acc=0
        for v in range(4):
            old=sat(a|(1<<v))
            j=idx[v,r,sat((1<<u)|(1<<r)),sat(b|(1<<v))]
            acc|=back(u,old,A[j])
        out.append(acc)
    return tuple(out)
def save(path,data):
    import pickle
    with open(path,'wb') as f: pickle.dump(data,f)
def load(path):
    import pickle
    with open(path,'rb') as f: return pickle.load(f)
''')
sys.path.insert(0,str(work))
from transfer import *
print("workspace",work,flush=True)
base=paths([(0,C),(1,R)])
print("bare path minima",list(map(len,base)),flush=True)
E=[None]+[common([wrap(A) for A in base[k]]) for k in (1,2,3)]
print("bare common excursion sizes",[mass(x) for x in E[1:]],flush=True)
nested=paths([(0,C),(1,R)]+[(k,E[k]) for k in (1,2,3)])
F=[None]+[common([wrap(A) for A in nested[k]]) for k in (1,2,3)]
print("nested path minima",list(map(len,nested)))
print("next excursion sizes",[mass(x) for x in F[1:]],"inductive inclusions",
      [le(E[k],F[k]) for k in (1,2,3)])
save(work/"tables",(E,F,nested))
```
