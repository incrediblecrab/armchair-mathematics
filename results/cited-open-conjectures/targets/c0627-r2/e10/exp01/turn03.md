```python
from pathlib import Path
import json
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

src = r'''
from itertools import product
import numpy as np

pw = 3**np.arange(6)
digits = (np.arange(729)[:,None]//pw%3).astype(np.int16)
weights = digits.sum(axis=1)
shifts = np.flatnonzero(weights%3==0)
neg = (-digits%3)@pw
add = np.zeros((729,729),np.int16)
for j in range(6):
    add += ((digits[:,j,None]+digits[None,:,j])%3*pw[j]).astype(np.int16)
# 63 and 72 test the 13- and 4-term complements against the full residual total.
target = np.isin(np.arange(100), [9,18,36,45,63,72])

class Core:
    def __init__(self, record):
        pc,H,L,z = record
        self.z = z
        self.mx = np.array([3*a+2 for a in pc]+[8]*len(H)+[5]*len(L))
        D = digits[H+L].T.copy()
        D[-1] += (-1-D.sum(axis=0))%9
        self.D = D
        n = len(H)+len(L)
        self.groups = {}
        for u in product(range(3),repeat=n):
            if not any(u):
                continue
            r = (D@u)%3
            # y=u+3t. Six pivot counts modulo nine are D*y+3*Hlift*u.
            tt = np.array(list(product(*(range(1+(mx-a)//3)
                             for mx,a in zip(self.mx[6:],u)))),dtype=np.int16)
            y = np.array(u,dtype=np.int16)+3*tt
            x = (y@D.T)%9
            carry = (x//3)@pw
            self.groups[u] = (r,y,y.sum(axis=1),carry)
        self.dirs = [u for u in self.groups if next(a for a in u if a)==1]

    def test(self, c):
        def mass(u):
            r = self.groups[u][0]
            rr = np.r_[r,u]
            return int(np.prod((c-rr)//3+1))
        # Direction and its negative see opposite shifts, not independent ones.
        dirs = [(u,tuple(-a%3 for a in u)) for u in self.dirs]
        dirs.sort(key=lambda pair: -sum(mass(u) for u in pair))
        best = 0
        for num,(u,v) in enumerate(dirs,1):
            left = np.arange(243)
            for vec,op in [(u,shifts),(v,neg[shifts])]:
                r,y,l,carry = self.groups[vec]
                use = np.all(y<=c[6:],axis=1)
                ok = np.all(r+3*digits<=c[:6],axis=1)
                lengths = l[use,None]+r.sum()+3*weights[None,:]
                good = target[lengths] & ok[None,:]
                idx = add[carry[use,None],op[left]]
                covered = good[np.arange(len(idx))[:,None],idx].any(axis=0)
                left = left[~covered]
                if not len(left):
                    return num,243,u
            best = max(best,243-len(left))
        return 0,best,None
'''
Path("egz76_shift.py").write_text(src)
from egz76_shift import Core
records = json.loads(Path("egz76_marked_survivors.json").read_text())
stats = Counter()
pending = []
maxdir = 0
for i,rec in enumerate(records):
    core = Core(rec)
    mx,z = core.mx,core.z
    # Every surviving profile has positionwise maximum residual length 78.
    # Enumerate exactly the two one-unit losses, allowing both at one point.
    top = np.r_[mx,np.full(z,2,dtype=int)]
    assert len(top)==12 and sum(top)==78
    cases = []
    for a,b in combinations_with_replacement(range(12),2):
        c = top.copy()
        c[a] -= 1
        c[b] -= 1
        anchors = np.flatnonzero(c==0).tolist() if min(c)==0 else list(range(12))
        cases.append((a,b,c,anchors))
    common = core.test(mx-2)
    if common[0]:
        maxdir = max(maxdir,common[0])
    else:
        singles = core.test(mx-1)
        if singles[0]:
            maxdir = max(maxdir,singles[0])
    hits = Counter()
    for a,b,c,anchors in cases:
        if common[0]:
            stage = "all minus two"
        elif a!=b and singles[0]:
            stage = "all minus one"
        else:
            result = core.test(c[:len(mx)])
            if result[0]:
                stage = "individual"
                maxdir = max(maxdir,result[0])
            else:
                stage = "pending"
                pending.append([i,a,b,anchors,result[1]])
        hits[stage] += 1
        stats[stage,"caps"] += 1
        stats[stage,"anchors"] += len(anchors)
    print(i,"positive columns",len(mx),"minimum result",common[:2],dict(hits),flush=True)
Path("egz76_pending.json").write_text(json.dumps(pending))
print("marked exact counts:",dict(stats),"largest first successful direction index",maxdir)
print("unresolved (record,losses,anchors,best shift coverage):",len(pending),pending[:12])
```
