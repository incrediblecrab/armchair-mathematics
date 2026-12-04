```python
from pathlib import Path
import sys
work = Path("/tmp/quartet57_g1qd8iyr")
sys.path.insert(0, str(work))
src = r'''
from quartets import *
from collections import Counter
from pysat.solvers import Minicard

@lru_cache(None)
def catalogue():
    forbidden, unresolved = [], []
    primitive, actual, exceptional = Counter(), Counter(), []
    largest = 0
    for w in range(3,57):
        for u,v in combinations(range(1,w),2):
            if gcd(gcd(u,v),w)!=1: continue
            z=certify(u,v,w)
            tag=z[0]
            primitive[tag]+=1
            for g in range(1,56//w+1):
                for i in range(57-g*w):
                    I=(i,i+g*u,i+g*v,i+g*w)
                    actual[tag]+=1
                    if tag=='open':
                        unresolved.append(I)
                    elif tag=='zero':
                        # Check each actual placement, not just its primitive shape.
                        ws=windows(I,57)
                        largest=max([largest]+[len(h) for t,h in ws])
                        good=[(t,h) for t,h in ws if len(h)>=13]
                        if good: exceptional.append((I,good))
                        else: forbidden.append(I)
    assert sum(actual.values())==57*56*55*54//24
    return forbidden,unresolved,primitive,actual,largest,exceptional

def solver(optimistic=False):
    forbidden,unresolved,*_=catalogue()
    s=Minicard()
    for I in forbidden: s.add_clause([-(n+1) for n in I])
    if optimistic:
        for I in unresolved: s.add_clause([-(n+1) for n in I])
    s.add_atmost([-(n+1) for n in range(57)],44)
    # Apply each known interval bound also to every dilated subprogression.
    def cap(k):
        if k<=3: return k
        if k==4: return 3  # Fermat's four-square theorem
        if k==5: return 4  # by Q(6)=4
        return sum(isqrt(1+24*n)**2==1+24*n for n in range(k))
    for step in range(1,19):
        maxk=min(52,1+56//step)
        for k in range(4,maxk+1):
            b=cap(k)
            if k<maxk and cap(k+1)==b: continue
            for start in range(57-step*(k-1)):
                s.add_atmost([1+start+step*j for j in range(k)],b)
    return s

def probe(s,N,budget):
    s.conf_budget(budget)
    status=s.solve_limited(assumptions=[-(n+1) for n in range(N,57)])
    if status is not True: return status,None
    H=tuple(x-1 for x in s.get_model() if 1<=x<=57)[:13]
    assert len(H)==13 and max(H)<N
    profile=Counter(certify(*canon(I)[0])[0] for I in combinations(H,4))
    return status,(H,dict(profile))
'''
(work/"cover.py").write_text(src)
from cover import *
f,o,p,a,m,e=catalogue()
print("primitive curves",dict(p),"actual quartets",dict(a),
      "largest count from rank-zero nontconstant slopes, including zero",m,
      "13-hit exceptions",e,flush=True)
for optimistic in (False,True):
    s=solver(optimistic)
    for N in (53,54,55,56,57):
        print("all open quartets also banned" if optimistic else "certified exclusions only",
              N,probe(s,N,12000),flush=True)
    s.delete()
```
