```python
from pathlib import Path
from ast import literal_eval
from collections import Counter
from itertools import combinations
from math import gcd
from time import monotonic
w, = Path.cwd().glob("sixhit7_*")
exec((w/"arith.py").read_text())
start=monotonic()
tors=literal_eval((w/"tors.txt").read_text())

def orderE(e,p):
    return p+1+sum(0 if (h:=prod(x-b for b in e)%p)==0 else 1 if pow(h,(p-1)//2,p)==1 else -1 for x in range(p))

qstats=Counter()
forbid=[]
other=[]
for T in tors:
    e,L=chart(T)
    if any(mulmod(24,(0,L%p),e,p) is not None for p in (67,71,73,79,83)):
        continue
    rk=descent(e)
    qstats["rank bound",rk]+=1
    if rk: continue
    bound=0
    for p in (59,61,67,71,73,79,83,89,97,101,103,107,109):
        bound=gcd(bound,orderE(e,p))
        if bound==8: break
    qstats["rank zero, torsion divides",bound]+=1
    if bound==8:
        # The smooth intersection of two quadrics for four square hits
        # has eight distinct constant sign points. Its Jacobian is the
        # split cubic here: the product map to the quartic is degree
        # four and is the quotient by its full sign-change Klein four
        # of translations, i.e. by its full rational 2-torsion.
        forbid.append(T)
    else: other.append((T,bound))
(w/"forbid4.txt").write_text(repr(forbid))
print("Quartet descent:",qstats,"extra-torsion sample:",other[:10])
F=set(forbid)
five=set(canon((0,)+tail) for tail in combinations(range(1,19),4))
print("Short five-hit patterns excluded by an eight-point quartet:",sum(any(canon(I) in F for I in combinations(S,4)) for S in five))
six=set(canon((0,)+tail) for tail in combinations(range(1,19),5) if len({0}|{s%7 for s in tail})==6)
six=[S for S in sorted(six,key=lambda s:(s[-1],s)) if not any(canon(I) in F for I in combinations(S,4))]
stats=Counter(); low=[]
for S in six:
    e,L=chart(S)
    r=descent(e)
    stats[r]+=1
    if r<=1: low.append((S,r))
(w/"shortlow.txt").write_text(repr(low))
print("Short eligible sextuples after certified quartets:",len(six),"rank upper bounds:",sorted(stats.items()))
print("Rank <=1:",low[:50],"; elapsed seconds:",round(monotonic()-start,1))
```
