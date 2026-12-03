```python
from itertools import product, combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType

def xor(s,t):
    return sum(1<<v for v in range(4) if any(s>>u&1 and t>>(v^u)&1 for u in range(4)))
X=[[xor(s,t) for t in range(16)] for s in range(16)]
def pile(h,E,b):
    f=[1]+[0]*(h+E.bit_count())
    for tag in [b]*h+[b^d for d in (1,2,3) if E>>(d-1)&1]:
        for j in range(len(f)-1,0,-1):
            f[j]|=X[f[j-1]][1<<tag]
    return tuple(f+[0]*(10-len(f)))
P=[(h+E.bit_count(),E,[pile(h,E,b) for b in range(4)])
   for h in range(8) for E in range(8) if h or not E
   if h+E.bit_count()<=9 and not pile(h,E,0)[8]&1]

@lru_cache(None)
def pat(a,L):
    out=[]
    for s,t,u in product(range(min(18,L)+1),repeat=3):
        r=L-s-t-u
        if not 0<=r<=27 or (s+u)%8 or (t+u)%8:continue
        for c in range(max(0,r-18),min(9,r)+1):
            for b in range(max(0,r-c-9),min(9,r-c)+1):
                for d in range(max(0,s-9),min(9,s)+1):
                    for e in range(max(0,t-9),min(9,t)+1):
                        lo=max(0,u-9)
                        for g in range(lo+(-b-a*c-d-e-lo)%8,min(u,9)+1,8):
                            out.append((r-b-c,b,c,s-d,d,t-e,e,u-g,g))
    return out

def goodline(a):
    w=[q[:3] for q in pat(a,8) if not any(q[3:]) and max(q)<8]
    ok=set()
    for n,E,fs in P:
        for m,F,gs in P:
            deps=[(c,X[fs[0][i]][gs[0][j]]) for i,j,c in w if i<=n and j<=m]
            for k,H,hs in P:
                key=n,m,k
                if key not in ok and any(not any(y&f[c] for c,y in deps) for f in hs):
                    ok.add(key)
    bad=sorted(q for q in product(range(10),repeat=3) if q not in ok and
               all(tuple(x-int(l==j) for l,x in enumerate(q)) in ok for j in range(3) if q[j]))
    return bad,max(map(sum,ok))

def cap(i,h):
    assert 1<=h<=9
    return 9*i+h

def block(w):
    return [-cap(i,h) for i,h in enumerate(w) if h]

def base(a):
    cs=[[-cap(i,h+1),cap(i,h)] for i in range(9) for h in range(1,9)]
    cs+=[[cap(2,1)]]+CardEnc.atleast(list(range(1,82)),47,top_id=81,encoding=EncType.cardnetwrk).clauses
    bad,mx=goodline(a)
    cs += [block(w) for w in bad]
    print("a",a,"max 8-free line population",mx,"minimal excluded triples",bad,flush=True)
    threshold={h:1+max([n for n,E,fs in P if not fs[0][h]&1],default=-1) for h in (2,4,6,8)}
    for w in pat(a,8)+pat(a,24):
        if all(not h or (h in threshold and threshold[h]<=9) for h in w):
            cs.append(block(tuple(threshold.get(h,0) for h in w)))
        for i,h in enumerate(w):
            if 2<=h<=7:
                # A pile of size nine must be 7+1+1, so permits every tag XOR.
                cs.append(block(w[:i]+(9,)+w[i+1:]))
    return cs

def search(cs,extra):
    with Solver(name='cadical195',bootstrap_with=cs+extra) as sl:
        sl.conf_budget(25000)
        res=sl.solve_limited()
        if res:
            m=set(sl.get_model())
            return tuple(sum(cap(i,h) in m for h in range(1,10)) for i in range(9))
        return res
for a in (2,3,4):
    cs=base(a)
    ws=pat(a,8)+pat(a,24)
    even=[w for w in ws if all(h%2==0 for h in w)]
    # All mixed differences in at most one direction: heavy count >= n-1.
    e=[block(tuple(h+int(h>0) for h in w)) for w in even]
    e += [[-cap(i,9)] for i in range(9)]
    print("one-direction population screen",search(cs,e),flush=True)
    for i,j in combinations(range(9),2):
        if (i>=3 and i in (5,6)) or (i<3 and j in (5,6)):continue
        pc=[block(tuple(h+int(k in (i,j)) for k,h in enumerate(w))) for w in ws if 0<w[i]<9 and 0<w[j]<9]
        r=search(cs,pc+[[cap(i,2)],[cap(j,2)]])
        print("independent directions",i,j,r,flush=True)
```
