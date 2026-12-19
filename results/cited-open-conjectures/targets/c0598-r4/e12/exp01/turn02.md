```python
import tempfile
from pathlib import Path
work = Path(tempfile.mkdtemp(prefix="c6relay_"))
lib = work / "relay.py"
lib.write_text(r'''
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations,product
from functools import reduce
from operator import or_
from collections import defaultdict, Counter

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m^=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

cycle=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
def sig(A,I):
    return sum(((A[j]>>i)&1)<<k for k,(i,j) in enumerate(comb(I,2)))

# F1 and F2 encode all induced P6 obstructions on respectively
# five named vertices plus one new, and four named plus two new.
F1=defaultdict(set)
F2=defaultdict(set)
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]):
        E[i]|=1<<j
        E[j]|=1<<i
    F1[sig(E,range(5))].add(E[5]&31)
    F2[sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))

def lift(I,z):
    return sum((1<<i) for k,i in enumerate(I) if z>>k&1)

def masks(A):
    U=set(range(1<<len(A)))
    for I in comb(range(len(A)),5):
        S=sig(A,I)
        if S not in F1: continue
        mi=sum(1<<i for i in I)
        bad={lift(I,z) for z in F1[S]}
        U={m for m in U if m&mi not in bad}
    return sorted(U)

class Game:
    def __init__(self,A):
        self.A=A
        n=self.n=len(A)
        self.Z=Z=masks(A)
        h=len(Z)
        B=(1<<h)-1
        ok=[[B]*h for _ in range(2)]
        for I in comb(range(n),4):
            S=sig(A,I)
            if S not in F2: continue
            mi=sum(1<<i for i in I)
            group=defaultdict(int)
            for k,z in enumerate(Z):
                group[z&mi]|=1<<k
            M=[lift(I,i) for i in range(16)]
            for a,b,e in F2[S]:
                bad=group[M[b]]
                if bad:
                    for k in bits(group[M[a]]):
                        ok[e][k]&=~bad
        self.conf=[B&~(a|b) for a,b in zip(*ok)]
        self.adj=[A[j]|1<<j|sum(1<<(n+k) for k,z in enumerate(Z) if z>>j&1) for j in range(n)]
        self.adj += [z|((ok[1][k]|(1<<k))<<n) for k,z in enumerate(Z)]
        self.all=(1<<(n+h))-1
        self.rows=rows=list(cwr(range(n),3))
        self.ix=ix={c:i for i,c in enumerate(rows)}
        self.moves=[]
        self.safe=[]
        for c in rows:
            self.safe.append(self.all&~reduce(or_,(self.adj[j] for j in c)))
            self.moves.append(tuple(sorted({ix[tuple(sorted(d))] for d in product(*(bits(A[j]|1<<j) for j in c))})))
    def delete(self,U=None,watch=(),stop=False):
        if U is None: U=self.all
        W=[s&U for s in self.safe]
        hist=[]
        while True:
            hist.append(tuple(bool(W[self.ix[tuple(sorted(c))]]>>r&1) for c,r in watch))
            if stop and not all(hist[-1]): break
            D={}
            for w in set(W):
                D[w]=reduce(or_,(self.adj[k] for k in bits(w)),0)
            pre=[D[w] for w in W]
            W2=[]
            for w,M in zip(W,self.moves):
                for i in M:
                    w&=pre[i]
                    if not w: break
                W2.append(w)
            if W2==W: break
            W=W2
        return W,hist
watch=(((6,0,1),3),((0,1,2),4),((1,2,3),5))
''')
exec(compile(lib.read_text(),str(lib),"exec"))
print("library",lib)
for vm in (35,19,51):
    A=add(cycle,vm)
    G=Game(A)
    W,hist=G.delete(watch=watch)
    print("vm",vm,"conflicting mask pairs",sum(x.bit_count() for x in G.conf)//2,
          "joint unrestricted history",hist,
          "stable safe states",sum(w.bit_count() for w in W))
```

