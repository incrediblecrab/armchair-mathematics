```python
from pathlib import Path

src = r'''
from itertools import permutations, combinations, combinations_with_replacement, product
from collections import defaultdict, Counter

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(g,m):
    return tuple(a | (((m>>i)&1)<<len(g)) for i,a in enumerate(g)) + (m,)

def union(xs):
    a=0
    for x in xs: a |= x
    return a

cycle=tuple((1<<((v+1)%6)) | (1<<((v-1)%6)) for v in range(6))
base=add(add(cycle,42),21|64)
A=(0,2,4)
B=(1,3,5)

def key(g,U):
    return sum(((g[v]>>w)&1)<<i for i,(v,w) in enumerate(combinations(U,2)))

bad1=defaultdict(set)
bad2=[defaultdict(lambda:defaultdict(set)) for _ in range(2)]
for p in permutations(range(6)):
    if p[0]>p[-1]: continue
    g=[0]*6
    for v,w in zip(p,p[1:]):
        g[v]|=1<<w
        g[w]|=1<<v
    bad1[key(g,range(5))].add(g[5]&31)
    bad2[(g[5]>>4)&1][key(g,range(4))][g[4]&15].add(g[5]&15)

def lift(m,U):
    return sum(1<<U[i] for i in bits(m))

def valid(g):
    n=len(g)
    full=(1<<n)-1
    ok=bytearray([1])*(full+1)
    for U in combinations(range(n),5):
        e=bad1.get(key(g,U))
        if not e: continue
        a=[lift(x,U) for x in e]
        outside=full^sum(1<<v for v in U)
        b=outside
        while True:
            for z in a: ok[z|b]=0
            if b==0: break
            b=(b-1)&outside
    return [i for i in range(1,1<<n) if i&63 and ok[i]]

def relations(g,M,edge=1):
    n=len(g)
    L=len(M)
    allow=[(1<<L)-1]*L
    for U in combinations(range(n),4):
        R=bad2[edge].get(key(g,U))
        if not R: continue
        pattern=sum(1<<v for v in U)
        group=defaultdict(int)
        for i,m in enumerate(M):
            group[m&pattern]|=1<<i
        for a,bads in R.items():
            who=group.get(lift(a,U),0)
            if not who: continue
            forbid=union(group.get(lift(b,U),0) for b in bads)
            if forbid:
                for i in bits(who): allow[i]&=~forbid
    return allow

class Game:
    def __init__(self,g):
        self.g=g
        n=self.n=len(g)
        M=self.M=valid(g)
        closed=[a|(1<<i) for i,a in enumerate(g)]
        self.profiles=closed+M
        adj=self.adj=closed.copy()
        pairs=relations(g,M)
        for i,(m,row) in enumerate(zip(M,pairs)):
            j=n+i
            adj.append(m | (row<<n) | (1<<j))
            for v in bits(m): adj[v]|=1<<j
        C=self.C=list(combinations_with_replacement(range(n),3))
        ix=self.ix={c:i for i,c in enumerate(C)}
        self.moves=[sorted({ix[tuple(sorted(d))] for d in product(*(bits(closed[v]) for v in c))}) for c in C]
        self.T0=[sum(1<<j for j,m in enumerate(self.profiles) if not m&union(1<<v for v in c)) for c in C]
    def solve(self):
        T=self.T0.copy()
        hist=[]
        while True:
            hist.append(sum(x.bit_count() for x in T))
            pred=[union(self.adj[j] for j in bits(t)) for t in T]
            U=T.copy()
            for i,ds in enumerate(self.moves):
                for d in ds:
                    U[i]&=pred[d]
                    if not U[i]: break
            if U==T: return T,hist
            T=U
    def challenges(self,C,r,T):
        out=[]
        for d in self.moves[self.ix[C]]:
            opts=T[d]&self.adj[r]
            if opts&((1<<self.n)-1): continue
            masks=tuple(self.M[i] for i in bits(opts>>self.n))
            out.append((len(masks),self.C[d],masks))
        return sorted(out)

def permsbase():
    for h in (0,2,4):
        for d in (-1,1):
            yield tuple((h+d*v)%6 for v in range(6))+(6,7)
def perm_mask(m,p): return sum(1<<p[v] for v in bits(m))
'''
Path("domc6_exp_lib.py").write_text(src)
exec(src)
gm=Game(base)
T,hist=gm.solve()
assert hist==[2728]
ch=gm.challenges(B,7,T)
print("full/full: mandatory outside replies from (B,y), by number of types:",
      sorted(Counter(a for a,d,z in ch).items()))
a,D,opts=ch[0]
print("challenge",D,"allowed masks on 0..7:",opts)
stabilizer=[p for p in permsbase() if tuple(sorted(p[v] for v in D))==D]
orbits=defaultdict(list)
for m in opts: orbits[min(perm_mask(m,p) for p in stabilizer)].append(m)
for m,orb in sorted(orbits.items()):
    child=Game(add(base,m))
    T,h=child.solve()
    print("new mask",m,"mult",len(orb),"types",len(child.M),"T sizes",h,
          "openings surviving",sum(bool(t) for t in T),
          "states (A,x)/(B,y)/(D,z)",*[bool(T[child.ix[c]]&(1<<r))
                                        for c,r in [(A,6),(B,7),(D,8)]],
          "best next challenge",next(iter(child.challenges(D,8,T)),None),flush=True)
```
