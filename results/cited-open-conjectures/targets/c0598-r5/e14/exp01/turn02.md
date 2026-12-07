```python
from pathlib import Path
import json
d = Path("/tmp/star5_atupvd_4")
assert (d / "seeds.json").exists()
src = r'''
from itertools import combinations, permutations, product
from functools import lru_cache
from collections import Counter

E = list(combinations(range(5),2))
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b
def seed(h,w):
    A=[0]*11
    def edge(i,j):
        A[i]|=1<<j
        A[j]|=1<<i
    for i in range(1,6):
        edge(0,i); edge(i,i+5)
    for k,(i,j) in enumerate(E):
        if not h>>k&1: edge(i+1,j+1)
        if w>>k&1: edge(i+6,j+6)
    return tuple(A)
def add(A,m):
    return tuple(a | ((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def cb(S):
    return sum(1<<i for i in S)
def key(A,S):
    return sum(((A[i]>>j)&1)<<k for k,(i,j) in enumerate(combinations(S,2)))
bad5={}
bad4={}
for p in permutations(range(6)):
    e=set(tuple(sorted(t)) for t in zip(p,p[1:]))
    key5=sum((pair in e)<<k for k,pair in enumerate(E))
    v5=sum(((i,5) in e)<<i for i in range(5))
    bad5.setdefault(key5,set()).add(v5)
    key4=sum((pair in e)<<k for k,pair in enumerate(combinations(range(4),2)))
    v4=sum(((i,4) in e)<<i for i in range(4))
    bad4.setdefault(key4,{}).setdefault(v4,set()).add((v5&15,v5>>4))
def project_masks(S):
    a=[0]
    for v in S: a += [b | 1<<v for b in a]
    return a
def pattern_classes(yes,full,S):
    a=[full]
    for v in S:
        col=yes[v]
        a=[b & ~col for b in a]+[b & col for b in a]
    return a
class Node:
    def __init__(self,A,X):
        self.A=A; self.X=X; self.n=len(A)
        self.full=(1<<len(X))-1
        self.yes=[sum(1<<k for k,m in enumerate(X) if m>>v&1) for v in range(len(A))]
        self.table=None
    def tables(self):
        if self.table is not None: return
        table=[]
        for S in combinations(range(self.n),4):
            k=key(self.A,S)
            if k not in bad4: continue
            cols=pattern_classes(self.yes,self.full,S)
            values=project_masks(S)
            rule={}
            for m,ls in bad4[k].items():
                a=b=0
                for y,xy in ls:
                    if xy: b|=cols[y]
                    else: a|=cols[y]
                if a or b: rule[values[m]]=(a,b)
            if rule: table.append((values[-1],rule))
        self.table=table
    def child(self,m):
        self.tables()
        a=b=self.full
        for S,rule in self.table:
            v=rule.get(m&S)
            if v:
                a &= ~v[0]; b &= ~v[1]
        X=[self.X[k] for k in bits(a)]+[self.X[k]|(1<<self.n) for k in bits(b)]
        return Node(add(self.A,m),X)
def base(h,w):
    A=seed(h,w); X=[m for m in range(2048) if m&63]
    tmp=Node(A,X); keep=tmp.full
    for S in combinations(range(11),5):
        k=key(A,S)
        if k in bad5:
            cols=pattern_classes(tmp.yes,tmp.full,S)
            for m in bad5[k]: keep &= ~cols[m]
    return Node(A,[X[i] for i in bits(keep)])
def biclique(A,S):
    rem=S
    seen=todo=S&-S
    while todo:
        b=todo&-todo; todo^=b
        nxt=S & ~seen & ~A[b.bit_length()-1]
        seen|=nxt; todo|=nxt
    return seen!=rem
def small(N):
    A=N.A; n=N.n; allv=(1<<n)-1
    for size in range(2,6):
        for vs in combinations(range(n),size):
            s=cb(vs); cover=s; covered=0
            for v in vs: cover|=A[v]; covered|=N.yes[v]
            if cover==allv and covered==N.full and biclique(A,s): return vs
def safe(N,D):
    cover=cb(set(D)); seen=0
    for v in D: cover|=N.A[v]; seen|=N.yes[v]
    return ((1<<N.n)-1)^cover, N.full^seen
def opening_block(N):
    for D in combinations(range(N.n),3):
        a,b=safe(N,D)
        if not (a or b): return D
def immediate(N,C,r):
    A=N.A
    if any(A[r]>>v&1 or r==v for v in C): return C
    moves=[list(bits(A[v]|1<<v)) for v in C]
    for D in set(tuple(sorted(t)) for t in product(*moves)):
        a,b=safe(N,D)
        if not ((a & (A[r] | 1<<r)) or (b & N.yes[r])): return D
def roots(N,i,j,ms):
    for r in range(6,N.n):
        if not N.A[r]&cb((0,i,j)): yield r,N,-r
    for m in ms: yield N.n,N.child(m),m
def induced_path(A,order):
    def rec(v,av,p):
        if len(p)==order: return p
        for w in bits(A[v]&av):
            ans=rec(w,av&~A[v],p+(w,))
            if ans: return ans
    for v in range(len(A)):
        ans=rec(v,((1<<len(A))-1)^(1<<v),(v,))
        if ans: return ans
'''
(d / "calc.py").write_text(src)
exec(src)
rows=json.loads((d/"seeds.json").read_text())
left=[]; total=Counter()
for h,w,weight,i,j,ms in rows:
    N=base(h,w)
    assert set(ms)=={m for m in N.X if not m&cb((0,i,j))}
    counts=Counter()
    for r,B,code in roots(N,i,j,ms):
        block=small(B)
        if block: reason="smaller"
        elif opening_block(B): reason="dom3"
        elif immediate(B,(0,i,j),r): reason="no_reply"
        else:
            reason="open"
            left.append((h,w,i,j,code))
        counts[reason]+=1
    total.update(counts)
    print(h,w,(i,j),"base types",len(N.X),dict(counts))
print("root totals including named vertices separately:",dict(total))
(d/"roots.json").write_text(json.dumps(left))
print("remaining:",len(left))
```
