```python
from itertools import combinations
from collections import Counter

q=4
n=3*q+1
F=(1<<n)-1
L=(1<<q)-1
R=L<<q
Z=L<<(2*q)
h=1<<(3*q)
G=[0]*n
def edge(i,j):
    G[i]|=1<<j
    G[j]|=1<<i
for i in range(q):
    for j in range(q):
        if i!=j: edge(i,q+j)
    edge(i,2*q+i); edge(q+i,2*q+i); edge(2*q+i,3*q)
    for j in range(i): edge(2*q+i,2*q+j)

def bits(m):
    while m:
        t=m&-m
        yield t.bit_length()-1
        m^=t

def pathsets(k):
    def go(p,remain):
        if len(p)==k:
            if p[0]<p[-1]: yield p
        else:
            v=p[-1]
            for w in bits(G[v]&remain):
                yield from go(p+(w,),remain&~G[v])
    for v in range(n): yield from go((v,),F^(1<<v))

paths={k:list(pathsets(k)) for k in (2,3,4,5,6)}
assert not paths[6]
single={}
double={}
def bad(t,m):
    single.setdefault(t,set()).add(m)
def noedge(t,a,b):
    double.setdefault(t,set()).update(((a,b),(b,a)))
for k in (3,4,5):
    for p in paths[k]:
        t=sum(1<<v for v in p)
        rem=F^t
        for v in p: rem&=~G[v]
        for i in (p[0],p[-1]):
            e=1<<i
            if k==5: bad(t,e)
            if k==4:
                noedge(t,0,e)
                for w in bits(rem): bad(t|1<<w,e|1<<w)
            if k==3:
                for w in bits(rem):
                    noedge(t|1<<w,e,1<<w)
                    for u in bits(rem&G[w]): bad(t|1<<w|1<<u,e|1<<w)
for v,w in paths[2]:
    t=1<<v|1<<w
    rem=F&~(t|G[v]|G[w])
    for a,b in paths[2]:
        if (1<<a|1<<b)&~rem: continue
        for i in (v,w):
            for j in (a,b): noedge(t|1<<a|1<<b,1<<i,1<<j)
types=[m for m in range(1,F+1) if not any((t&m) in bads for t,bads in single.items())]
miss=[m for m in types if not m&(Z|h)]
gate=[m for m in types if not any((0,m&t) in bads for t,bads in double.items())]
print('13-vertex core: P5,P6 counts',len(paths[5]),len(paths[6]),
      'nonzero P6-free types',len(types),'missing distinguished star',miss,
      'gateways to zero',len(gate),'omitted-column z type',Z|h,
      'can be gateway?',(Z|h) in gate)
extra=next((p for p in paths[4] if ((Z|h)&sum(1<<v for v in p)) in (1<<p[0],1<<p[-1])),None)
print('explicit P4 certifying (Z|h) cannot touch zero',extra)
print('gateway minimum cardinality',min(m.bit_count() for m in gate),
      'minimal gateway masks',sorted(m for m in gate if not any(s!=m and s&m==s for s in gate)))

size=n+len(types); allv=(1<<size)-1
N=[x|1<<i for i,x in enumerate(G)]
board=N[:]+[(allv^F)|m for m in types]
for i,m in enumerate(types,n):
    for v in bits(m): board[v]|=1<<i
for t,bads in double.items():
    group={}
    for i,m in enumerate(types,n):
        v=t&m
        group[v]=group.get(v,0)|(1<<i)
    for a,b in bads:
        rm=group.get(b,0)
        if rm:
            for i in bits(group.get(a,0)): board[i]&=~rm
assert all(m>>v&1 for v,m in enumerate(board))
print('possible unordered distinct adjacent type pairs',
      sum((m>>n).bit_count()-1 for m in board[n:])//2)

def test(A,B,legal_types):
    universe=F|sum(1<<(n+i) for i,m in enumerate(types) if legal_types(m))
    Q=universe&~(A|B)
    cover=0
    for v in bits(A|B): cover|=board[v]
    if Q&~cover: return 'nondominating',(Q&~cover).bit_count()
    S=[Q&~board[v] for v in range(n)]
    targets={Q&~(board[a]|board[b]) for a in bits(A) for b in bits(B)}
    memo={0:0}
    def reach(m):
        if m not in memo:
            if m.bit_count()<20:
                out=0
                for i in bits(m): out|=board[i]
            else: out=sum(1<<i for i,row in enumerate(board) if row&m)
            memo[m]=out
        return memo[m]
    hist=[]
    while True:
        hist.append(sum(m.bit_count() for m in S))
        ok=[]
        for sy in S:
            u=Q
            for t in targets: u&=reach(sy&t)
            ok.append(u)
        T=[]
        for x,s in enumerate(S):
            for y in bits(N[x]): s&=ok[y]
            T.append(s)
        if T==S: break
        S=T
    sizes=[(m&t).bit_count() for m in S for t in targets]
    return hist,(min(sizes),max(sizes))

for i in (0,4,8,12):
    A=1<<i; B=G[i]
    print('center',i,'all nonzero types',test(A,B,lambda m:True),
          'original star dominates',test(A,B,lambda m:bool(m&(Z|h))),flush=True)
for klass,missing in [('just L',L),('just R',R),('both layers',L|R)]:
    print('center 0 adding exceptional',klass,
          test(1,G[0],lambda m:bool(m&(Z|h)) or m==missing))
```
