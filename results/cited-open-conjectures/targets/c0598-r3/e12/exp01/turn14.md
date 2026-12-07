```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from math import comb

# A compact realization suggested by the SAT models: two disjoint C4s
# in U, one private to each A-anchor, joined completely to each other.
n=24
A=(0,1); B=(2,3,4); D=A+B
parts=((5,6),(7,8),(9,10),(11,12))
U=tuple(range(5,13))
g=[0]*n
def edge(i,j):
    assert i!=j
    g[i]|=1<<j; g[j]|=1<<i
for i,j in product(A,B): edge(i,j)
for i,P in enumerate(parts):
    for u in P: edge(i//2,u)
    for Q in parts[:i]:
        for u,v in product(P,Q): edge(u,v)
for b,leaves in zip(B,(range(13,17),range(17,21),range(21,24))):
    for u in leaves: edge(b,u)
FULL=(1<<n)-1
N=[m|1<<u for u,m in enumerate(g)]
def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m-=z
def mask(S): return sum(1<<u for u in S)
def component(m,start,complement=False):
    reach=todo=1<<start
    while todo:
        z=todo&-todo;todo-=z;u=z.bit_length()-1
        new=(~N[u] if complement else g[u])&m&~reach
        reach|=new;todo|=new
    return reach
def pattern(I):
    m=mask(I)
    deg=sorted((m&g[u]).bit_count() for u in I)
    if deg!=[1,1]+[2]*(len(I)-2) and deg!=[2]*len(I):return None
    if component(m,I[0])!=m:return None
    return 'P' if deg[0]==1 else 'C'
print('order, edges, max degree, connected:',n,sum(x.bit_count() for x in g)//2,
      max(x.bit_count() for x in g),component(FULL,0)==FULL)
for t in range(2,7):
    counts=Counter();examples={}
    for I in combinations(range(n),t):
        p=pattern(I)
        if p:
            counts[p]+=1
            examples.setdefault(p,I)
    print('induced vertex sets',t,'of',comb(n,t),'paths',counts['P'],
          'cycles',counts['C'],'examples',examples)

for t in range(2,6):
    roots=[]
    for I in combinations(range(n),t):
        covered=0
        for u in I:covered|=N[u]
        if covered!=FULL:continue
        m=mask(I)
        if component(m,I[0],True)!=m: roots.append(I)
    print('dominating biclique vertex sets of size',t,len(roots),'first',roots[:1])

rectangles=Counter(); examples={}
for t in (4,5,6):
    for I in combinations(U,t):
        if pattern(I)!='C':continue
        m=mask(I)
        rect=(tuple(a for a in A if not g[a]&m),tuple(b for b in B if not g[b]&m))
        rectangles[t,rect]+=1
        examples.setdefault((t,rect),I)
print('U is one component:',component(FULL^mask(D),U[0])==mask(U))
print('hole rectangles (length, shores, multiplicity, example):',
      [(t,r,c,examples[t,r]) for (t,r),c in rectangles.items()])
print('covered pairs',sorted({p for t,(a,b) in rectangles for p in product(a,b)}))

# Literal game recurrence on unordered multisets, independent of the
# tensor solver: intersections over cop moves, unions over robber replies.
def solve(k):
    positions=list(combinations_with_replacement(range(n),k))
    idx={C:i for i,C in enumerate(positions)}
    moves=[];T=[]
    for C in positions:
        moves.append(tuple({idx[tuple(sorted(M))] for M in product(*(bits(N[u]) for u in C))}))
        safe=FULL
        for u in C:safe&=~N[u]
        T.append(safe)
    first=None;rounds=[]
    while True:
        rounds.append((sum(v.bit_count() for v in T),sum(v!=0 for v in T)))
        if first is None and 0 in T:first=(len(rounds)-1,positions[T.index(0)])
        replies=[]
        for m in T:
            r=0
            for u in bits(m):r|=N[u]
            replies.append(r)
        T1=[]
        for i,ms in enumerate(moves):
            m=T[i]
            for j in ms:m&=replies[j]
            T1.append(m)
        if T1==T:break
        T=T1
    print(k,'cop(s): (safe states, placements covered) through fixed point',rounds,
          'first uncovered (iteration,placement)',first)
    return first is not None
wins=[solve(k) for k in (1,2,3)]
print('exact cop number:',wins.index(True)+1 if any(wins) else '>3')
```
