```python
from itertools import product, combinations
from collections import Counter

# Normalize the current hub, preceding hub, and left junction to 3,0,1.
# If the first triangle is marked, its guard already satisfies the left
# junction: the first internal rim vertex need not avoid color 0.
def initial(mark):
    return frozenset((1,y,mark,2|(1<<y),mark) for y in range(3)
                     if (y!=1 if mark else y!=0))

def advance(states,mark):
    return frozenset((y,z,mark,S|(1<<z),hit|mark)
                     for x,y,left,S,hit in states for z in range(3)
                     if (not mark or y!=z) and (left or mark or x!=z))

def endpoints(states):
    # The hub has its real preceding hub (color 0) as a neighbor.
    return sum(1<<z for z in range(3)
               if any(y==z and (hit or (S|1)==7) for _,y,_,S,hit in states))

def direct(m,word):
    possible=0
    for rim in product(range(3),repeat=m):
        c=[1,*rim,3,0]; hub=m+1; prev=m+2
        G=[set() for _ in c]
        def edge(u,v):
            G[u].add(v); G[v].add(u)
        edge(prev,0); edge(prev,hub)
        for j in range(m):
            edge(hub,j); edge(hub,j+1); edge(j,j+1)
        for j,b in enumerate(word):
            if not b: continue
            t=(hub,j,j+1); colors={c[v] for v in t}
            if len(colors)!=3: break
            g=len(c); c.append(6-sum(colors)); G.append(set(t))
            for v in t: G[v].add(g)
        else:
            required=[*range(m),hub,*range(prev+1,len(c))]
            if all(len({c[w] for w in G[v]})>=min(3,len(G[v])) for v in required):
                possible|=1<<c[m]
    return possible

for m in range(2,7):
    for w in product((0,1),repeat=m):
        s=initial(w[0])
        for z in w[1:]: s=advance(s,z)
        assert endpoints(s)==direct(m,w)

level={initial(b) for b in (0,1)}
levels={}; m=1; two=set(); long=set()
while frozenset(level) not in levels:
    levels[frozenset(level)]=m
    hist=Counter(map(endpoints,level))
    if m==2: two.update(hist)
    if m>=3: long.update(hist)
    print("sector length",m,"distinct states",len(level),"endpoint masks",sorted(hist.items()))
    level={advance(s,b) for s in level for b in (0,1)}
    m+=1
repeat=levels[frozenset(level)]
assert repeat>=3
print("exact level repetition",m,repeat,"all length >=3 endpoint masks",sorted(long))

# Two colors are available at a junction: those different from its
# two incident hubs. Compose the sector tables, retaining the actual
# hub colors. Test closed cycles without choosing a favorite cap coloring.
def palette(p,a): return sorted({0,1,2,3}-{p,a})
def relation(p,a,q,mask):
    A=palette(p,a); B=palette(a,q); out=0
    for i,b in enumerate(A):
        leftover=next(iter({0,1,2,3}-{a,p,b}))
        for j,e in enumerate(B):
            if mask & (1<<(p,b,leftover).index(e)):
                out |= 1<<(2*i+j)
    return out
def mul(A,B):
    return sum(1<<(2*i+j) for i in range(2) for j in range(2)
               if any(A&(1<<(2*i+k)) and B&(1<<(2*k+j)) for k in range(2)))
def rings(masks):
    level={(0,1,9):()}; seen={}; k=0
    while frozenset(level) not in seen:
        seen[frozenset(level)]=k
        for (p,a,T),word in level.items():
            if k>=3 and (p,a)==(0,1) and not T&9:
                return ("restricted interface failed",k,word,T)
        nxt={}
        for (p,a,T),word in level.items():
            for q in range(4):
                if q==a: continue
                for mask in masks:
                    key=(a,q,mul(T,relation(p,a,q,mask)))
                    nxt.setdefault(key,word+((q,mask),))
        level=nxt; k+=1
    return ("all closed cycles pass",k,seen[frozenset(level)],len(level))
print("cycles, sectors >=3:",rings(long))
print("cycles, sectors >=2:",rings(long|two))

# Strong recursive gadget test. Prescribe a rainbow exterior triangle.
# Check the three exterior vertices too, using ONLY edges in the patch.
# If this holds under every marking, the patch can itself replace a
# canonical guard in a larger witness; only the three corners lose that
# guard, and the replacement independently satisfies all three.
outer=(0,1,2)
octfaces=[tuple(j+3 if s>>j&1 else j for j in range(3)) for s in range(1,8)]
tetfaces=[(0,1,3),(1,2,3),(2,0,3)]
for name,F,n in (("tetrahedron",tetfaces,4),("octahedron",octfaces,6)):
    A=[set() for _ in range(n)]
    for t in [outer,*F]:
        for u,v in combinations(t,2): A[u].add(v); A[v].add(u)
    hist=Counter(); failures=[]; minm=[]; least=10**9
    for M in range(1<<len(F)):
        count=0
        for w in product(range(4),repeat=n-3):
            c=[0,1,2,*w]; G=[r.copy() for r in A]
            for j,t in enumerate(F):
                if not M>>j&1: continue
                s={c[v] for v in t}
                if len(s)!=3: break
                g=len(c); c.append(6-sum(s)); G.append(set(t))
                for v in t: G[v].add(g)
            else:
                count+=all(len({c[u] for u in G[v]})>=min(3,len(G[v])) for v in range(len(G)))
        hist[count]+=1
        if not count: failures.append(M)
        if count<least: least=count; minm=[]
        if count==least: minm.append(M)
    print(name,"all-vertices normalized witness histogram",sorted(hist.items()),
          "failed masks",failures,"minimum attained at",minm)
```
