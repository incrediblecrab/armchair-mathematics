```python
from collections import defaultdict, Counter
from functools import lru_cache
import time, math
start=time.monotonic()
U=(1<<31)-1
bits=[0]+[1<<(i-1) for i in range(1,32)]
planes=[sum(bits[i] for i in range(1,32) if not (i*j==0 or (i&j).bit_count()%2)) for j in range(1,32)]
through=[[j for j in range(31) if planes[j]&bits[i]] for i in range(32)]
def sig(E):
    return tuple(sorted((E&H).bit_count() for H in planes))
def colors(E):
    C=[1<<(5*(E&H).bit_count()) for H in planes]
    return [(-1,0)]+[(int(bool(E&bits[i])),sum(C[j] for j in through[i])) for i in range(1,32)]
def prep(E):
    c=colors(E); hist=Counter(c[1:]); bas=[]; pts=[0]
    for x in sorted(range(1,32),key=lambda j:hist[c[j]]):
        if x not in pts:
            bas.append(x);pts.extend([x^y for y in pts])
    groups=defaultdict(list)
    for i in range(1,32):groups[c[i]].append(i)
    return c,groups,[c[i] for i in pts]
def iso(A,B):
    c,g,src=A; cc,gg,_=B
    if g.keys()!=gg.keys() or any(len(v)!=len(gg[k]) for k,v in g.items()):return False
    def solve(v):
        n=len(v)
        if n==32:return True
        for x in gg[src[n]]:
            if x not in v and all(cc[x^y]==src[n+i] for i,y in enumerate(v)) and solve(v+[x^y for y in v]):return True
        return False
    return solve([0])
layers=[[0]]
for n in range(1,16):
    blocks=defaultdict(list); seen=set();reps=[]
    for E in layers[-1]:
        for b in bits[1:]:
            if b&E or (E|b) in seen:continue
            T=E|b;seen.add(T);p=prep(T);group=blocks[sig(T)]
            if not any(iso(p,q) for q in group):
                group.append(p);reps.append(T)
    layers.append(reps)
    print(n,len(reps),round(time.monotonic()-start,1),flush=True)
V=[[0]]
for j in range(5):
    L=set()
    for M in V[-1]:
        a=[i for i in range(32) if not i or M&bits[i]]
        for x in range(1,32):
            if not M&bits[x]:L.add(M|sum(bits[v^x] for v in a))
    V.append(sorted(L))
masks=[M for L in V for M in L];ranks=[i for i,L in enumerate(V) for _ in L]
below=[[(j,ranks[j]) for j,N in enumerate(masks[:i]) if N&M==N] for i,M in enumerate(masks)]
hypers=[[masks[j] for j,l in d if l==k-1] for d,k in zip(below,ranks)]
def gamma(E):
    G=[]
    for i,(M,k) in enumerate(zip(masks,ranks)):
        if not k:G.append((1,));continue
        X=M&E
        if any((N&X)==X for N in hypers[i]):
            G.append(None);continue
        P=[0]*((k-(k==5))//2+1)
        for j,l in below[i]:
            if G[j] is None:continue
            t=k-l;u=t-(k==5)
            for h in range(u//2+1):
                w=(-1)**(t+h+1)*math.comb(u-h,h)
                for a,c in enumerate(G[j]):P[h+a]+=w*c
        G.append(P)
    return G[-1]
best=None;ct=0
for L in layers:
    for M in L:
        for E in [M,U^M]:
            P=gamma(E)
            if P is None:continue
            ct+=1
            a,b,c=P
            if best is None or (b*b-4*a*c)*best[0][1]**2 < (best[0][1]**2-4*best[0][0]*best[0][2])*b*b:best=P,E
            if b*b<4*a*c:print('BAD',E,P);raise SystemExit
print('count',ct,'closest',best,'sec',time.monotonic()-start)
```
