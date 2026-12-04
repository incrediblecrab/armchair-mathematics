```python
from itertools import permutations, combinations, accumulate
from collections import Counter
from math import factorial, prod
from random import Random

def parts(n, cap):
    if n == 0:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for p in parts(n-k,k):
            yield (k,)+p
def ps(p):
    return tuple(accumulate(p+(0,)*(36-len(p))))
Z=[ps(p) for p in parts(36,36) if sum(x*(x-1)//2-i*x for i,x in enumerate(p))==0]
def nonsing(b):
    s=ps(tuple(sorted(b+(2,),reverse=True)))
    return not any(all(a>=b for a,b in zip(z,s)) for z in Z)
pairs=Counter()
for b in parts(34,9):
    big=tuple(x for x in b if x>=5)
    if len(big)==2 and nonsing(b):
        pairs[big]+=1
print("nonsingular ordinary profiles with just two 5-divisible factorials:",sorted(pairs.items()))

I=(1,0,0)
def mul(g,h):
    a,b,c=g; A,B,C=h
    return (a*A%7,(b*A+B)%7,(c+C)%15)
def inv(g):
    a,b,c=g
    r=pow(a,-1,7)
    return (r,-b*r%7,-c%15)
G=[(a,b,c) for a in range(1,7) for b in range(7) for c in range(15)]
H=[(pow(3,k,7),0,0) for k in range(6)]
cosets=sorted(set(tuple(sorted(mul(h,g) for h in H)) for g in G)-{tuple(sorted(H))})
def table(seed):
    R=Random(seed)
    cos=cosets[:]
    R.shuffle(cos)
    targets={}
    for r in range(1,4):
        t=[x for _ in range(6) for x in cos.pop()]
        R.shuffle(t)
        for j in range(4,35):
            targets[r,j]=t.pop()
    t=[x for S in cos for x in S]; R.shuffle(t)
    for i,j in combinations(range(4,35),2):
        targets[i,j]=t.pop()
    A={(i,0):I for i in range(1,35)}
    A[2,1]=H[3]
    A[3,1]=H[1]
    A[3,2]=H[2]
    for j in range(4,35):
        p=I
        for i in range(j-1,0,-1):
            # For a cross swap, do not include the first three factors.
            A[j,j-i]=mul(inv(p),targets[i,j])
            if i>=4:
                p=mul(A[i,1],p)
    return A
def digits(w):
    d=[0]*35
    for i,x in enumerate(w):
        d[x]=sum(y<x for y in w[i+1:])
    return d
def neighborhood(w):
    yield (),digits(w)
    w=list(w)
    for i,j in combinations(range(34),2):
        w[i],w[j]=w[j],w[i]
        yield (i+1,j+1),digits(w)
        w[i],w[j]=w[j],w[i]
def state(A,d):
    v=I
    for i in range(2,35):
        if d[i]:
            v=mul(v,A[i,d[i]])
    return v
def check(A,nb):
    seen={}
    for s,d in nb:
        v=state(A,d)
        if v in seen:
            return len(seen),seen[v],s,v
        seen[v]=s
    return len(seen),None,None,None

# The state product on a Young pattern with consecutive, ordered
# position and label blocks has independent insertion digits per block.
def histogram(A,blocks):
    f={I:1}
    start=1
    for b in blocks:
        for i in range(start,start+b):
            q=Counter()
            for g,count in f.items():
                for d in range(i-start+1):
                    q[mul(g,A[i,d])]+=count
            f=q
        start+=b
    return [f.get(g,0) for g in G]
tail=tuple(range(4,35))
nbs=[list(neighborhood(p+tail)) for p in permutations((1,2,3))]
nextbase=(1,2,4,3)+tuple(range(5,35))
extra=list(neighborhood(nextbase))
b=(7,6,6,6,6,3)
assert sum(b)==34 and nonsing(b)
expected=prod(factorial(k) for k in b)//630
print("Young histogram target per state:",expected)
stats=Counter()
for seed in range(16):
    A=table(seed)
    assert all(check(A,nb)[0]==562 for nb in nbs)
    k,s,t,v=check(A,extra)
    hist=histogram(A,b)
    assert sum(hist)==630*expected
    stats["S3 pass"]+=1
    stats["(3 4) pass"]+=k==562
    stats["histogram pass"]+=min(hist)==max(hist)
    if seed==0:
        print("seed 0, (3 4) first collision (distinct, 1-based position swaps, state):",k,s,t,v)
        print("seed 0 histogram range, states at target, C5 projected masses:",
              (min(hist),max(hist)),hist.count(expected),
              [sum(h for g,h in zip(G,hist) if g[2]%5==c) for c in range(5)])
print(dict(stats))
```
