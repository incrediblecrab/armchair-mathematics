```python
from itertools import combinations
from math import comb, factorial
from collections import Counter

# Count ordered pins directly from transposition coverage. At q pins
# an outside/outside swap leaves the tuple fixed. Summing swaps with
# exactly one endpoint pinned gives the (q-1)-pin marginal minus the
# q-pin count for each endpoint. The only other terms permute two pins.
def mean(q):
    return factorial(36-q)//1260
margins = []
for q in range(1,19):
    diag = comb(36-q,2)-q
    off = comb(q,2)
    assert (diag+off)*mean(q) + q*mean(q-1) == factorial(36-q)//2
    margins.append(diag-off)
assert min(margins[:17]) > 0
print("ordered-pin strict diagonal dominance margins, q=1..18:", margins)
print("15 ordinary pins plus either marker order: count per state",2*mean(17))

patches = [(14,0,"0123443210"), (19,1,"012343401224130"),
           (24,2,"00112233444433221100"), (29,3,"0011223344420133443212100")]
C = {i:[d%5 for d in range(i)] for i in range(1,35)}
for i,k,s in patches:
    C[i][k:k+len(s)] = map(int,s)
I = (1,0,0)
G = [(a,b,c) for a in range(1,7) for b in range(7) for c in range(15)]
def mul(x,y):
    a,b,c=x; A,B,C=y
    return a*A%7,(b*A+B)%7,(c+C)%15
def inv(x):
    a,b,c=x; r=pow(a,-1,7)
    return r,-b*r%7,-c%15
def lift(C):
    avail = [iter([g for g in G if g!=I and g[2]%5==v]) for v in range(5)]
    A = {(i,0):I for i in C}
    for j in range(2,35):
        p = I
        for i in range(j-1,0,-1):
            t = next(avail[(p[2]+C[j][j-i])%5])
            A[j,j-i] = mul(inv(p),t)
            if i>=2:
                p=mul(A[i,1],p)
    return A
def state(A,w):
    pos={x:i for i,x in enumerate(w)}
    p=I
    for x in range(2,len(w)+1):
        p=mul(p,A[x,sum(pos[y]>pos[x] for y in range(1,x))])
    return p
def parity(w):
    return sum(x>y for i,x in enumerate(w) for y in w[i+1:])%2
def encode(w,slots):
    u=iter(w)
    e=[35 if i==slots[0] else 36 if i==slots[1] else next(u) for i in range(1,37)]
    if parity(e):
        a,b=slots
        e[a-1],e[b-1]=e[b-1],e[a-1]
    return e
def left_swap(p,t):
    a,b=t; v=p[:]
    v[a-1],v[b-1]=v[b-1],v[a-1]
    return v
T=list(combinations(range(1,37),2))
A=lift(C)
u=[3,1,2,4]+list(range(5,35))
v=[1,4,2,3]+list(range(5,35))
g=state(A,u)
assert g==state(A,v)
slots=T[G.index(g)]
e,f=encode(u,slots),encode(v,slots)
P={tuple(left_swap(e,t)):t for t in T}
hits=[(P[z],s,z[:6]) for s in T if (z:=tuple(left_swap(f,s))) in P]
assert hits and not parity(e) and not parity(f)
print("Turn 6 lift: ordinary prefixes",u[:4],v[:4],"state",g,"1-based marker slots",slots)
print("encoded prefixes",e[:6],f[:6],"common suffix",e[6:]==f[6:]==list(range(5,35)))
print("all duplicate products (left swap on e, left swap on f, product prefix):",hits)

# Make the five-moment stress test attain its full 15-pin budget.
# Cyclically extend each equal-count/equal-index-sum window, so that
# its mass is zero at ALL shifts. Freely choose other rows' digits
# >=2 to balance the identity-neighborhood residue capacities.
D={i:[d%5 for d in range(i)] for i in range(1,35)}
special={9}
for i,k,s in patches:
    raw=[int(s[(d-k)%len(s)]) for d in range(i)]
    D[i]=[(x-raw[0])%5 for x in raw]
    special.add(i)
def prefix(i,j):
    return sum(D[h][1] for h in range(i+1,j))%5
caps=Counter({0:1})
free=[]
for j in range(2,35):
    for i in range(1,j):
        if j in special or j-i==1:
            caps[(prefix(i,j)+D[j][j-i])%5]+=1
        else:
            free.append((i,j))
for i,j in free:
    c=min(range(5),key=lambda c:(caps[c],c))
    D[j][j-i]=(c-prefix(i,j))%5
    caps[c]+=1
B=lift(D)
base=list(range(1,35))
assert len({state(B,base)}|{state(B,left_swap(base,t)) for t in T if t[1]<=34})==562
print("periodic-window lift: identity distinct 562, C5 multiplicities",[caps[c] for c in range(5)])

def conv(x,y):
    return [sum(x[(c-v)%5]*y[v] for v in range(5)) for c in range(5)]
ranks=(5,10,15,20,25)
failures=[]
for K in range(5):
    factors={}
    for j in range(1,30):
        mass=[0]*5; first=[0]*5
        for d in range(j):
            c=D[j+4][K+d]
            mass[c]+=1
            first[c]+=d
        factors[j]=(mass,first)
    for mask in range(32):
        W={j for b,j in enumerate(ranks) if mask>>b&1}
        h=[int(c==D[34][K]) for c in range(5)]
        for j in range(1,30):
            h=conv(h,factors[j][j in W])
        if len(set(h))!=1:
            failures.append((K,tuple(sorted(W)),tuple(x-h[0] for x in h)))
assert [t[:2] for t in failures]==[(4,ranks)]
print("shift/weight tests balanced:",160-len(failures),"of 160")
print("unique failure (shift, comparison-weight ranks, masses minus residue-0 mass):",failures[0])
```
