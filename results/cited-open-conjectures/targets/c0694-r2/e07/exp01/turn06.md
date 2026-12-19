```python
from itertools import permutations, combinations
from collections import Counter
from fractions import Fraction as F
from math import comb, lcm
import numpy as np
from sympy import Matrix

# Compress the exact Turn 4 certificate: determine whether the eleven masses
# are already uniquely specified by cover rows on at most five marked labels.
S = np.array(list(permutations(range(7))), np.uint8)
E = S[sum((S[:,i] > S[:,j]).astype(int) for i,j in combinations(range(7),2)) % 2 == 0]
n = len(E)
p7 = 7**np.arange(7, dtype=np.int32)
idx = np.full(7**7, -1, np.int16)
idx[E@p7] = np.arange(n)
def typ(p):
    seen = set(); ls = []
    for i in range(len(p)):
        if i not in seen:
            j = i; k = 0
            while j not in seen:
                seen.add(j); j = p[j]; k += 1
            if k > 1: ls.append(k)
    return tuple(sorted(ls, reverse=True))
ts = sorted(set(map(typ,E)))
ty = np.array([ts.index(typ(p)) for p in E])
counts = np.bincount(ty)
bad = np.isin(ty,[ts.index(t) for t in ((),(3,),(2,2))])
ei = np.argsort(E,axis=1); si = np.argsort(S,axis=1)
rel = np.empty((n,n),np.int16); cj = np.empty((n,len(S)),np.int16)
for i,e in enumerate(E):
    rel[i] = idx[ei[i][E]@p7]
    cj[i] = idx[np.take_along_axis(S,e[si],axis=1)@p7]
ok = ~bad[rel]
O = np.full((n,n),-2,np.int16); O[(~ok)|bad[:,None]|bad[None,:]] = -1
norb = 0
for i in range(n):
    for j in np.flatnonzero(O[i] == -2):
        if O[i,j] != -2: continue
        a,b = cj[i],cj[j]
        for x,y in ((a,b),(rel[a,0],rel[a,b]),(rel[b,0],rel[b,a])):
            O[x,y] = O[y,x] = norb
        norb += 1
assert norb == 224
mult = np.bincount(O[O>=0])

active = [3,12,23,25,30,31,32,38,42,64,67]
rng = np.random.default_rng(763982)
Ds = []
for j in range(1,68):
    h = int(rng.integers(13,32)); mask = np.ones(n,bool); D = []
    for i in rng.permutation(n):
        if mask[i]:
            D.append(int(i)); mask &= ok[i]
            if len(D) == h: break
    if j in active: Ds.append(sorted(D))
pairs = []; triples = []
for D in Ds:
    D = np.array(D); a,b = np.triu_indices(len(D),1)
    pairs.append(np.bincount(ty[rel[D[a],D[b]]],minlength=len(ts)))
    assert not pairs[-1][bad[ np.array([np.flatnonzero(ty==t)[0] for t in range(len(ts))]) ]].any()
    v = np.zeros(norb,int)
    for k in range(len(D)-2):
        x = rel[D[k],D[k+1:]]; a,b = np.triu_indices(len(x),1)
        v += np.bincount(O[x[a],x[b]],minlength=norb)
    triples.append(v)
def inc(j,ys):
    pts = sorted(set(ys))
    if len(pts)==1: return F(len(Ds[j]),n)
    assert pts[0]==0
    if len(pts)==2:
        t = ty[pts[1]]
        return F(2*int(pairs[j][t]),n*int(counts[t]))
    k = O[pts[1],pts[2]]
    return F(6*int(triples[j][k]),n*int(mult[k])) if k>=0 else F(0)
constraints = [[1]*11,list(map(len,Ds))]
tags = ["normalization","mean size"]
for y in (0, int(idx[np.array([1,2,3,4,0,5,6])@p7])):
    for pp in permutations(range(5)):
        if typ(pp) not in ((4,),(3,2)): continue
        g = np.array(pp+(5,6)); terms = Counter()
        for a,b in combinations(range(7),2):
            z = g.copy(); z[[a,b]] = z[[b,a]]
            wt = 1 if b<5 else (comb(11,2) if a>=5 else (11 if b==5 else 0))
            terms[int(idx[z@p7])] += wt
        assert sum(terms.values())==120
        constraints.append([sum(c*inc(j,[0,y,z]) for z,c in terms.items())-inc(j,[0,y]) for j in range(11)])
        tags.append((y,pp))
A = Matrix(constraints)
basis = list(A.T.rref()[1])
print("five-label equations: independent rank",len(basis),"selected row tags",[tags[i] for i in basis])
den = 13734808606745426232898845840944371916698507188807835460484750877506703864
nums = [
2*1139509603655398920545240385108241055774126254833639788219454124842307567,
4*486983102439537075396578332968623212262547912119769595422771557355642665,
1451519492105091754530070964453661099717895361494907329126041271443735903,
384778415578368363103986258108224430522165141314508643094790562804733413,
11*214247760681227605250094875885040344675201597448642432236552238302100331,
2*313053236853485777424158975740315880766011464400793768862873723795647807,
44*2203511540186070080186138257729741717672570265916403791798689732460189,
11*221207874250192454115573077988842678922948916250554400197093732492594939,
463615026749327250218281035887284313925480686494676856748869014641778941,
2*37046562412636626621489974490791773678092539466647638522126222945903571,
1620777964697640177727878003989189907889065091231014935005807629056270771]
w = [F(x,den) for x in nums]
assert A*Matrix(w)==Matrix([1,21]+[0]*(len(constraints)-2))
hist = Counter()
for D,v in zip(Ds,w):
    P = E[D]
    for a,b in permutations(range(7),2):
        for u,t in permutations(range(7),2):
            hist[int(np.count_nonzero((P[:,a]==u)|(P[:,b]==t)))]+=v/1764
assert sum(hist.values())==1 and sum(k*v for k,v in hist.items())==F(11,2)
print("A7 pack sizes",list(map(len,Ds)),"union size range",min(hist),max(hist))
print("empty probability",hist[0])
branch = []
for c,t in ((48,(5,)),(66,(4,2))):
    i = int(np.flatnonzero(ty==ts.index(t))[0])
    branch.append(120*c*sum(v*inc(j,[0,i]) for j,v in enumerate(w)))
assert sum(branch)==1 and min(branch)>0
print("exact marked 4-cycle branch masses",*branch)
print("approximate branch masses",*map(float,branch))
```
