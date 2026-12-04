```python
from collections import Counter
from functools import cache, reduce
from operator import xor
from math import comb

# Independent Chow-ring check on the same matroid, including the h=a boundary.
E = 255
def sub(s,t):
    return s&t == s
def primal(s):
    if s.bit_count() != 3:
        return min(3,s.bit_count())
    return 3 if s&128 or reduce(xor,(i+1 for i in range(7) if s>>i&1)) else 2
rk = [s.bit_count()-3+primal(E^s) for s in range(256)]
fl = [[s for s in range(256) if rk[s]==j and all(
    rk[s|1<<i]>j for i in range(8) if not s>>i&1)] for j in range(6)]
F = sum(fl,[])
proper = F[1:-1]
Rs,Hs = fl[3:5]
k = {r:sum(sub(r,h) for h in Hs) for r in Rs}

@cache
def degree(p,fs):
    # p copies of alpha; fs a chain with repetitions and p+len(fs)=4.
    chain = sorted(set(fs))
    if p:
        last = chain[-1] if chain else 0
        bit = (E^last)&-(E^last)
        return sum(degree(p-1,tuple(sorted((*fs,s)))) for s in proper
                   if s&bit and sub(last,s))
    if len(chain)==4:
        return 1
    f = next(s for s in chain if fs.count(s)>1)
    j = chain.index(f)
    lo,hi = ([0]+chain)[j], (chain+[E])[j+1]
    i1,i2 = (f^lo)&-(f^lo), (hi^f)&-(hi^f)
    rest = list(fs)
    rest.remove(f)
    # Multiply the linear relation for i1,i2 by the remaining three factors.
    return -sum(degree(0,tuple(sorted((*rest,s)))) for s in proper
                if s not in chain and sub(lo,s) and sub(s,hi)
                and (sub(s,f) or sub(f,s)) and s&i1 and not s&i2)

monos = {(4-i-j,tuple(sorted((r,)*i+(h,)*j)))
         for r in Rs for h in Hs if sub(r,h)
         for i in range(5) for j in range(5-i)}
hist = Counter()
for p,fs in monos:
    rr = [s for s in fs if rk[s]==3]
    hh = [s for s in fs if rk[s]==4]
    want = (1 if p==4 or len(rr)==3 else -1 if len(hh)==4
            else -3*(k[rr[0]]-1) if len(rr)==4 else 0)
    val = degree(p,fs)
    assert val==want,(p,fs,val,want)
    hist[val] += 1
print("distinct comparable quartic monomials in alpha, R, H:",len(monos),
      "degree histogram:",sorted(hist.items()))
print("rank-three flats by k:",sorted(Counter(k.values()).items()))

# For h=a and T a maximum, [R intersect T,E] forces c_R=0 for R outside T;
# [H intersect T,E] forces b_H=0 if the intersection has rank <=2.
# For R inside T, [R,E] and b_H>=c_R force every other H over R to
# have b_H=c_R. Check that the resulting groups are disjoint/exhaustive.
for t in Hs:
    groups = [[h for h in Hs if h!=t and sub(r,h)] for r in Rs if sub(r,t)]
    assert sorted(sum(groups,[]))==sorted(h for h in Hs if rk[h&t]==3)
    for r in Rs:
        if not sub(r,t):
            assert rk[r&t]<=2
print("h=a: quartic cancels separately for every group:",
      "-(k-1)c^4 + 4(k-1)c^4 - 3(k-1)c^4 = 0")

# A class with an actual, necessary repair: D=e*alpha+(a-e-c)*u_T+c*u_R.
# Check every interval for each summand, independently of numerical formulas.
T,R,c = 15,7,2
intervals = [(A,B) for A in F for B in F if A!=B and sub(A,B)]
for K in [E,T,R]:
    for A,B in intervals:
        za,zb = int(sub(K,A)),int(sub(K,B))
        mass = ((K&~A)&-(K&~A)) if zb>za else 0
        assert sub(mass,B^A) and mass.bit_count()==zb-za
        assert all((mass&G).bit_count() >= int(sub(K,G))-za for G in F
                   if sub(A,G) and sub(G,B))
print("repair example: T,R,hyperplanes over R:",T,R,[h for h in Hs if sub(R,h)],
      "intervals checked per summand:",len(intervals))

# Sparse arithmetic, 0 denotes alpha; truncate above degree four.
def mul(P,Q):
    out = Counter()
    for I,v in P.items():
        for J,w in Q.items():
            if len(I)+len(J)>4:
                continue
            L = tuple(sorted(I+J))
            if all(sub(i,j) for i,j in zip(L,L[1:])):
                out[L] += v*w
    return {L:v for L,v in out.items() if v}
def power(P,n):
    out = {():1}
    for _ in range(n):
        out = mul(out,P)
    return out
def u(K):
    return {(0,):1, **{(f,):-1 for f in proper if sub(K,f)}}
def one_minus(P):
    return {():1,**{I:-v for I,v in P.items()}}
def top(P):
    return sum(v*degree(I.count(0),tuple(s for s in I if s))
               for I,v in P.items() if len(I)==4)

for a in range(6,11):
    out = []
    for e in [0,1]:
        weights = [(E,e),(T,a-e-c),(R,c)]
        D = Counter()
        Kpoly = {(0,)*j:1 for j in range(5)}  # 1/(1-alpha)
        for S,n in weights:
            for I,v in u(S).items():
                D[I] += n*v
            Kpoly = mul(Kpoly,power(one_minus(u(S)),n))
        V,Q = top(power(D,4)),top(Kpoly)
        h = a-e
        B = h+(k[R]-1)*c
        least = max(0,(B-a+k[R]-2)//(k[R]-1))
        assert least==c and V==a**4-h**4-4*e*c**3 and Q==comb(a-1,4)-comb(h,4)
        out.append((least,V,Q))
    print("a",a,"(necessary c_R, Chow V, LLPP Q) at h=a and h=a-1:",out)
```
