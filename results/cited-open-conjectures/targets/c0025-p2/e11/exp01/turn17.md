```python
from collections import Counter
from fractions import Fraction
from math import gcd, lcm
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
rng=Random(22417)
I=bytes(range(100))
def tab(x):
    return x.ljust(256,b'\0')
def mul(x,y):
    return x.translate(tab(y))
def inv(x):
    v=bytearray(100)
    for i,j in enumerate(x):
        v[j]=i
    return bytes(v)
def conjugator(x):
    xi,xt=inv(x),tab(x)
    return lambda v:xi.translate(tab(v)).translate(xt)
def powers(x,m):
    p=[I]
    t=tab(x)
    for _ in range(m-1):
        p.append(p[-1].translate(t))
    assert p[-1].translate(t)==I and len(set(p))==m
    return p
def order(x):
    seen=bytearray(100)
    m=1
    for i in range(100):
        if not seen[i]:
            j,k=i,0
            while not seen[j]:
                seen[j]=1
                j,k=x[j],k+1
            m=lcm(m,k)
    return m

xp=G.coset_unrank(24238828)
x=bytes(xp.array_form)
X=powers(x,11)
cache={}
for _ in range(30000):
    w=bytes(G.coset_unrank(rng.randrange(S)).array_form)
    cw=conjugator(w)
    key=min(cw(v) for v in X[1:])
    if key in cache:
        z=mul(w,inv(cache[key]))
        if conjugator(z)(x) in X[2:]:
            break
    else:
        cache[key]=w
else:
    raise RuntimeError("no noncentral element of N_HS(C11) found")
assert PermutationGroup(xp,Permutation(list(z))).order()==55
del cache
gc=[conjugator(bytes(g)) for g in (a,b)]
nc=[conjugator(v) for v in (x,z)]

# With an 11-element fixed, test each cyclic-subgroup class up to its
# actual 11-normalizer action. Random words only supply positive
# divisibility witnesses; unresolved pairs get an exact group order.
for m,rank,k,N,required in [(7,25177905,1,42,30),
                            (10,21024462,2,80,7),
                            (15,12276101,1,120,7)]:
    units=[i for i in range(1,m) if gcd(i,m)==1]
    def canonical(v):
        t=tab(v)
        best,p=v,v
        for j in range(2,units[-1]+1):
            p=p.translate(t)
            if j in units and p<best:
                best=p
        return best
    root=canonical(bytes((G.coset_unrank(rank)**k).array_form))
    orb=[root]
    remaining={root}
    for v in orb:
        for c in gc:
            y=canonical(c(v))
            if y not in remaining:
                remaining.add(y)
                orb.append(y)
    assert len(orb)==S//N
    del orb
    outcome=Counter()
    num=0
    while remaining:
        y=remaining.pop()
        orbit=[y]
        for v in orbit:
            for c in nc:
                t=canonical(c(v))
                if t in remaining:
                    remaining.remove(t)
                    orbit.append(t)
        assert 55%len(orbit)==0
        num+=1
        Y=powers(y,m)
        witnessed=gcd(required,11*m)
        w=I
        for j in range(120):
            w=mul(mul(w,X[rng.randrange(1,11)]),Y[rng.randrange(1,m)])
            witnessed=lcm(witnessed,gcd(required,order(w)))
            if witnessed==required:
                break
        if witnessed==required:
            outcome["word witnesses"]+=len(orbit)
        else:
            h=PermutationGroup(xp,Permutation(list(y))).order()
            outcome["order check: divisible" if h%required==0 else f"exception {h}"]+=len(orbit)
    assert sum(outcome.values())==S//N
    print("Fixed HS C11 with cyclic class (order,N,rank,power)",(m,N,rank,k),
          "required divisor",required,"normalizer orbits",num,
          "actual pair counts",dict(outcome),flush=True)
    assert not any(key.startswith("exception") for key in outcome)

# If 7 is absent but 11 is present, the two latter tests force
# omissions of 15 and the order-10 square class, hence also of 20.
lo=Fraction(1,7)+Fraction(1,15)+Fraction(1,20)+Fraction(1,10)
print("11 divides |H| but 7 does not: D >=",S*lo,"delta >=",lo,
      "325D-89|HS| >=",S*(325*lo-89))
print("7 and 11 both divide |H|: the pair test forces 2,3,5 also;",
      "the paper's prime-full maximal-overgroup list gives M22,",
      "whose coset action has delta",Fraction(16279,32000))
```
