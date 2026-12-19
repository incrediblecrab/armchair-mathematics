```python
from math import gcd, isqrt, lcm, prod
from sympy import primerange, factorint

# Shorten the 11-adic certificate for I={0,1,2,51,53,54}.
# Use only reductions whose group orders are supported on {2,3,11}.
# This avoids needing a height argument to saturate the rank-one subgroup.
A,B=2605,10404
G=(-726,31350)
T=(102,5406)
I=(0,1,2,51,53,54)

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if (y+w)%p==0: return None
        h=(3*x*x+2*A*x+B)*pow(2*y,-1,p)%p
    else:
        h=(w-y)*pow(z-x,-1,p)%p
    v=(h*h-A-x-z)%p
    return (v,(h*(x-v)-y)%p)

def mul(n,P,p):
    R=None
    while n:
        if n&1: R=add(R,P,p)
        P=add(P,P,p)
        n//=2
    return R

def mod(P,p): return tuple(z%p for z in P)

def order(P,ct,p):
    for ell in factorint(ct):
        while ct%ell==0 and mul(ct//ell,P,p) is None:
            ct//=ell
    return ct

def counts(p):
    sq={x*x%p for x in range(1,p)}
    return p+1+sum(0 if not z else (1 if z in sq else -1)
                   for x in range(p) for z in [x*(x+4)*(x+2601)%p])

pr=[]
odd_saturation={}
for p in map(int,primerange(5,3500)):
    if 2*B*(A*A-4*B)%p==0: continue
    ct=counts(p)
    GP=mod(G,p)
    for ell in (3,11):
        if ell not in odd_saturation and ct%ell==0 and mul(ct//ell,GP,p) is not None:
            odd_saturation[ell]=(p,ct,mul(ct//ell,GP,p))
    if set(factorint(ct))-{2,3,11}: continue
    V=add(GP,GP,p)
    m=order(V,ct,p)
    if 1584%m!=0 or p==11: continue
    r=pow(102*53,-1,p)
    ok=set()
    P=mod(T,p)
    for i in range(m):
        vals=([d*r%p for d in I if d] if P is None else
              [(1+d*(P[0]-102)*r)%p for d in I])
        if all(not z or pow(z,(p-1)//2,p)==1 for z in vals): ok.add(i)
        P=add(P,V,p)
    assert 0 in ok
    if len(ok)<m: pr.append((p,ct,m,ok))
print("odd saturation witnesses (ell : p, #E, [#E/ell]G):",odd_saturation)
assert set(odd_saturation)=={3,11}
# The two rational Kummer classes for G are (-6,-2), not among the
# torison images printed on turn 6, so the free index is also odd.

for H in sorted(d for d in range(11,1585,11) if 1584%d==0):
    residues=set(range(H))
    avail=[row for row in pr if H%row[2]==0]
    used=[]
    while any(n%11 for n in residues) and avail:
        def score(row):
            old=sum(n%11!=0 for n in residues)
            new=sum(n%11!=0 and n%row[2] in row[3] for n in residues)
            return (old-new,-row[0])
        row=max(avail,key=score)
        if score(row)[0]==0: break
        avail.remove(row)
        p,ct,m,ok=row
        before=len(residues)
        residues={n for n in residues if n%m in ok}
        used.append((p,ct,m,sorted(ok),before,len(residues)))
    if all(n%11==0 for n in residues):
        print("small modulus",H,"primes (p,#E,ord(2G),allowed,before,after):",used)
        print("survivors:",sorted(residues))
        break
else:
    raise AssertionError("no short certificate")
ct11=counts(11)
print("11-adic reduction: #E(F11)",ct11,"G",mod(G,11),
      "2G",add(mod(G,11),mod(G,11),11))
L=lcm(11*ct11,*(row[1] for row in used))
assert not set(factorint(L))-{2,3,11}
print("single group-order multiple for all reductions incl. mod 121:",L,factorint(L))

# Up to negation, P = T+2nG modulo L*E(Q): the rank is one, its free
# index is prime to L, and 2*E(Q)_tors = {O,2T}. Since 11|n and 2G
# reduces to O mod 11, [n](2G) is O mod 121 (the kernel has exponent 11).
# Hence x(P)=102 mod 121, so s^2=1 mod 121 at anchors (0,51).
```
